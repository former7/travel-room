(() => {
  const SESSION_KEY = 'tr_gh_session_v1';
  const PAIRING_STORAGE_KEY = 'tr_gh_pairing_code_v1';
  const DEVICE_ID_KEY = 'tr_gh_device_id_v1';
  const PBKDF2_ITERS = 150_000;
  const POLL_MS = 2000;

  const authModal = document.getElementById('authModal');
  const appShell = document.getElementById('appShell');
  const nicknameInput = document.getElementById('nicknameInput');
  const passcodeInput = document.getElementById('passcodeInput');
  const pairingInput = document.getElementById('pairingInput');
  const savedPairTag = document.getElementById('savedPairTag');
  const authError = document.getElementById('authError');
  const joinBtn = document.getElementById('joinBtn');

  const statusPill = document.getElementById('statusPill');
  const identityBadge = document.getElementById('identityBadge');
  const lockBtn = document.getElementById('lockBtn');
  const devicesBtn = document.getElementById('devicesBtn');
  const shareBtn = document.getElementById('shareBtn');
  const resetBtn = document.getElementById('resetBtn');
  const logoutBtn = document.getElementById('logoutBtn');

  const deviceDrawer = document.getElementById('deviceDrawer');
  const closeDrawerBtn = document.getElementById('closeDrawerBtn');
  const deviceList = document.getElementById('deviceList');

  const chatContainer = document.getElementById('chatContainer');
  const emptyState = document.getElementById('emptyState');
  const messageList = document.getElementById('messageList');
  const typingCard = document.getElementById('typingCard');
  const typingTimer = document.getElementById('typingTimer');

  const composerForm = document.getElementById('composerForm');
  const askAiToggle = document.getElementById('askAiToggle');
  const toolbarHint = document.getElementById('toolbarHint');
  const messageInput = document.getElementById('messageInput');
  const sendBtn = document.getElementById('sendBtn');
  const toastEl = document.getElementById('toast');

  let vault = null; // { repo, token, aesKey, sender }
  let stateEtag = null;
  let pollTimer = null;
  let renderedIds = new Set();
  let lastServerMsgs = [];
  let optimisticMsgs = [];
  let roomLocked = false;
  let devices = [];
  let busy = false;
  let busySince = null;
  let timerInterval = null;
  let toastTimeout = null;

  function getDeviceId() {
    let id = '';
    try {
      id = localStorage.getItem(DEVICE_ID_KEY) || '';
      if (!id) {
        id = crypto.randomUUID ? crypto.randomUUID() : 'dev-' + Math.random().toString(36).slice(2) + Date.now().toString(36);
        localStorage.setItem(DEVICE_ID_KEY, id);
      }
    } catch {
      id = 'dev-' + Math.random().toString(36).slice(2, 12);
    }
    return id;
  }

  function detectDeviceLabel() {
    const ua = navigator.userAgent || '';
    if (/iPhone/i.test(ua)) return 'iPhone';
    if (/iPad/i.test(ua)) return 'iPad';
    if (/Android/i.test(ua)) return 'Android 手机';
    if (/Mac/i.test(ua)) return 'Mac 浏览器';
    if (/Windows/i.test(ua)) return 'Windows 浏览器';
    return '浏览器设备';
  }

  function showToast(text) {
    toastEl.textContent = text;
    toastEl.hidden = false;
    clearTimeout(toastTimeout);
    toastTimeout = setTimeout(() => {
      toastEl.hidden = true;
    }, 2800);
  }

  // --- Web Crypto (AES-256-GCM + PBKDF2-SHA256) ---
  function hexToBytes(hex) {
    const out = new Uint8Array(hex.length / 2);
    for (let i = 0; i < out.length; i++) out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
    return out;
  }
  function bytesToBase64(bytes) {
    let bin = '';
    for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
    return btoa(bin);
  }
  function base64ToBytes(b64) {
    const bin = atob(b64.replace(/\s+/g, ''));
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }
  function utf8ToBase64(str) {
    return bytesToBase64(new TextEncoder().encode(str));
  }
  function base64ToUtf8(b64) {
    return new TextDecoder().decode(base64ToBytes(b64));
  }

  async function decryptPairingCode(pairingCode, pin) {
    const parts = pairingCode.trim().split('.');
    if (parts.length !== 4 || parts[0] !== 'TR1') {
      throw new Error('配对码格式不正确（应以 TR1. 开头）');
    }
    const [, saltHex, ivB64, ctB64] = parts;
    const baseKey = await crypto.subtle.importKey('raw', new TextEncoder().encode(pin), 'PBKDF2', false, ['deriveBits']);
    const bits = await crypto.subtle.deriveBits(
      { name: 'PBKDF2', salt: hexToBytes(saltHex), iterations: PBKDF2_ITERS, hash: 'SHA-256' },
      baseKey,
      256
    );
    const pinKey = await crypto.subtle.importKey('raw', bits, { name: 'AES-GCM' }, false, ['decrypt']);
    try {
      const plainBuf = await crypto.subtle.decrypt(
        { name: 'AES-GCM', iv: base64ToBytes(ivB64) },
        pinKey,
        base64ToBytes(ctB64)
      );
      const obj = JSON.parse(new TextDecoder().decode(plainBuf));
      if (!obj.r || !obj.t || !obj.k) throw new Error('bad');
      const aesKey = await crypto.subtle.importKey('raw', base64ToBytes(obj.k), { name: 'AES-GCM' }, false, ['encrypt', 'decrypt']);
      return { repo: obj.r, token: obj.t, keyB64: obj.k, aesKey };
    } catch {
      throw new Error('密码或配对码错误，无法解密');
    }
  }

  async function encryptObj(aesKey, obj) {
    const iv = crypto.getRandomValues(new Uint8Array(12));
    const plain = new TextEncoder().encode(JSON.stringify(obj));
    const ctBuf = await crypto.subtle.encrypt({ name: 'AES-GCM', iv }, aesKey, plain);
    return { v: 1, iv: bytesToBase64(iv), ct: bytesToBase64(new Uint8Array(ctBuf)) };
  }

  async function decryptObj(aesKey, env) {
    const plainBuf = await crypto.subtle.decrypt(
      { name: 'AES-GCM', iv: base64ToBytes(env.iv) },
      aesKey,
      base64ToBytes(env.ct)
    );
    return JSON.parse(new TextDecoder().decode(plainBuf));
  }

  // --- GitHub Private Vault Transport ---
  async function ghPutEncrypted(filePath, obj, commitMsg) {
    const env = await encryptObj(vault.aesKey, obj);
    const resp = await fetch(`https://api.github.com/repos/${vault.repo}/contents/${filePath}`, {
      method: 'PUT',
      headers: {
        Authorization: `Bearer ${vault.token}`,
        Accept: 'application/vnd.github+json',
        'Content-Type': 'application/json',
      },
      body: JSON.stringify({
        message: commitMsg,
        content: utf8ToBase64(JSON.stringify(env) + '\n'),
      }),
    });
    if (!resp.ok) {
      const txt = await resp.text().catch(() => '');
      throw new Error(`写入私有仓库失败 (${resp.status}) ${txt.slice(0, 120)}`);
    }
    return resp.json();
  }

  async function sendCommand(action, extra = {}) {
    const id = crypto.randomUUID ? crypto.randomUUID() : Math.random().toString(36).slice(2);
    const filePath = `commands/${Date.now()}-${id}.enc`;
    await ghPutEncrypted(
      filePath,
      {
        action,
        deviceId: getDeviceId(),
        deviceLabel: detectDeviceLabel(),
        sender: vault.sender,
        ...extra,
      },
      `cmd ${action}`
    );
  }

  // --- Safe Markdown Renderer ---
  function escapeHtml(str) {
    return String(str)
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;')
      .replace(/'/g, '&#39;');
  }
  function renderInline(text) {
    let s = escapeHtml(text);
    s = s.replace(/`([^`]+)`/g, '<code>$1</code>');
    s = s.replace(/\[([^\]]+)\]\((https?:\/\/[^\s)]+)\)/g, '<a href="$2" target="_blank" rel="noopener noreferrer">$1</a>');
    s = s.replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>');
    s = s.replace(/(^|[^*])\*([^*]+)\*(?!\*)/g, '$1<em>$2</em>');
    return s;
  }
  function renderMarkdown(md) {
    const lines = String(md || '').replace(/\r\n/g, '\n').split('\n');
    const out = [];
    let i = 0, inCode = false, codeBuf = [];
    while (i < lines.length) {
      const line = lines[i];
      if (line.trim().startsWith('```')) {
        if (!inCode) { inCode = true; codeBuf = []; }
        else { out.push(`<pre><code>${escapeHtml(codeBuf.join('\n'))}</code></pre>`); inCode = false; }
        i++; continue;
      }
      if (inCode) { codeBuf.push(line); i++; continue; }
      if (!line.trim()) { i++; continue; }
      if (/^---+$/.test(line.trim())) { out.push('<hr />'); i++; continue; }
      const h = line.match(/^(#{1,4})\s+(.+)$/);
      if (h) { out.push(`<h${h[1].length}>${renderInline(h[2])}</h${h[1].length}>`); i++; continue; }
      if (line.includes('|') && i + 1 < lines.length && /^\s*\|?[\s:-]+\|[\s|:-]*$/.test(lines[i + 1])) {
        const parseRow = (r) => r.trim().replace(/^\|/, '').replace(/\|$/, '').split('|').map((c) => c.trim());
        const headers = parseRow(line);
        i += 2;
        const rows = [];
        while (i < lines.length && lines[i].includes('|') && lines[i].trim()) { rows.push(parseRow(lines[i])); i++; }
        const ths = headers.map((c) => `<th>${renderInline(c)}</th>`).join('');
        const trs = rows.map((r) => `<tr>${headers.map((_, idx) => `<td>${renderInline(r[idx] || '')}</td>`).join('')}</tr>`).join('');
        out.push(`<div class="table-wrap"><table><thead><tr>${ths}</tr></thead><tbody>${trs}</tbody></table></div>`);
        continue;
      }
      if (/^\s*[-*•]\s+/.test(line)) {
        const items = [];
        while (i < lines.length && /^\s*[-*•]\s+/.test(lines[i])) {
          items.push(`<li>${renderInline(lines[i].replace(/^\s*[-*•]\s+/, ''))}</li>`); i++;
        }
        out.push(`<ul>${items.join('')}</ul>`); continue;
      }
      if (/^\s*\d+\.\s+/.test(line)) {
        const items = [];
        while (i < lines.length && /^\s*\d+\.\s+/.test(lines[i])) {
          items.push(`<li>${renderInline(lines[i].replace(/^\s*\d+\.\s+/, ''))}</li>`); i++;
        }
        out.push(`<ol>${items.join('')}</ol>`); continue;
      }
      const pLines = [];
      while (i < lines.length && lines[i].trim() && !lines[i].trim().startsWith('```') &&
        !/^(#{1,4})\s+/.test(lines[i]) && !/^\s*[-*•]\s+/.test(lines[i]) &&
        !/^\s*\d+\.\s+/.test(lines[i]) && !/^---+$/.test(lines[i].trim())) {
        pLines.push(renderInline(lines[i])); i++;
      }
      out.push(`<p>${pLines.join('<br />')}</p>`);
    }
    if (inCode) out.push(`<pre><code>${escapeHtml(codeBuf.join('\n'))}</code></pre>`);
    return out.join('');
  }

  function formatTime(iso) {
    try { return new Date(iso).toLocaleTimeString('zh-CN', { hour: '2-digit', minute: '2-digit' }); }
    catch { return ''; }
  }

  function renderMessages(serverMsgs) {
    lastServerMsgs = serverMsgs;
    const serverIds = new Set(serverMsgs.map((m) => m.id));
    optimisticMsgs = optimisticMsgs.filter((m) => !serverIds.has(m.id));
    const combined = [...serverMsgs, ...optimisticMsgs];

    const atBottom = chatContainer.scrollHeight - chatContainer.scrollTop - chatContainer.clientHeight < 120;
    const prevCount = renderedIds.size;

    if (combined.length < prevCount || combined.length === 0) {
      messageList.innerHTML = '';
      renderedIds = new Set();
    }

    if (combined.length === 0) {
      emptyState.hidden = false;
      return;
    }
    emptyState.hidden = true;

    let added = false;
    for (const msg of combined) {
      if (renderedIds.has(msg.id)) continue;
      renderedIds.add(msg.id);
      added = true;

      const row = document.createElement('div');
      const isMine = msg.role === 'user' && msg.sender === vault.sender;
      row.className = `msg-row ${msg.role === 'user' ? (isMine ? 'mine' : 'partner') : msg.role}`;

      const cls = msg.role === 'assistant' ? 'assistant' : msg.role === 'system' ? 'system' : isMine ? 'husband' : 'wife';
      const meta = document.createElement('div');
      meta.className = 'msg-meta';
      const icon = cls === 'assistant' ? '🧭 ' : '';
      const dur = msg.durationSeconds ? ` · ${Math.round(msg.durationSeconds)}s` : '';
      const noAi = msg.role === 'user' && msg.askAi === false ? '<span class="no-ai-tag">仅发同伴</span>' : '';
      meta.innerHTML = `<span class="sender-tag ${cls}">${icon}${escapeHtml(msg.sender)}</span><span>${formatTime(msg.createdAt)}${dur}</span>${noAi}`;

      const bubble = document.createElement('div');
      bubble.className = `msg-bubble ${cls}${msg.role === 'assistant' ? ' md' : ''}`;
      bubble.innerHTML = msg.role === 'assistant' ? renderMarkdown(msg.text) : escapeHtml(msg.text).replace(/\n/g, '<br />');

      row.appendChild(meta);
      row.appendChild(bubble);
      messageList.appendChild(row);
    }

    if (added && (atBottom || prevCount === 0)) {
      requestAnimationFrame(() => {
        chatContainer.scrollTop = chatContainer.scrollHeight;
      });
    }
  }

  function updateSecurityUI(nextLocked, nextDevices) {
    roomLocked = Boolean(nextLocked);
    if (Array.isArray(nextDevices)) devices = nextDevices;
    lockBtn.textContent = roomLocked ? '🔒 已锁新设备' : '🔓 允许新设备';
    lockBtn.classList.toggle('locked-btn', roomLocked);
    devicesBtn.textContent = `📱 设备(${devices.length})`;

    const myId = getDeviceId();
    deviceList.innerHTML = devices
      .map((d) => {
        const isMe = d.id === myId;
        return `<div class="device-item">
          <div>
            <strong>${escapeHtml(d.sender)} · ${escapeHtml(d.label)}</strong> ${isMe ? '<span class="me-pill">本机</span>' : ''}
            <div class="device-sub">最近活跃：${formatTime(d.lastSeen)}</div>
          </div>
          ${isMe ? '' : `<button type="button" class="ghost-btn danger revoke-btn" data-id="${escapeHtml(d.id)}">踢出</button>`}
        </div>`;
      })
      .join('');
    deviceList.querySelectorAll('.revoke-btn').forEach((btn) => {
      btn.addEventListener('click', async () => {
        try {
          await sendCommand('revoke', { targetDeviceId: btn.dataset.id });
          showToast('已发送踢出指令');
        } catch (e) {
          showToast(e.message);
        }
      });
    });
  }

  function updateBusyState(nextBusy, nextBusySince) {
    busy = Boolean(nextBusy);
    busySince = nextBusySince || (busy ? Date.now() : null);
    typingCard.hidden = !busy;
    clearInterval(timerInterval);
    if (busy) {
      const tick = () => {
        const sec = Math.max(0, Math.floor((Date.now() - busySince) / 1000));
        typingTimer.textContent = `已用时 ${sec}s（查 12306/途牛/飞猪一般需 10–35 秒）`;
      };
      tick();
      timerInterval = setInterval(tick, 1000);
      requestAnimationFrame(() => {
        chatContainer.scrollTop = chatContainer.scrollHeight;
      });
    }
  }

  function setStatus(mode, label) {
    statusPill.className = `status-pill ${mode}`;
    statusPill.textContent = label;
  }

  async function pollState(force = false) {
    if (!vault) return;
    try {
      const headers = {
        Authorization: `Bearer ${vault.token}`,
        Accept: 'application/vnd.github+json',
      };
      if (stateEtag && !force) headers['If-None-Match'] = stateEtag;

      const resp = await fetch(`https://api.github.com/repos/${vault.repo}/contents/state.enc`, {
        headers,
        cache: 'no-store',
      });
      if (resp.status === 304) return;
      if (!resp.ok) {
        setStatus('offline', `同步异常(${resp.status})`);
        return;
      }
      stateEtag = resp.headers.get('etag');
      const data = await resp.json();
      const env = JSON.parse(base64ToUtf8(data.content || ''));
      const plain = await decryptObj(vault.aesKey, env);

      const ageMs = Date.now() - (plain.workerHeartbeat || 0);
      if (ageMs < 75_000) {
        setStatus('online', '本机 agy 在线');
      } else {
        setStatus('connecting', '本机待机/离线');
      }

      renderMessages(plain.messages || []);
      updateBusyState(plain.busy, plain.busySince);
      updateSecurityUI(plain.roomLocked, plain.devices);
    } catch {
      setStatus('offline', '网络重连中…');
    }
  }

  function startPolling() {
    clearInterval(pollTimer);
    pollState(true);
    pollTimer = setInterval(() => pollState(false), POLL_MS);
  }

  async function enterRoom(sender, pairingCode, pin) {
    authError.hidden = true;
    joinBtn.disabled = true;
    joinBtn.textContent = '正在解密并验证…';
    try {
      const unlocked = await decryptPairingCode(pairingCode, pin);
      // Verify repo access
      const resp = await fetch(`https://api.github.com/repos/${unlocked.repo}/contents/state.enc`, {
        headers: {
          Authorization: `Bearer ${unlocked.token}`,
          Accept: 'application/vnd.github+json',
        },
        cache: 'no-store',
      });
      if (!resp.ok) throw new Error(`无法连接私有中转库 (${resp.status})`);
      const data = await resp.json();
      const plain = await decryptObj(unlocked.aesKey, JSON.parse(base64ToUtf8(data.content || '')));

      const myId = getDeviceId();
      const known = (plain.devices || []).some((d) => d.id === myId);
      if (plain.roomLocked && !known) {
        throw new Error('房间已被主人锁定，禁止第 3 台陌生设备进入！');
      }

      vault = { ...unlocked, sender };
      try {
        localStorage.setItem(PAIRING_STORAGE_KEY, pairingCode.trim());
        sessionStorage.setItem(SESSION_KEY, JSON.stringify({ sender, pin }));
      } catch {
        // ignore
      }

      document.title = '我们的旅行规划室';
      identityBadge.textContent = `昵称：${sender}`;
      authModal.hidden = true;
      appShell.hidden = false;
      passcodeInput.value = '';

      renderMessages(plain.messages || []);
      updateBusyState(plain.busy, plain.busySince);
      updateSecurityUI(plain.roomLocked, plain.devices);
      sendCommand('hello').catch(() => {});
      startPolling();
    } catch (err) {
      authError.textContent = err.message || '验证失败';
      authError.hidden = false;
    } finally {
      joinBtn.disabled = false;
      joinBtn.textContent = '解密并进入';
    }
  }

  async function sendMessage(text) {
    const clean = text.trim();
    if (!clean || !vault) return;
    sendBtn.disabled = true;
    const msgId = crypto.randomUUID ? crypto.randomUUID() : Math.random().toString(36).slice(2);
    const nowIso = new Date().toISOString();
    const askAi = askAiToggle.checked;

    const optimistic = { id: msgId, role: 'user', sender: vault.sender, text: clean, askAi, createdAt: nowIso };
    optimisticMsgs.push(optimistic);
    renderMessages(lastServerMsgs);
    messageInput.value = '';
    autoResize();

    try {
      await ghPutEncrypted(
        `inbox/${Date.now()}-${msgId}.enc`,
        {
          id: msgId,
          sender: vault.sender,
          text: clean,
          askAi,
          createdAt: nowIso,
          deviceId: getDeviceId(),
          deviceLabel: detectDeviceLabel(),
        },
        `msg ${msgId.slice(0, 8)}`
      );
      if (askAi) updateBusyState(true, Date.now());
      setTimeout(() => pollState(true), 1200);
    } catch (err) {
      showToast(err.message || '发送失败');
    } finally {
      sendBtn.disabled = false;
      messageInput.focus();
    }
  }

  function autoResize() {
    messageInput.style.height = 'auto';
    messageInput.style.height = Math.min(messageInput.scrollHeight, 130) + 'px';
  }

  // Events
  joinBtn.addEventListener('click', () => {
    const sender = nicknameInput.value.trim();
    const pin = passcodeInput.value.trim();
    const savedPair = localStorage.getItem(PAIRING_STORAGE_KEY) || '';
    const pair = pairingInput.value.trim() || savedPair;
    if (!sender) { authError.textContent = '请输入你的昵称'; authError.hidden = false; nicknameInput.focus(); return; }
    if (!pin) { authError.textContent = '请输入房间密码'; authError.hidden = false; passcodeInput.focus(); return; }
    if (!pair) { authError.textContent = '首次登录请粘贴私密配对码'; authError.hidden = false; pairingInput.focus(); return; }
    enterRoom(sender, pair, pin);
  });

  nicknameInput.addEventListener('keydown', (e) => { if (e.key === 'Enter') passcodeInput.focus(); });
  passcodeInput.addEventListener('keydown', (e) => { if (e.key === 'Enter') joinBtn.click(); });
  pairingInput.addEventListener('keydown', (e) => { if (e.key === 'Enter') joinBtn.click(); });

  askAiToggle.addEventListener('change', () => {
    toolbarHint.textContent = askAiToggle.checked ? '端到端加密 · 每条消息自动触发 agy' : '端到端加密 · 仅发给同伴看，不召唤 AI';
  });

  composerForm.addEventListener('submit', (e) => { e.preventDefault(); sendMessage(messageInput.value); });
  messageInput.addEventListener('input', autoResize);
  messageInput.addEventListener('keydown', (e) => {
    if (e.key === 'Enter' && !e.shiftKey && !e.isComposing) { e.preventDefault(); sendMessage(messageInput.value); }
  });
  document.querySelectorAll('.starter-chip').forEach((chip) => chip.addEventListener('click', () => sendMessage(chip.textContent)));

  lockBtn.addEventListener('click', async () => {
    const next = !roomLocked;
    try {
      await sendCommand('lock', { locked: next });
      showToast(next ? '🔒 已发送锁定指令，第 3 台陌生设备将被拦截' : '🔓 已发送解锁指令');
      setTimeout(() => pollState(true), 1500);
    } catch (e) { showToast(e.message); }
  });

  devicesBtn.addEventListener('click', () => { deviceDrawer.hidden = !deviceDrawer.hidden; });
  closeDrawerBtn.addEventListener('click', () => { deviceDrawer.hidden = true; });

  shareBtn.addEventListener('click', async () => {
    const cleanUrl = window.location.origin + window.location.pathname;
    try {
      await navigator.clipboard.writeText(cleanUrl);
      showToast('已复制纯网址（不含密码与配对码）');
    } catch {
      window.prompt('复制网址（配对码和密码请另外发送）：', cleanUrl);
    }
  });

  resetBtn.addEventListener('click', async () => {
    if (!window.confirm('开启新行程会清空当前屏幕并重置 AI 上下文（旧记录自动加密备份在本机），确定吗？')) return;
    try {
      await sendCommand('reset');
      showToast('已请求开启新行程…');
      setTimeout(() => pollState(true), 1500);
    } catch (e) { showToast(e.message); }
  });

  logoutBtn.addEventListener('click', () => {
    clearInterval(pollTimer);
    vault = null;
    stateEtag = null;
    sessionStorage.removeItem(SESSION_KEY);
    appShell.hidden = true;
    authModal.hidden = false;
    document.title = 'Private Room';
  });

  // Boot: show saved pairing tag if present, auto-resume session within tab
  try {
    const savedPair = localStorage.getItem(PAIRING_STORAGE_KEY);
    if (savedPair) {
      savedPairTag.hidden = false;
      pairingInput.placeholder = '已记住本设备配对码，留空即可（换码时再粘贴）';
    }
    const ss = JSON.parse(sessionStorage.getItem(SESSION_KEY) || 'null');
    if (ss && ss.sender && ss.pin && savedPair) {
      nicknameInput.value = ss.sender;
      enterRoom(ss.sender, savedPair, ss.pin);
    }
  } catch {
    // ignore
  }
})();
