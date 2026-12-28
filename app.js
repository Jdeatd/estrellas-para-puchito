(() => {
  "use strict";

  const MAGIC = 0x50554348; // "PUCH"
  const TULIP_M = 1;
  const STAMEN_M = 2;
  const WING_M = 7;
  const SPARK_M = 8;

  // Use universally supported monospace glyphs for crisp rendering on every phone.
  const TOKENS = [
    [" ", " ", " "],
    ["·*", "luz()", "puchito<3luz"],     // TULIP_M
    ["+*", "sol", "**"],                 // STAMEN_M
    ["(·)", "brilla", "puchito<3"],      // BUD_M
    [":,", "hoja;", "florece"],          // LEAF_M
    [".:", "cielo=", "estrella[]"],      // PAPER_M
    ["=~", "guia()", "puchito<3"],       // RIBBON_M
    ["\\/", "vuela", "estelar*"],        // WING_M
    ["*", "+", "o"],                     // SPARK_M
  ];

  const SHINE = new Float32Array([0, 0.24, 0.35, 0.10, 0.12, 0.14, 0.44, 0.36, 0.55]);
  const AMBIENT = new Float32Array([0, 0.62, 0.70, 0.50, 0.40, 0.54, 0.60, 0.68, 0.94]);
  // Warm amber-rose shadow shift for glowing lantern petals instead of gray.
  const TULIP_SHADOW_R = 252 / 255 - 1;
  const TULIP_SHADOW_G = 148 / 255 - 1;
  const TULIP_SHADOW_B = 98 / 255 - 1;

  const KEY_NORM = Math.hypot(-0.48, 0.70, 0.53);
  const KX = -0.48 / KEY_NORM;
  const KY = 0.70 / KEY_NORM;
  const KZ = 0.53 / KEY_NORM;

  const RIM_NORM = Math.hypot(0.82, 0.36, 0.14);
  const RX = 0.82 / RIM_NORM;
  const RY = 0.36 / RIM_NORM;
  const RZ = 0.14 / RIM_NORM;

  const CELL_FILL = 0.56;
  const BRIGHTNESS = 1.24;
  const OUTLINE = 0.48;
  const INTRO_DURATION = 3.4;

  const BASE_YAW = 42.0;
  const BASE_TILT = 24.0;
  const BASE_DIST = 17.5;
  const BASE_PAN_Y = 0.15; // Keeps bouquet cleanly below the PUCHITO <3 sky constellation.
  const VIEW_WIDTH = 6.9;

  // 3 distinct orbiting starlight butterflies circling the bouquet in 3D.
  const BUTTERFLIES = [
    { radius: 2.35, yBase: 2.20, yAmp: 0.35, speed: 0.52, phase: 0.3, flapFreq: 7.4, flapAmp: 24, scale: 1.05, tilt: 0.18 },
    { radius: 2.85, yBase: 0.95, yAmp: 0.45, speed: -0.38, phase: 2.4, flapFreq: 6.2, flapAmp: 22, scale: 0.90, tilt: -0.22 },
    { radius: 1.95, yBase: 2.85, yAmp: 0.25, speed: 0.66, phase: 4.3, flapFreq: 8.6, flapAmp: 26, scale: 0.76, tilt: 0.26 },
  ];

  const bgCanvas = document.getElementById("bg-canvas");
  const bgCtx = bgCanvas.getContext("2d");
  const glowCanvas = document.getElementById("glow-canvas");
  const glowCtx = glowCanvas.getContext("2d");
  const canvas = document.getElementById("bouquet-canvas");
  const ctx = canvas.getContext("2d");
  const fxCanvas = document.getElementById("fx-canvas");
  const fxCtx = fxCanvas.getContext("2d");

  const loaderEl = document.getElementById("loader");
  const dedicationEl = document.getElementById("dedication");
  const hintEl = document.getElementById("gesture-hint");
  const hudMetricsEl = document.getElementById("hud-metrics");
  const hudLettersEl = document.getElementById("hud-letters");

  const btnStars = document.getElementById("btn-stars");
  const btnZoom = document.getElementById("btn-zoom");
  const btnPlay = document.getElementById("btn-play");
  const btnMessage = document.getElementById("btn-message");

  // Camera state
  let yaw = BASE_YAW;
  let tilt = BASE_TILT;
  let dist = BASE_DIST;
  let panY = BASE_PAN_Y;

  let targetYaw = null;
  let targetTilt = null;
  let targetDist = null;
  let targetPanY = null;

  let velYaw = 0;
  let velTilt = 0;
  let autoRotate = true;
  let zoomed = false;
  let interacted = false;

  let elapsed = 0;
  let lastNow = 0;
  let data = null;

  // Viewport & ASCII grid sizing
  let cssW = 390;
  let cssH = 844;
  let dpr = 1;
  let renderW = 390;
  let renderH = 844;
  let cols = 88;
  let rows = 128;
  let cellW = 5;
  let cellH = 7;
  let focal = 1000;

  let imageData = null;
  let nearBuf = new Float32Array(0);
  let rBuf = new Float32Array(0);
  let gBuf = new Float32Array(0);
  let bBuf = new Float32Array(0);
  let cntBuf = new Uint16Array(0);
  let sparkBuf = new Float32Array(0);
  let matBuf = new Uint8Array(0);
  let matDBuf = new Float32Array(0);
  let outR = new Float32Array(0);
  let outG = new Float32Array(0);
  let outB = new Float32Array(0);
  let outMat = new Uint8Array(0);
  let outNear = new Float32Array(0);

  let atlasChars = [];
  let blankChar = 0;
  let atlasPixels = [];
  let flatTokens = [];
  let tokenLens = new Int32Array(0);

  // Starfield background
  const bgStars = [];
  // Supernova -> PUCHITO <3 constellation state
  const starNodes = []; // target letter particles
  const starEdges = []; // delicate constellation lines within letters
  const embers = [];    // firework arcs bursting outward
  let showPhase = "idle"; // idle | comet | burst | assemble | hold
  let showTimer = 0;
  let autoExploded = false;
  let skyCenterX = 0.5;
  let skyCenterY = 0.24;
  let detonateX = 0;
  let detonateY = 0;

  function clamp(v, lo, hi) {
    return v < lo ? lo : v > hi ? hi : v;
  }

  function smoothstep(lo, hi, x) {
    const t = clamp((x - lo) / (hi - lo), 0, 1);
    return t * t * (3 - 2 * t);
  }

  function easeOutCubic(u) {
    const t = clamp(u, 0, 1);
    return 1 - (1 - t) * (1 - t) * (1 - t);
  }

  function markInteracted() {
    if (!interacted) {
      interacted = true;
      hintEl.classList.add("is-dim");
    }
  }

  function drawFourPointStar(context, x, y, r, alpha, color) {
    if (alpha <= 0.01 || r <= 0.4) return;
    context.save();
    context.globalAlpha = alpha;
    context.fillStyle = color;
    context.beginPath();
    const inner = r * 0.26;
    context.moveTo(x, y - r);
    context.lineTo(x + inner, y - inner);
    context.lineTo(x + r, y);
    context.lineTo(x + inner, y + inner);
    context.lineTo(x, y + r);
    context.lineTo(x - inner, y + inner);
    context.lineTo(x - r, y);
    context.lineTo(x - inner, y - inner);
    context.closePath();
    context.fill();
    context.restore();
  }

  function buildBgStars() {
    bgStars.length = 0;
    for (let i = 0; i < 140; i++) {
      bgStars.push({
        x: Math.random(),
        y: Math.random(),
        r: Math.random() < 0.14 ? 1.8 + Math.random() * 1.1 : 0.7 + Math.random() * 1.0,
        phase: Math.random() * Math.PI * 2,
        speed: 0.9 + Math.random() * 1.9,
        gold: Math.random() < 0.46,
        cross: Math.random() < 0.12,
      });
    }
  }

  // Sample crisp star points spelling "PUCHITO <3" in the upper sky band.
  function buildConstellationTargets() {
    starNodes.length = 0;
    starEdges.length = 0;

    const isNarrow = cssW < 520;
    const bandW = Math.min(cssW * (isNarrow ? 0.92 : 0.64), 760);
    const bandH = isNarrow ? 112 : 132;
    skyCenterX = cssW * 0.5;
    skyCenterY = isNarrow ? Math.max(158, cssH * 0.245) : Math.max(150, cssH * 0.255);

    const off = document.createElement("canvas");
    off.width = Math.ceil(bandW);
    off.height = Math.ceil(bandH);
    const octx = off.getContext("2d");

    const text = "PUCHITO <3";
    let fontSize = isNarrow ? 64 : 84;
    let spacing = 0;
    let widths = [];
    let totalW = 0;
    const measureLayout = (fs) => {
      octx.font = `700 ${fs}px Georgia, "Palatino Linotype", serif`;
      spacing = fs * 0.10;
      widths = Array.from(text).map((ch) => (ch === " " ? fs * 0.42 : octx.measureText(ch).width));
      totalW = widths.reduce((a, b) => a + b, 0) + spacing * (text.length - 1);
    };
    measureLayout(fontSize);
    while (totalW > bandW * 0.90 && fontSize > 28) {
      fontSize -= 2;
      measureLayout(fontSize);
    }
    let cursorX = (off.width - totalW) * 0.5;
    const cy = off.height * 0.52;

    const imgDataPerLetter = [];
    for (let li = 0; li < text.length; li++) {
      const ch = text[li];
      if (ch === " ") {
        cursorX += widths[li] + spacing;
        continue;
      }
      octx.clearRect(0, 0, off.width, off.height);
      octx.fillStyle = "#fff";
      octx.textAlign = "left";
      octx.textBaseline = "middle";
      octx.fillText(ch, cursorX, cy);
      imgDataPerLetter.push({
        li,
        data: octx.getImageData(0, 0, off.width, off.height).data,
      });
      cursorX += widths[li] + spacing;
    }

    const originX = skyCenterX - off.width * 0.5;
    const originY = skyCenterY - off.height * 0.5;
    const step = isNarrow ? 4 : 5;
    const targetMax = isNarrow ? 305 : 360;
    const candidates = [];

    for (const entry of imgDataPerLetter) {
      const d = entry.data;
      for (let y = 0; y < off.height; y += step) {
        for (let x = 0; x < off.width; x += step) {
          const a = d[(y * off.width + x) * 4 + 3];
          if (a > 128) {
            // Favor crisp edge/stroke pixels slightly for unmistakable letter silhouettes.
            const l = x > step ? d[(y * off.width + (x - step)) * 4 + 3] : 0;
            const r = x + step < off.width ? d[(y * off.width + (x + step)) * 4 + 3] : 0;
            const u = y > step ? d[((y - step) * off.width + x) * 4 + 3] : 0;
            const dn = y + step < off.height ? d[((y + step) * off.width + x) * 4 + 3] : 0;
            const isEdge = l < 128 || r < 128 || u < 128 || dn < 128;
            if (isEdge || Math.random() < 0.35) {
              candidates.push({
                tx: originX + x + (Math.random() - 0.5) * 1.4,
                ty: originY + y + (Math.random() - 0.5) * 1.4,
                li: entry.li,
              });
            }
          }
        }
      }
    }

    // Subsample evenly across all letters if we collected more than targetMax.
    const stride = candidates.length > targetMax ? candidates.length / targetMax : 1;
    for (let i = 0; i < candidates.length; i += stride) {
      const c = candidates[Math.floor(i)];
      const warm = Math.random();
      starNodes.push({
        tx: c.tx,
        ty: c.ty,
        x: c.tx,
        y: c.ty,
        vx: 0,
        vy: 0,
        li: c.li,
        r: Math.random() < 0.22 ? 2.4 : 1.3 + Math.random() * 0.9,
        phase: Math.random() * Math.PI * 2,
        color: c.li >= 8
          ? (warm < 0.48 ? "#ffb6d2" : warm < 0.82 ? "#ffe0ec" : "#ff94be")
          : (warm < 0.55 ? "#ffe8a8" : warm < 0.85 ? "#ffffff" : "#98e0ff"),
        trail: [],
      });
    }

    // Connect nearby stars inside the same letter for constellation look.
    const maxEdgeDist = isNarrow ? 16 : 21;
    for (let i = 0; i < starNodes.length; i++) {
      let edgesForNode = 0;
      for (let j = i + 1; j < starNodes.length; j++) {
        if (starNodes[i].li !== starNodes[j].li) continue;
        const d = Math.hypot(starNodes[i].tx - starNodes[j].tx, starNodes[i].ty - starNodes[j].ty);
        if (d > 4 && d < maxEdgeDist) {
          starEdges.push([i, j]);
          edgesForNode++;
          if (edgesForNode >= 2) break;
        }
      }
    }
  }

  function triggerStarExplosion(originX, originY) {
    detonateX = typeof originX === "number" ? clamp(originX, cssW * 0.2, cssW * 0.8) : skyCenterX;
    detonateY = typeof originY === "number" ? clamp(originY, cssH * 0.16, cssH * 0.34) : skyCenterY;
    showPhase = "comet";
    showTimer = 0;
    embers.length = 0;
    for (const s of starNodes) {
      s.trail.length = 0;
    }
  }

  function launchBurstParticles() {
    for (const s of starNodes) {
      s.x = detonateX;
      s.y = detonateY;
      const ang = Math.random() * Math.PI * 2;
      const speed = 110 + Math.pow(Math.random(), 0.72) * (Math.min(cssW, 680) * 0.72);
      s.vx = Math.cos(ang) * speed;
      s.vy = Math.sin(ang) * speed * 0.72 - 20;
      s.trail.length = 0;
    }
    embers.length = 0;
    for (let i = 0; i < 82; i++) {
      const ang = Math.random() * Math.PI * 2;
      const speed = 80 + Math.random() * (Math.min(cssW, 700) * 0.85);
      const warm = Math.random();
      embers.push({
        x: detonateX,
        y: detonateY,
        vx: Math.cos(ang) * speed,
        vy: Math.sin(ang) * speed - 35,
        life: 0,
        maxLife: 1.0 + Math.random() * 1.15,
        size: 1.2 + Math.random() * 2.0,
        color: warm < 0.5 ? "#ffdd88" : warm < 0.8 ? "#9be2ff" : "#ffb8d2",
      });
    }
  }

  function buildAtlas(fontPx) {
    const charSet = new Set();
    for (const group of TOKENS) {
      for (const word of group) {
        for (const ch of word) charSet.add(ch);
      }
    }
    atlasChars = Array.from(charSet).sort();
    blankChar = atlasChars.indexOf(" ");

    const probe = document.createElement("canvas");
    const pctx = probe.getContext("2d");
    const font = `700 ${fontPx}px ui-monospace, "SF Mono", "Cascadia Mono", "DejaVu Sans Mono", Consolas, Menlo, monospace`;
    pctx.font = font;
    cellW = Math.max(4, Math.ceil(pctx.measureText("0").width));
    cellH = Math.max(5, Math.round(fontPx * 0.96));
    probe.width = cellW;
    probe.height = cellH;

    atlasPixels = atlasChars.map((ch) => {
      pctx.clearRect(0, 0, cellW, cellH);
      pctx.fillStyle = "#000";
      pctx.fillRect(0, 0, cellW, cellH);
      pctx.font = font;
      pctx.fillStyle = "#fff";
      pctx.textBaseline = "middle";
      pctx.textAlign = "center";
      pctx.fillText(ch, cellW * 0.5, cellH * 0.54);
      const raw = pctx.getImageData(0, 0, cellW, cellH).data;
      const g = new Uint8Array(cellW * cellH);
      for (let i = 0; i < g.length; i++) {
        g[i] = Math.round(255 * (CELL_FILL + (1 - CELL_FILL) * (raw[i * 4] / 255)));
      }
      return g;
    });

    flatTokens = [];
    const lens = [];
    for (const group of TOKENS) {
      for (const text of group) {
        const idxs = new Int32Array(text.length);
        for (let i = 0; i < text.length; i++) idxs[i] = atlasChars.indexOf(text[i]);
        flatTokens.push(idxs);
        lens.push(text.length);
      }
    }
    tokenLens = new Int32Array(lens);
  }

  function resize() {
    cssW = Math.max(300, window.innerWidth);
    cssH = Math.max(420, window.innerHeight);
    dpr = Math.min(window.devicePixelRatio || 1, 2);

    bgCanvas.width = Math.round(cssW * dpr);
    bgCanvas.height = Math.round(cssH * dpr);
    fxCanvas.width = Math.round(cssW * dpr);
    fxCanvas.height = Math.round(cssH * dpr);

    const aspect = cssW / cssH;
    const isDesktop = cssW >= 820;
    const targetCols = isDesktop ? Math.min(146, Math.round(cssW / 9.2)) : Math.min(100, Math.max(72, Math.round(cssW / 4.3)));
    const targetFontPx = clamp(Math.round((cssW * (dpr > 1.3 ? 1.45 : 1.0) / targetCols) * 1.62), 7, 13);

    buildAtlas(targetFontPx);
    const targetRenderW = Math.min(isDesktop ? 1320 : 740, Math.round(cssW * (dpr > 1.3 ? 1.45 : 1.0)));
    const targetRenderH = Math.round(targetRenderW / aspect);

    cols = Math.max(48, Math.floor(targetRenderW / cellW));
    rows = Math.max(58, Math.floor(targetRenderH / cellH));
    renderW = cols * cellW;
    renderH = rows * cellH;

    canvas.width = renderW;
    canvas.height = renderH;
    glowCanvas.width = Math.max(64, Math.round(cols * 0.8));
    glowCanvas.height = Math.max(64, Math.round(rows * 0.8));

    const effViewW = aspect > 0.72 ? VIEW_WIDTH * (aspect / 0.56) : VIEW_WIDTH * 1.08;
    focal = renderW * BASE_DIST / effViewW;

    const total = cols * rows;
    imageData = ctx.createImageData(renderW, renderH);
    nearBuf = new Float32Array(total);
    rBuf = new Float32Array(total);
    gBuf = new Float32Array(total);
    bBuf = new Float32Array(total);
    cntBuf = new Uint16Array(total);
    sparkBuf = new Float32Array(total);
    matBuf = new Uint8Array(total);
    matDBuf = new Float32Array(total);
    outR = new Float32Array(total);
    outG = new Float32Array(total);
    outB = new Float32Array(total);
    outMat = new Uint8Array(total);
    outNear = new Float32Array(total);

    buildConstellationTargets();
  }

  function parseBouquet(buffer) {
    const hdr = new Uint32Array(buffer, 0, 8);
    if (hdr[0] !== MAGIC) throw new Error("Formato inválido");
    const fixedCount = hdr[1];
    const tulipCount = hdr[2];
    const wingCount = hdr[3];
    const bodyCount = hdr[4];
    const invScale = 1 / hdr[5];

    let off = 32;
    const takeI16 = (len) => { const v = new Int16Array(buffer, off, len); off += len * 2; return v; };
    const takeI8 = (len) => { const v = new Int8Array(buffer, off, len); off += len; return v; };
    const takeU8 = (len) => { const v = new Uint8Array(buffer, off, len); off += len; return v; };

    const fixedPos = takeI16(fixedCount * 3);
    const tulipPos0 = takeI16(tulipCount * 3);
    const tulipPos1 = takeI16(tulipCount * 3);
    const tulipPos2 = takeI16(tulipCount * 3);
    const wingXZ = takeI16(wingCount * 2);
    const bodyPos = takeI16(bodyCount * 3);

    const fixedNrm = takeI8(fixedCount * 3);
    const fixedRgb = takeU8(fixedCount * 3);
    const fixedMat = takeU8(fixedCount);

    const tulipNrm0 = takeI8(tulipCount * 3);
    const tulipNrm2 = takeI8(tulipCount * 3);
    const tulipRgb = takeU8(tulipCount * 3);
    const tulipMat = takeU8(tulipCount);
    const tulipIdx = takeU8(tulipCount);

    const wingRgb = takeU8(wingCount * 3);
    const bodyNrm = takeI8(bodyCount * 3);
    const bodyRgb = takeU8(bodyCount * 3);

    const toFPos = (src) => {
      const dst = new Float32Array(src.length);
      for (let i = 0; i < src.length; i++) dst[i] = src[i] * invScale;
      return dst;
    };
    const toFNrm = (src) => {
      const dst = new Float32Array(src.length);
      for (let i = 0; i < src.length; i++) dst[i] = src[i] / 127;
      return dst;
    };

    return {
      fixedCount,
      tulipCount,
      wingCount,
      bodyCount,
      fixedPos: toFPos(fixedPos),
      fixedNrm: toFNrm(fixedNrm),
      fixedRgb,
      fixedMat,
      tulipPos0: toFPos(tulipPos0),
      tulipPos1: toFPos(tulipPos1),
      tulipPos2: toFPos(tulipPos2),
      tulipNrm0: toFNrm(tulipNrm0),
      tulipNrm2: toFNrm(tulipNrm2),
      tulipRgb,
      tulipMat,
      tulipIdx,
      wingXZ: toFPos(wingXZ),
      wingRgb,
      bodyPos: toFPos(bodyPos),
      bodyNrm: toFNrm(bodyNrm),
      bodyRgb,
    };
  }

  function renderBackgroundStars() {
    bgCtx.save();
    bgCtx.setTransform(dpr, 0, 0, dpr, 0, 0);
    bgCtx.clearRect(0, 0, cssW, cssH);

    for (const s of bgStars) {
      const tw = 0.25 + 0.75 * Math.pow(0.5 + 0.5 * Math.sin(elapsed * s.speed + s.phase), 2);
      const sx = s.x * cssW;
      const sy = s.y * cssH;
      const col = s.gold ? "#ffe8a6" : "#a8d8ff";
      if (s.cross && tw > 0.55) {
        drawFourPointStar(bgCtx, sx, sy, s.r * 2.9 * tw, tw * 0.85, col);
      } else {
        bgCtx.globalAlpha = tw * 0.78;
        bgCtx.fillStyle = col;
        bgCtx.beginPath();
        bgCtx.arc(sx, sy, s.r, 0, Math.PI * 2);
        bgCtx.fill();
      }
    }
    bgCtx.restore();
  }

  function renderStarExplosionFX(dt) {
    if (!autoExploded && elapsed >= 2.2) {
      autoExploded = true;
      triggerStarExplosion(skyCenterX, skyCenterY);
    }

    fxCtx.save();
    fxCtx.setTransform(dpr, 0, 0, dpr, 0, 0);
    fxCtx.clearRect(0, 0, cssW, cssH);

    if (showPhase === "idle") {
      fxCtx.restore();
      return;
    }

    showTimer += dt;

    if (showPhase === "comet") {
      const u = clamp(showTimer / 0.55, 0, 1);
      const e = 1 - (1 - u) * (1 - u);
      const startX = cssW * 0.5;
      const startY = cssH * 0.62;
      const cx = startX + (detonateX - startX) * e + Math.sin(u * Math.PI * 1.4) * 34 * (1 - u);
      const cy = startY + (detonateY - startY) * e;

      // Glowing comet tail
      const tailGrad = fxCtx.createLinearGradient(startX, startY, cx, cy);
      tailGrad.addColorStop(0, "rgba(255, 224, 132, 0)");
      tailGrad.addColorStop(0.6, "rgba(255, 224, 132, 0.35)");
      tailGrad.addColorStop(1, "rgba(255, 248, 210, 0.95)");
      fxCtx.strokeStyle = tailGrad;
      fxCtx.lineWidth = 3;
      fxCtx.beginPath();
      fxCtx.moveTo(startX + (cx - startX) * 0.2, startY + (cy - startY) * 0.2);
      fxCtx.lineTo(cx, cy);
      fxCtx.stroke();

      drawFourPointStar(fxCtx, cx, cy, 14 + u * 8, 1.0, "#fff8d8");

      if (showTimer >= 0.55) {
        showPhase = "burst";
        showTimer = 0;
        launchBurstParticles();
      }
      fxCtx.restore();
      return;
    }

    // Supernova flash + shockwave ring during early burst
    if (showPhase === "burst" || (showPhase === "assemble" && showTimer < 0.9)) {
      const ringT = showPhase === "burst" ? showTimer : 0.8 + showTimer;
      const flashAlpha = Math.max(0, 1 - ringT / 0.55);
      if (flashAlpha > 0) {
        const rad = 18 + ringT * 260;
        const g = fxCtx.createRadialGradient(detonateX, detonateY, 0, detonateX, detonateY, rad);
        g.addColorStop(0, `rgba(255, 250, 220, ${(flashAlpha * 0.95).toFixed(3)})`);
        g.addColorStop(0.35, `rgba(255, 206, 108, ${(flashAlpha * 0.52).toFixed(3)})`);
        g.addColorStop(0.7, `rgba(116, 204, 255, ${(flashAlpha * 0.22).toFixed(3)})`);
        g.addColorStop(1, "rgba(116, 204, 255, 0)");
        fxCtx.fillStyle = g;
        fxCtx.beginPath();
        fxCtx.arc(detonateX, detonateY, rad, 0, Math.PI * 2);
        fxCtx.fill();
      }
      const waveAlpha = Math.max(0, 1 - ringT / 0.95);
      if (waveAlpha > 0) {
        fxCtx.strokeStyle = `rgba(255, 232, 162, ${(waveAlpha * 0.65).toFixed(3)})`;
        fxCtx.lineWidth = 2.2 * waveAlpha;
        fxCtx.beginPath();
        fxCtx.arc(detonateX, detonateY, 16 + ringT * Math.min(cssW * 0.52, 320), 0, Math.PI * 2);
        fxCtx.stroke();
      }
    }

    // Update firework embers
    for (let i = embers.length - 1; i >= 0; i--) {
      const em = embers[i];
      em.life += dt;
      if (em.life >= em.maxLife) {
        embers.splice(i, 1);
        continue;
      }
      em.vx *= Math.exp(-dt * 1.9);
      em.vy = em.vy * Math.exp(-dt * 1.9) + 120 * dt;
      em.x += em.vx * dt;
      em.y += em.vy * dt;
      const a = 1 - em.life / em.maxLife;
      fxCtx.globalAlpha = a * 0.9;
      fxCtx.fillStyle = em.color;
      fxCtx.beginPath();
      fxCtx.arc(em.x, em.y, em.size * (0.4 + 0.6 * a), 0, Math.PI * 2);
      fxCtx.fill();
    }
    fxCtx.globalAlpha = 1;

    if (showPhase === "burst") {
      const drag = Math.exp(-dt * 2.5);
      for (const s of starNodes) {
        s.vx *= drag;
        s.vy *= drag;
        s.x += s.vx * dt;
        s.y += s.vy * dt;
        s.trail.push([s.x, s.y]);
        if (s.trail.length > 5) s.trail.shift();
      }
      if (showTimer >= 0.78) {
        showPhase = "assemble";
        showTimer = 0;
      }
    } else if (showPhase === "assemble") {
      const pull = clamp(showTimer / 1.35, 0, 1);
      const spring = 6.5 + pull * 9.5;
      const damp = Math.exp(-dt * (4.2 + pull * 3.8));
      for (const s of starNodes) {
        const dx = s.tx - s.x;
        const dy = s.ty - s.y;
        // Subtle swirl pull so stars curve gracefully into each letter.
        const swirl = (1 - pull) * 2.0;
        s.vx = (s.vx + (dx * spring - dy * swirl) * dt) * damp;
        s.vy = (s.vy + (dy * spring + dx * swirl) * dt) * damp;
        s.x += s.vx * dt;
        s.y += s.vy * dt;
        s.trail.push([s.x, s.y]);
        if (s.trail.length > 4) s.trail.shift();
      }
      if (showTimer >= 1.55) {
        showPhase = "hold";
        showTimer = 0;
        for (const s of starNodes) {
          s.x = s.tx;
          s.y = s.ty;
          s.trail.length = 0;
        }
      }
    }

    // Draw delicate constellation lines once stars are nearly assembled.
    let lineAlpha = 0;
    if (showPhase === "assemble") {
      lineAlpha = smoothstep(0.55, 1.45, showTimer) * 0.42;
    } else if (showPhase === "hold") {
      lineAlpha = 0.42 + 0.08 * Math.sin(elapsed * 1.4);
    }

    if (lineAlpha > 0.01) {
      fxCtx.strokeStyle = `rgba(255, 226, 152, ${lineAlpha.toFixed(3)})`;
      fxCtx.lineWidth = 0.85;
      fxCtx.beginPath();
      for (const [i, j] of starEdges) {
        const a = starNodes[i];
        const b = starNodes[j];
        fxCtx.moveTo(a.x, a.y);
        fxCtx.lineTo(b.x, b.y);
      }
      fxCtx.stroke();
    }

    // Draw constellation stars & trails.
    const isHold = showPhase === "hold";
    for (const s of starNodes) {
      if (!isHold && s.trail.length > 1) {
        fxCtx.strokeStyle = s.color;
        fxCtx.globalAlpha = 0.28;
        fxCtx.lineWidth = 1.2;
        fxCtx.beginPath();
        fxCtx.moveTo(s.trail[0][0], s.trail[0][1]);
        for (let k = 1; k < s.trail.length; k++) fxCtx.lineTo(s.trail[k][0], s.trail[k][1]);
        fxCtx.stroke();
        fxCtx.globalAlpha = 1;
      }

      const tw = isHold ? 0.65 + 0.35 * Math.sin(elapsed * 2.8 + s.phase) : 1.0;
      const sx = isHold ? s.tx : s.x;
      const sy = isHold ? s.ty + Math.sin(elapsed * 1.3 + s.li * 0.55) * 1.6 : s.y;

      // Soft star halo
      fxCtx.globalAlpha = tw * 0.26;
      fxCtx.fillStyle = s.color;
      fxCtx.beginPath();
      fxCtx.arc(sx, sy, s.r * 2.8, 0, Math.PI * 2);
      fxCtx.fill();

      // Core star / 4-point glint on larger anchor stars
      if (s.r >= 2.2) {
        drawFourPointStar(fxCtx, sx, sy, s.r * (isHold ? 2.8 + 0.9 * tw : 2.3), tw * 0.98, "#fff9e2");
      } else {
        fxCtx.globalAlpha = tw * 0.96;
        fxCtx.fillStyle = s.color;
        fxCtx.beginPath();
        fxCtx.arc(sx, sy, s.r, 0, Math.PI * 2);
        fxCtx.fill();
      }
    }
    fxCtx.globalAlpha = 1;
    fxCtx.restore();
  }

  function renderBouquetFrame(dt) {
    if (!data) return;

    if (targetDist !== null) {
      const lerp = 1 - Math.exp(-dt * 5.0);
      dist += (targetDist - dist) * lerp;
      panY += (targetPanY - panY) * lerp;
      if (targetTilt !== null) tilt += (targetTilt - tilt) * lerp;
      if (targetYaw !== null) {
        const diff = ((targetYaw - yaw + 540) % 360) - 180;
        yaw += diff * lerp;
      }
      if (
        Math.abs(dist - targetDist) < 0.03 &&
        Math.abs(panY - targetPanY) < 0.01 &&
        (targetTilt === null || Math.abs(tilt - targetTilt) < 0.1) &&
        (targetYaw === null || Math.abs(((targetYaw - yaw + 540) % 360) - 180) < 0.2)
      ) {
        dist = targetDist;
        panY = targetPanY;
        if (targetTilt !== null) tilt = targetTilt;
        if (targetYaw !== null) yaw = targetYaw;
        targetDist = targetPanY = targetTilt = targetYaw = null;
      }
    }

    if (!dragging && targetYaw === null) {
      yaw += velYaw * dt;
      tilt = clamp(tilt + velTilt * dt, 8, 68);
      const damp = Math.exp(-dt * 4.5);
      velYaw *= damp;
      velTilt *= damp;
      if (autoRotate && Math.abs(velYaw) < 2) {
        yaw += 20.0 * dt;
      }
    }

    nearBuf.fill(1e9);
    rBuf.fill(0);
    gBuf.fill(0);
    bBuf.fill(0);
    cntBuf.fill(0);
    sparkBuf.fill(0);
    matBuf.fill(0);
    matDBuf.fill(1e9);

    const yawRad = yaw * (Math.PI / 180);
    const tiltRad = tilt * (Math.PI / 180);
    const cy = Math.cos(yawRad), sy = Math.sin(yawRad);
    const cx = Math.cos(tiltRad), sx = Math.sin(tiltRad);

    // Exact view @ R_y matrix matching Python export.
    const m00 = cy,       m01 = 0,  m02 = sy;
    const m10 = sx * sy,  m11 = cx, m12 = -sx * cy;
    const m20 = -cx * sy, m21 = sx, m22 = cx * cy;

    const halfW = renderW * 0.5;
    const halfH = renderH * 0.5;
    const invCellW = 1 / cellW;
    const invCellH = 1 / cellH;
    const camD = dist;

    const introU = clamp(elapsed / INTRO_DURATION, 0, 1);
    const revealY = introU < 1 ? -5.2 + 9.2 * easeOutCubic(introU) : 99.0;

    function splat(lx, ly, lz, nx, ny, nz, cr, cg, cb, matId, isLocalRotated) {
      let wx, wy, wz, wnx, wny, wnz;
      if (isLocalRotated) {
        if (ly > revealY) return;
        wx = m00 * lx + m01 * ly + m02 * lz;
        wy = m10 * lx + m11 * ly + m12 * lz;
        wz = m20 * lx + m21 * ly + m22 * lz;
        wnx = m00 * nx + m01 * ny + m02 * nz;
        wny = m10 * nx + m11 * ny + m12 * nz;
        wnz = m20 * nx + m21 * ny + m22 * nz;
      } else {
        wx = lx;
        wy = cx * ly - sx * lz;
        wz = sx * ly + cx * lz;
        wnx = nx;
        wny = cx * ny - sx * nz;
        wnz = sx * ny + cx * nz;
      }

      const depth = camD - wz;
      if (depth <= 1.2) return;
      const scale = focal / depth;
      const sxp = halfW + scale * wx;
      const syp = halfH - scale * (wy + panY);
      const col = Math.floor(sxp * invCellW);
      const row = Math.floor(syp * invCellH);
      if (col < 0 || col >= cols || row < 0 || row >= rows) return;

      const cell = row * cols + col;
      const curNear = nearBuf[cell];
      if (depth > curNear + 0.05) return;

      let vx = -wx, vy = -wy, vz = depth;
      const vLen = Math.hypot(vx, vy, vz) || 1;
      vx /= vLen; vy /= vLen; vz /= vLen;

      let facing = wnx * vx + wny * vy + wnz * vz;
      if (facing < 0) {
        wnx = -wnx; wny = -wny; wnz = -wnz;
        facing = -facing;
      }

      const key = wnx * KX + wny * KY + wnz * KZ;
      const diffuse = key > -0.35 ? (key + 0.35) / 1.35 : 0;
      let rim = wnx * RX + wny * RY + wnz * RZ;
      if (rim > 0) {
        const rf = 1 - facing;
        rim = rim * rf * rf;
      } else {
        rim = 0;
      }

      const hx = KX + vx, hy = KY + vy, hz = KZ + vz;
      const hLen = Math.hypot(hx, hy, hz) || 1;
      let mirror = (wnx * hx + wny * hy + wnz * hz) / hLen;
      if (mirror < 0) mirror = 0;
      const m2 = mirror * mirror;
      const m4 = m2 * m2;
      const m8 = m4 * m4;
      const specPow = m8 * m8 * m8;

      const amb = AMBIENT[matId];
      const light = amb + (1.12 - amb) * diffuse + 0.34 * rim;

      let r = cr * light;
      let g = cg * light;
      let b = cb * light;

      if (matId === TULIP_M || matId === STAMEN_M) {
        const sh = clamp(1.06 - light, 0, 0.45) * 1.8;
        r *= 1 + sh * TULIP_SHADOW_R;
        g *= 1 + sh * TULIP_SHADOW_G;
        b *= 1 + sh * TULIP_SHADOW_B;
      }

      const spec = 255 * SHINE[matId] * specPow;
      r += spec;
      g += spec;
      b += spec;

      if (depth < curNear - 0.05) {
        nearBuf[cell] = depth;
        rBuf[cell] = r;
        gBuf[cell] = g;
        bBuf[cell] = b;
        cntBuf[cell] = 1;
      } else {
        if (depth < curNear) nearBuf[cell] = depth;
        rBuf[cell] += r;
        gBuf[cell] += g;
        bBuf[cell] += b;
        cntBuf[cell] += 1;
      }

      if (depth < matDBuf[cell]) {
        matDBuf[cell] = depth;
        matBuf[cell] = matId;
      }

      if (matId === SPARK_M) {
        const pulse = 0.5 + 0.5 * Math.sin(elapsed * 4.5 + col * 0.7 + row * 1.3);
        if (pulse > sparkBuf[cell]) sparkBuf[cell] = pulse;
      }
    }

    // 1. Fixed parts (midnight-sapphire paper, gold ribbon, leaves, champagne buds)
    const { fixedCount, fixedPos, fixedNrm, fixedRgb, fixedMat } = data;
    for (let i = 0; i < fixedCount; i++) {
      const i3 = i * 3;
      splat(
        fixedPos[i3], fixedPos[i3 + 1], fixedPos[i3 + 2],
        fixedNrm[i3], fixedNrm[i3 + 1], fixedNrm[i3 + 2],
        fixedRgb[i3], fixedRgb[i3 + 1], fixedRgb[i3 + 2],
        fixedMat[i],
        true
      );
    }

    // 2. Dynamic golden glowing lantern tulips
    const tulipBloom = new Float32Array(9);
    const tulipOM = new Float32Array(9);
    let bloomSum = 0;
    for (let k = 0; k < 9; k++) {
      const st = clamp((introU - 0.08 - k * 0.04) / 0.58, 0, 1);
      const breath = 0.035 * Math.sin(elapsed * 1.85 + k * 0.75) * st;
      const b = clamp(easeOutCubic(st) + breath, 0, 1);
      tulipBloom[k] = b;
      tulipOM[k] = 1 - b;
      bloomSum += b;
    }

    const { tulipCount, tulipPos0, tulipPos1, tulipPos2, tulipNrm0, tulipNrm2, tulipRgb, tulipMat, tulipIdx } = data;
    for (let i = 0; i < tulipCount; i++) {
      const i3 = i * 3;
      const k = tulipIdx[i];
      const u = tulipBloom[k];
      const om = tulipOM[k];
      const w0 = om * om;
      const w1 = 2 * om * u;
      const w2 = u * u;
      splat(
        w0 * tulipPos0[i3] + w1 * tulipPos1[i3] + w2 * tulipPos2[i3],
        w0 * tulipPos0[i3 + 1] + w1 * tulipPos1[i3 + 1] + w2 * tulipPos2[i3 + 1],
        w0 * tulipPos0[i3 + 2] + w1 * tulipPos1[i3 + 2] + w2 * tulipPos2[i3 + 2],
        om * tulipNrm0[i3] + u * tulipNrm2[i3],
        om * tulipNrm0[i3 + 1] + u * tulipNrm2[i3 + 1],
        om * tulipNrm0[i3 + 2] + u * tulipNrm2[i3 + 2],
        tulipRgb[i3], tulipRgb[i3 + 1], tulipRgb[i3 + 2],
        tulipMat[i],
        true
      );
    }

    // 3. Three orbiting starlight butterflies circling the bouquet in 3D.
    const { wingCount, wingXZ, wingRgb, bodyCount, bodyPos, bodyNrm, bodyRgb } = data;
    for (const bf of BUTTERFLIES) {
      const ang = bf.phase + elapsed * bf.speed;
      const bfX = Math.sin(ang) * bf.radius;
      const bfZ = Math.cos(ang) * bf.radius;
      const bfY = bf.yBase + Math.sin(elapsed * 1.9 + bf.phase) * bf.yAmp + bf.tilt * Math.sin(ang);

      // Velocity tangent heading so each butterfly flies forward along its orbit.
      const dirSign = bf.speed >= 0 ? 1 : -1;
      let ax = Math.cos(ang) * dirSign;
      let ay = bf.tilt * Math.cos(ang) * 0.45;
      let az = -Math.sin(ang) * dirSign;
      const aLen = Math.hypot(ax, ay, az) || 1;
      ax /= aLen; ay /= aLen; az /= aLen;

      // Build orthonormal frame (side, up, ahead)
      let sxv = az;
      let syv = 0;
      let szv = -ax;
      const sLen = Math.hypot(sxv, szv) || 1;
      sxv /= sLen; szv /= sLen;
      const uxv = ay * szv - az * syv;
      const uyv = az * sxv - ax * szv;
      const uzv = ax * syv - ay * sxv;

      const wa = (-10 + bf.flapAmp * Math.sin(elapsed * bf.flapFreq + bf.phase)) * (Math.PI / 180);
      const wc = Math.cos(wa), ws = Math.sin(wa);
      const nr0x = -ws * sxv + wc * uxv;
      const nr0y = -ws * syv + wc * uyv;
      const nr0z = -ws * szv + wc * uzv;
      const nl0x = ws * sxv + wc * uxv;
      const nl0y = ws * syv + wc * uyv;
      const nl0z = ws * szv + wc * uzv;

      const sc = bf.scale;
      for (let i = 0; i < wingCount; i++) {
        const x = wingXZ[i * 2] * sc;
        const z = wingXZ[i * 2 + 1] * sc;
        const px = x * wc;
        const py = x * ws;
        const c3 = i * 3;
        const cr = wingRgb[c3], cg = wingRgb[c3 + 1], cb = wingRgb[c3 + 2];

        splat(
          px * sxv + py * uxv + z * ax + bfX,
          px * syv + py * uyv + z * ay + bfY,
          px * szv + py * uzv + z * az + bfZ,
          nr0x, nr0y, nr0z, cr, cg, cb, WING_M, false
        );
        splat(
          -px * sxv + py * uxv + z * ax + bfX,
          -px * syv + py * uyv + z * ay + bfY,
          -px * szv + py * uzv + z * az + bfZ,
          nl0x, nl0y, nl0z, cr, cg, cb, WING_M, false
        );
      }

      for (let i = 0; i < bodyCount; i += 2) {
        const i3 = i * 3;
        const bx = bodyPos[i3] * sc, by = bodyPos[i3 + 1] * sc, bz = bodyPos[i3 + 2] * sc;
        const nx = bodyNrm[i3], ny = bodyNrm[i3 + 1], nz = bodyNrm[i3 + 2];
        splat(
          bx * sxv + by * uxv + bz * ax + bfX,
          bx * syv + by * uyv + bz * ay + bfY,
          bx * szv + by * uzv + bz * az + bfZ,
          nx * sxv + ny * uxv + nz * ax,
          nx * syv + ny * uyv + nz * ay,
          nx * szv + ny * uzv + nz * az,
          bodyRgb[i3], bodyRgb[i3 + 1], bodyRgb[i3 + 2], WING_M, false
        );
      }
    }

    // Output grid with contact outline & twinkling petal motes.
    for (let r = 0; r < rows; r++) {
      const rowOff = r * cols;
      for (let c = 0; c < cols; c++) {
        const idx = rowOff + c;
        const cnt = cntBuf[idx];
        const d = cnt > 0 ? nearBuf[idx] : 99;
        outNear[idx] = d;
        if (cnt === 0) {
          outR[idx] = outG[idx] = outB[idx] = 0;
          outMat[idx] = 0;
          continue;
        }
        let closest = 99;
        if (r > 0 && nearBuf[idx - cols] < closest) closest = nearBuf[idx - cols];
        if (r < rows - 1 && nearBuf[idx + cols] < closest) closest = nearBuf[idx + cols];
        if (c > 0 && nearBuf[idx - 1] < closest) closest = nearBuf[idx - 1];
        if (c < cols - 1 && nearBuf[idx + 1] < closest) closest = nearBuf[idx + 1];
        const outline = 1 - OUTLINE * smoothstep(0.10, 0.50, d - closest);
        const mult = (outline * BRIGHTNESS) / cnt;

        let rr = rBuf[idx] * mult;
        let gg = gBuf[idx] * mult;
        let bb = bBuf[idx] * mult;
        const sp = sparkBuf[idx];
        if (sp > 0.3) {
          const sMix = Math.min(sp * 0.9, 1);
          rr += (255 - rr) * sMix;
          gg += (250 - gg) * sMix;
          bb += (216 - bb) * sMix;
        }
        outR[idx] = rr > 255 ? 255 : rr < 0 ? 0 : rr;
        outG[idx] = gg > 255 ? 255 : gg < 0 ? 0 : gg;
        outB[idx] = bb > 255 ? 255 : bb < 0 ? 0 : bb;
        outMat[idx] = sp > 0.65 ? SPARK_M : matBuf[idx];
      }
    }

    // 2-pass gap close so tulip chalices & sapphire paper read solid.
    for (let pass = 0; pass < 2; pass++) {
      for (let r = 1; r < rows - 1; r++) {
        const rowOff = r * cols;
        for (let c = 1; c < cols - 1; c++) {
          const idx = rowOff + c;
          const d = outNear[idx];
          const dl = outNear[idx - 1], dr = outNear[idx + 1];
          const maxH = dl > dr ? dl : dr;
          if (maxH < 99 && d > maxH + 0.09 && Math.abs(dl - dr) < 0.16) {
            outR[idx] = 0.5 * (outR[idx - 1] + outR[idx + 1]);
            outG[idx] = 0.5 * (outG[idx - 1] + outG[idx + 1]);
            outB[idx] = 0.5 * (outB[idx - 1] + outB[idx + 1]);
            outMat[idx] = outMat[idx - 1];
            outNear[idx] = maxH;
            continue;
          }
          const du = outNear[idx - cols], dd = outNear[idx + cols];
          const maxV = du > dd ? du : dd;
          if (maxV < 99 && d > maxV + 0.09 && Math.abs(du - dd) < 0.16) {
            outR[idx] = 0.5 * (outR[idx - cols] + outR[idx + cols]);
            outG[idx] = 0.5 * (outG[idx - cols] + outG[idx + cols]);
            outB[idx] = 0.5 * (outB[idx - cols] + outB[idx + cols]);
            outMat[idx] = outMat[idx - cols];
            outNear[idx] = maxV;
          }
        }
      }
    }

    // Blit ASCII glyphs with TRANSPARENT empty background so twinkling stars shine behind!
    const pixels = imageData.data;
    const stride = renderW * 4;
    let letterCount = 0;

    for (let r = 0; r < rows; r++) {
      const rowOff = r * cols;
      const pyBase = r * cellH * stride;
      for (let c = 0; c < cols; c++) {
        const idx = rowOff + c;
        const rr = outR[idx];
        const gg = outG[idx];
        const bb = outB[idx];
        const light = rr * 0.30 + gg * 0.59 + bb * 0.11;

        let chIdx = blankChar;
        if (light >= 7) {
          const tIdx = outMat[idx] * 3 + (light > 60 ? 1 : 0) + (light > 136 ? 1 : 0);
          const tok = flatTokens[tIdx];
          chIdx = tok[(c + 5 * r) % tokenLens[tIdx]];
          if (chIdx !== blankChar) letterCount++;
        }

        const pxBase = pyBase + c * cellW * 4;
        if (chIdx === blankChar) {
          for (let gy = 0; gy < cellH; gy++) {
            let p = pxBase + gy * stride;
            for (let gx = 0; gx < cellW; gx++) {
              pixels[p] = 0;
              pixels[p + 1] = 0;
              pixels[p + 2] = 0;
              pixels[p + 3] = 0;
              p += 4;
            }
          }
        } else {
          const glyph = atlasPixels[chIdx];
          const rInt = rr | 0;
          const gInt = gg | 0;
          const bInt = bb | 0;
          let gi = 0;
          for (let gy = 0; gy < cellH; gy++) {
            let p = pxBase + gy * stride;
            for (let gx = 0; gx < cellW; gx++) {
              const alpha = glyph[gi++];
              pixels[p] = (rInt * alpha) >> 8;
              pixels[p + 1] = (gInt * alpha) >> 8;
              pixels[p + 2] = (bInt * alpha) >> 8;
              pixels[p + 3] = 255;
              p += 4;
            }
          }
        }
      }
    }

    ctx.putImageData(imageData, 0, 0);

    // Update glow layer behind the bouquet
    glowCtx.globalCompositeOperation = "source-over";
    glowCtx.clearRect(0, 0, glowCanvas.width, glowCanvas.height);
    glowCtx.drawImage(canvas, 0, 0, glowCanvas.width, glowCanvas.height);

    // HUD update (~12 Hz)
    if (((elapsed * 12) | 0) !== (((elapsed - dt) * 12) | 0)) {
      const rot = ((yaw % 360) + 360) % 360;
      const pct = Math.round((bloomSum / 9) * 100);
      hudMetricsEl.textContent = `rotación ${rot.toFixed(1).padStart(5, "0")}° · luz ${pct}%`;
      hudLettersEl.textContent = `letras ${letterCount.toLocaleString("es-PE")} · mariposas 3`;
    }
  }

  function loop(now) {
    if (!lastNow) lastNow = now;
    const dt = Math.min((now - lastNow) / 1000, 0.05);
    lastNow = now;
    elapsed += dt;
    renderBackgroundStars();
    renderBouquetFrame(dt);
    renderStarExplosionFX(dt);
    requestAnimationFrame(loop);
  }

  // --- Controls & Touch Gestures ---
  const pointers = new Map();
  let dragging = false;
  let downX = 0, downY = 0;
  let movedDist = 0;
  let lastPinchDist = 0;
  let lastTapTime = 0;

  function setZoomMode(enable) {
    zoomed = enable;
    btnZoom.setAttribute("aria-pressed", String(enable));
    btnZoom.textContent = enable ? "Vista completa" : "Acercar";
    if (enable) {
      targetDist = 8.4;
      targetPanY = -1.15;
      targetTilt = 31.0;
      targetYaw = BASE_YAW;
      autoRotate = false;
      btnPlay.setAttribute("aria-pressed", "true");
      btnPlay.textContent = "Girar";
    } else {
      targetDist = BASE_DIST;
      targetPanY = BASE_PAN_Y;
      targetTilt = BASE_TILT;
      targetYaw = null;
      autoRotate = true;
      btnPlay.setAttribute("aria-pressed", "false");
      btnPlay.textContent = "Pausar";
    }
  }

  canvas.addEventListener("pointerdown", (e) => {
    markInteracted();
    canvas.setPointerCapture(e.pointerId);
    pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
    targetDist = targetPanY = targetTilt = targetYaw = null;

    if (pointers.size === 1) {
      dragging = true;
      downX = e.clientX;
      downY = e.clientY;
      movedDist = 0;
      velYaw = 0;
      velTilt = 0;
    } else if (pointers.size === 2) {
      dragging = false;
      const pts = Array.from(pointers.values());
      lastPinchDist = Math.hypot(pts[0].x - pts[1].x, pts[0].y - pts[1].y);
    }
  });

  canvas.addEventListener("pointermove", (e) => {
    if (!pointers.has(e.pointerId)) return;
    const prev = pointers.get(e.pointerId);
    const cur = { x: e.clientX, y: e.clientY };
    pointers.set(e.pointerId, cur);

    if (pointers.size === 1 && dragging) {
      const dx = cur.x - prev.x;
      const dy = cur.y - prev.y;
      movedDist += Math.hypot(dx, dy);
      const sens = 0.28 * (dist / BASE_DIST);
      yaw += dx * sens;
      tilt = clamp(tilt + dy * sens * 0.68, 8, 68);
      velYaw = dx * sens * 26;
      velTilt = dy * sens * 14;
    } else if (pointers.size === 2) {
      const pts = Array.from(pointers.values());
      const pinDist = Math.hypot(pts[0].x - pts[1].x, pts[0].y - pts[1].y);
      if (lastPinchDist > 0) {
        const delta = lastPinchDist - pinDist;
        dist = clamp(dist + delta * 0.042, 7.4, 22.0);
        panY = clamp(BASE_PAN_Y - (BASE_DIST - dist) * 0.14, -1.35, 0.8);
      }
      lastPinchDist = pinDist;
    }
  });

  const endPointer = (e) => {
    const wasTap = dragging && movedDist < 10;
    pointers.delete(e.pointerId);
    if (pointers.size === 0) dragging = false;
    if (pointers.size < 2) lastPinchDist = 0;

    if (wasTap) {
      if (downY < cssH * 0.36) {
        // Tap in the upper sky -> launch fresh exploding stars revealing PUCHITO <3!
        triggerStarExplosion(downX, downY);
      } else {
        const now = performance.now();
        if (now - lastTapTime < 280) {
          setZoomMode(!zoomed);
          lastTapTime = 0;
        } else {
          lastTapTime = now;
        }
      }
    }
  };
  canvas.addEventListener("pointerup", endPointer);
  canvas.addEventListener("pointercancel", endPointer);

  canvas.addEventListener(
    "wheel",
    (e) => {
      e.preventDefault();
      markInteracted();
      targetDist = targetPanY = targetTilt = targetYaw = null;
      dist = clamp(dist + e.deltaY * 0.012, 7.4, 22.0);
      panY = clamp(BASE_PAN_Y - (BASE_DIST - dist) * 0.14, -1.35, 0.8);
    },
    { passive: false }
  );

  btnStars.addEventListener("click", () => {
    markInteracted();
    if (zoomed) setZoomMode(false);
    triggerStarExplosion(skyCenterX, skyCenterY);
  });

  btnZoom.addEventListener("click", () => {
    markInteracted();
    setZoomMode(!zoomed);
  });

  btnPlay.addEventListener("click", () => {
    markInteracted();
    autoRotate = !autoRotate;
    btnPlay.setAttribute("aria-pressed", String(!autoRotate));
    btnPlay.textContent = autoRotate ? "Pausar" : "Girar";
  });

  btnMessage.addEventListener("click", () => {
    const shown = btnMessage.getAttribute("aria-pressed") === "true";
    btnMessage.setAttribute("aria-pressed", String(!shown));
    dedicationEl.classList.toggle("is-hidden", shown);
  });

  window.addEventListener("resize", () => {
    resize();
    if (showPhase === "hold") {
      for (const s of starNodes) {
        s.x = s.tx;
        s.y = s.ty;
      }
    }
  });

  async function boot() {
    buildBgStars();
    resize();
    try {
      const res = await fetch("./puchito.bin");
      if (!res.ok) throw new Error(`HTTP ${res.status}`);
      const buffer = await res.arrayBuffer();
      data = parseBouquet(buffer);
      loaderEl.classList.add("is-done");
      requestAnimationFrame(loop);
    } catch (err) {
      console.error(err);
      loaderEl.querySelector(".loader-text").textContent = "No se pudo cargar. Recarga la página.";
    }
  }

  boot();
})();
