/*!
 * math-engine.js — BAC Math Algeria
 * دراسة الدوال رمزياً، بدون Python وبدون أي مكتبة خارجية.
 * المتطلبات: متصفح يدعم BigInt (Chrome 67+ بما فيه Android).
 *
 * الاستعمال:  const r = MathEngine.analyzeFunction("exp(x)/(x+1)");
 * جميع النتائج الرمزية بصيغة LaTeX. القيم التقريبية لا تظهر إلا في الحقل approxZeros.
 */
(function (root) {
"use strict";

const UNKNOWN = "غير محسوم";
const UNKNOWN_TEX = "\\text{غير محسوم}";

class Undecided extends Error {}

/* ===================== 1. أعداد كسرية دقيقة ===================== */
const babs = a => (a < 0n ? -a : a);
const bgcd = (a, b) => { a = babs(a); b = babs(b); while (b) [a, b] = [b, a % b]; return a; };
function Q(p, q = 1n) {
  p = BigInt(p); q = BigInt(q);
  if (q === 0n) throw new Undecided("قسمة على صفر");
  if (q < 0n) { p = -p; q = -q; }
  const g = bgcd(p, q) || 1n;
  p /= g; q /= g;
  if (babs(p).toString().length > 400 || q.toString().length > 400) throw new Undecided("أعداد كبيرة جداً");
  return { t: "n", p, q, k: q === 1n ? `${p}` : `${p}/${q}` };
}
const ZERO = Q(0), ONE = Q(1), MONE = Q(-1), TWO = Q(2), HALF = Q(1, 2);
const qadd = (a, b) => Q(a.p * b.q + b.p * a.q, a.q * b.q);
const qmul = (a, b) => Q(a.p * b.p, a.q * b.q);
const qneg = a => Q(-a.p, a.q);
const qinv = a => Q(a.q, a.p);
const qsub = (a, b) => qadd(a, qneg(b));
const qsign = a => (a.p > 0n ? 1 : a.p < 0n ? -1 : 0);
const qcmp = (a, b) => qsign(qsub(a, b));
const qnum = a => Number(a.p) / Number(a.q);
const isInt = a => a.t === "n" && a.q === 1n;
const isEven = a => isInt(a) && a.p % 2n === 0n;
const isNum = (e, v) => e.t === "n" && e.q === 1n && e.p === BigInt(v);

/* ===================== 2. شجرة العبارة والتبسيط ===================== */
const X = { t: "x", k: "x" };
const PI = { t: "c", v: "pi", k: "pi" };
const E = { t: "c", v: "E", k: "E" };

const memoHas = new WeakMap();
function has(e) { // هل تحتوي العبارة على x ؟
  if (e.t === "x") return true;
  if (e.t === "n" || e.t === "c") return false;
  if (!memoHas.has(e))
    memoHas.set(e, e.t === "f" ? has(e.u) : e.t === "^" ? has(e.b) || has(e.e) : e.a.some(has));
  return memoHas.get(e);
}
function node(o) {
  o.k = o.t === "f" ? `${o.f}(${o.u.k})` : o.t === "^" ? `^(${o.b.k},${o.e.k})`
      : `${o.t}(${o.a.map(a => a.k).join(",")})`;
  if (o.k.length > 30000) throw new Undecided("العبارة أصبحت معقدة جداً");
  return o;
}
const byKey = (a, b) => (a < b ? -1 : a > b ? 1 : 0);

function splitCoef(e) {
  if (e.t === "n") return [e, ONE];
  if (e.t === "*" && e.a[0].t === "n")
    return [e.a[0], e.a.length === 2 ? e.a[1] : node({ t: "*", a: e.a.slice(1) })];
  return [ONE, e];
}
function add(...args) {
  const m = new Map();
  const push = e => {
    if (e.t === "+") return e.a.forEach(push);
    const [c, r] = splitCoef(e);
    const old = m.get(r.k);
    m.set(r.k, { c: old ? qadd(old.c, c) : c, r });
  };
  args.forEach(push);
  if (m.size > 300) throw new Undecided("عدد الحدود كبير جداً");
  const out = [...m.values()].filter(v => v.c.p !== 0n).sort((a, b) => byKey(a.r.k, b.r.k))
    .map(({ c, r }) => r === ONE || r.k === "1" ? c : c.k === "1" ? r
      : node({ t: "*", a: [c, ...(r.t === "*" ? r.a : [r])] }));
  return !out.length ? ZERO : out.length === 1 ? out[0] : node({ t: "+", a: out });
}
function mul(...args) {
  let coef = ONE, eExp = [];
  const m = new Map();
  const push = e => {
    if (e.t === "*") return e.a.forEach(push);
    if (e.t === "n") { coef = qmul(coef, e); return; }
    if (e.k === "E") { eExp.push(ONE); return; }
    if (e.t === "^" && e.b.k === "E") { eExp.push(e.e); return; }
    const b = e.t === "^" && e.e.t === "n" ? e.b : e;
    const x = e.t === "^" && e.e.t === "n" ? e.e : ONE;
    const old = m.get(b.k);
    m.set(b.k, { b, x: old ? qadd(old.x, x) : x, n: old ? old.n + 1 : 1, orig: e });
  };
  args.forEach(push);
  if (coef.p === 0n) return ZERO;
  const out = [];
  let again = false;
  const keep = p => {
    if (p.t === "n" || p.t === "*") again = true;
    out.push(p);
  };
  for (const v of m.values()) v.n === 1 ? out.push(v.orig) : keep(pow(v.b, v.x));
  if (eExp.length) keep(eExp.length === 1 && eExp[0].k === "1" ? E : pow(E, add(...eExp)));
  if (again) return mul(coef, ...out);
  if (!out.length) return coef;
  out.sort((a, b) => byKey(a.k, b.k));
  if (out.length === 1) {
    if (coef.k === "1") return out[0];
    if (out[0].t === "+") return add(...out[0].a.map(t => mul(coef, t)));
  }
  return node({ t: "*", a: coef.k === "1" ? out : [coef, ...out] });
}
const neg = e => mul(MONE, e);
const sub = (a, b) => add(a, neg(b));
const div = (a, b) => mul(a, pow(b, MONE));

function extractPower(m, q) { // m = out^q * rest
  let out = 1n, rest = m;
  for (let d = 2n; d < 2000n; d++) {
    const dq = d ** q;
    if (dq > rest) break;
    while (rest % dq === 0n) { rest /= dq; out *= d; }
  }
  return [out, rest];
}
function numPow(b, e) {
  if (b.p === 0n) { if (e.p > 0n) return ZERO; throw new Undecided("قسمة على صفر"); }
  if (babs(e.p) > 1000n || e.q > 100n) throw new Undecided("أس كبير جداً");
  if (e.q === 1n) return e.p >= 0n ? Q(b.p ** e.p, b.q ** e.p) : Q(b.q ** -e.p, b.p ** -e.p);
  if (b.p < 0n) {
    if (e.q % 2n === 0n) throw new Undecided("جذر زوجي لعدد سالب");
    const s = e.p % 2n === 0n ? ONE : MONE;
    return mul(s, numPow(qneg(b), e));
  }
  let r = e.p / e.q; if (e.p % e.q < 0n) r -= 1n;
  const f = e.p - r * e.q;
  const [out, rest] = extractPower(b.p ** f * b.q ** (e.q - f), e.q);
  const c = qmul(numPow(b, Q(r)), Q(out, b.q));
  if (rest === 1n) return c;
  const surd = node({ t: "^", b: Q(rest), e: Q(1n, e.q) });
  return c.k === "1" ? surd : node({ t: "*", a: [c, surd] });
}
function pow(b, e) {
  if (e.t === "n") {
    if (e.p === 0n) return ONE;
    if (e.k === "1") return b;
  }
  if (b.k === "1") return ONE;
  if (b.t === "n" && e.t === "n") return numPow(b, e);
  if (b.k === "E") {
    if (e.k === "0") return ONE;
    if (e.k === "1") return E;
    if (e.t === "f" && e.f === "log") return e.u;
    const [c, r] = splitCoef(e);
    if (r.t === "f" && r.f === "log") return pow(r.u, c);
    return node({ t: "^", b, e });
  }
  if (b.t === "^") {
    if (isInt(e)) return pow(b.b, mul(b.e, e));
    if (b.b.k === "E") return pow(E, mul(b.e, e));
    if (b.e.t === "n") {
      if (isEven(b.e)) return pow(fn("abs", b.b), qmul(b.e, e));
      if (b.e.q !== 1n) return pow(b.b, qmul(b.e, e));
    }
  }
  if (b.t === "*" && isInt(e)) return mul(...b.a.map(f => pow(f, e)));
  if (b.t === "f" && b.f === "abs" && isInt(e)) {
    if (isEven(e)) return pow(b.u, e);
    if (babs(e.p) > 1n) {
      const s = e.p > 0n ? ONE : MONE;
      return mul(pow(b.u, qsub(e, s)), pow(b, s));
    }
  }
  return node({ t: "^", b, e });
}
function leadingNegative(u) {
  if (u.t === "n") return u.p < 0n;
  if (u.t === "+") return splitCoef(u.a[u.a.length - 1])[0].p < 0n;
  return splitCoef(u)[0].p < 0n;
}
function piMultiple(u) {
  if (u.k === "0") return ZERO;
  if (u.k === "pi") return ONE;
  const [c, r] = splitCoef(u);
  return r.k === "pi" ? c : null;
}
const sqrtE = n => pow(Q(n), HALF);
function sinPi(q) { // sin(qπ) للقيم الشهيرة
  if (![1n, 2n, 3n, 4n, 6n].includes(q.q)) return null;
  let n = Number(((q.p * (12n / q.q)) % 24n + 24n) % 24n), s = ONE;
  if (n >= 12) { n -= 12; s = MONE; }
  if (n > 6) n = 12 - n;
  const v = { 0: ZERO, 2: HALF, 3: mul(HALF, sqrtE(2)), 4: mul(HALF, sqrtE(3)), 6: ONE }[n];
  return v === undefined ? null : mul(s, v);
}
function fn(f, u) {
  if (f === "sqrt") return pow(u, HALF);
  if (f === "exp") return pow(E, u);
  if (f === "ln") f = "log";
  if (f === "Abs") f = "abs";
  if (f === "log") {
    if (u.k === "1") return ZERO;
    if (u.k === "E") return ONE;
    if (u.t === "^" && u.b.k === "E") return u.e;
    if (u.t === "n" && u.p <= 0n) throw new Undecided("لوغاريتم عدد غير موجب");
  } else if (f === "abs") {
    if (u.t === "n") return u.p < 0n ? qneg(u) : u;
    if (u.t === "f" && u.f === "abs") return u;
    const [lo, hi] = iv(u);
    if (lo >= 0) return u;
    if (hi <= 0) return neg(u);
    if (leadingNegative(u)) return fn("abs", neg(u));
  } else {
    const even = f === "cos" || f === "cosh";
    if (f !== "acos" && leadingNegative(u)) return even ? fn(f, neg(u)) : neg(fn(f, neg(u)));
    const q = piMultiple(u);
    if (q && (f === "sin" || f === "cos" || f === "tan")) {
      const s = sinPi(q), c = sinPi(qadd(q, HALF));
      if (f === "sin" && s) return s;
      if (f === "cos" && c) return c;
      if (f === "tan" && s && c && c.k !== "0") return mul(s, pow(c, MONE));
    }
    if (u.k === "0") {
      if (f === "cosh") return ONE;
      if (f === "acos") return mul(HALF, PI);
      if (["sinh", "tanh", "asin", "atan"].includes(f)) return ZERO;
    }
    if (u.k === "1") {
      if (f === "asin") return mul(HALF, PI);
      if (f === "acos") return ZERO;
      if (f === "atan") return mul(Q(1, 4), PI);
    }
    if (u.k === "-1" && f === "acos") return PI;
  }
  return node({ t: "f", f, u });
}
/* إعادة بناء العبارة بعد استبدال عقد */
function rebuild(e, map) {
  const r = map(e);
  if (r) return r;
  if (e.t === "+") return add(...e.a.map(a => rebuild(a, map)));
  if (e.t === "*") return mul(...e.a.map(a => rebuild(a, map)));
  if (e.t === "^") return pow(rebuild(e.b, map), rebuild(e.e, map));
  if (e.t === "f") return fn(e.f, rebuild(e.u, map));
  return e;
}
const subs = (e, v) => rebuild(e, n => (n.t === "x" ? v : null));

/* ===================== 3. حساب المجالات العددية لإثبات الإشارة ===================== */
const ALL = [-Infinity, Infinity];
function widen(lo, hi) {
  if (Number.isNaN(lo)) lo = -Infinity;
  if (Number.isNaN(hi)) hi = Infinity;
  const pad = v => (Number.isFinite(v) && v !== 0 ? Math.abs(v) * 4e-15 + 1e-307 : 0);
  return [lo - pad(lo), hi + pad(hi)];
}
const imul = (a, b) => {
  const p = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]].map(v => (Number.isNaN(v) ? 0 : v));
  return widen(Math.min(...p), Math.max(...p));
};
const mono = (f, a) => widen(f(a[0]), f(a[1]));
function iv(e, x = ALL) {
  switch (e.t) {
    case "n": { const v = qnum(e); return e.q === 1n && Number.isSafeInteger(v) ? [v, v] : widen(v, v); }
    case "c": return widen(Math[e.v === "pi" ? "PI" : "E"], Math[e.v === "pi" ? "PI" : "E"]);
    case "x": return x;
    case "+": return e.a.map(a => iv(a, x)).reduce((s, a) => widen(s[0] + a[0], s[1] + a[1]));
    case "*": return e.a.map(a => iv(a, x)).reduce(imul);
    case "^": {
      const b = iv(e.b, x);
      if (e.e.t === "n" && e.e.q === 1n) {
        const n = Number(e.e.p), m = Math.abs(n);
        let lo = b[0] ** m, hi = b[1] ** m;
        if (m % 2 === 0) {
          const has0 = b[0] <= 0 && b[1] >= 0;
          [lo, hi] = [has0 ? 0 : Math.min(lo, hi), Math.max(lo, hi)];
        }
        const r = widen(lo, hi);
        if (n > 0) return r;
        if (r[0] > 0 || r[1] < 0) return widen(1 / r[1], 1 / r[0]);
        return r[0] === 0 && r[1] > 0 ? [widen(1 / r[1], 1)[0], Infinity] : ALL;
      }
      const y = iv(e.e, x);
      if (e.b.k === "E") return mono(Math.exp, y);
      if (b[0] > 0) {
        const l = mono(Math.log, b);
        return mono(Math.exp, imul(l, y));
      }
      if (e.e.t === "n" && e.e.p > 0n && b[0] >= 0) return mono(v => v ** qnum(e.e), b);
      return ALL;
    }
    case "f": {
      const u = iv(e.u, x);
      switch (e.f) {
        case "log": return u[1] <= 0 ? ALL : widen(u[0] > 0 ? Math.log(u[0]) : -Infinity, Math.log(u[1]));
        case "abs": return [u[0] <= 0 && u[1] >= 0 ? 0 : Math.min(Math.abs(u[0]), Math.abs(u[1])),
                            Math.max(Math.abs(u[0]), Math.abs(u[1]))];
        case "sin": case "cos": {
          if (!(u[1] - u[0] < 1e-6)) return [-1, 1];
          const a = Math[e.f](u[0]), b = Math[e.f](u[1]), pad = 1e-12 + (u[1] - u[0]);
          return [Math.max(-1, Math.min(a, b) - pad), Math.min(1, Math.max(a, b) + pad)];
        }
        case "tan": {
          if (!(u[1] - u[0] < 1e-6) || Math.abs(Math.cos(u[0])) < 1e-5) return ALL;
          return widen(Math.tan(u[0]) - 1e-12, Math.tan(u[1]) + 1e-12);
        }
        case "atan": case "sinh": case "tanh": return mono(Math[e.f], u);
        case "asin": return mono(Math.asin, [Math.max(-1, u[0]), Math.min(1, u[1])]);
        case "acos": return widen(Math.acos(Math.min(1, u[1])), Math.acos(Math.max(-1, u[0])));
        case "cosh": {
          const a = Math.cosh(u[0]), b = Math.cosh(u[1]);
          return widen(u[0] <= 0 && u[1] >= 0 ? 1 : Math.min(a, b), Math.max(a, b));
        }
      }
    }
  }
  return ALL;
}

/* ===================== 4. النشر والتوحيد في كسر واحد ===================== */
function expand(e, depth = 0) {
  if (depth > 30) return e;
  if (e.t === "+") return add(...e.a.map(a => expand(a, depth + 1)));
  if (e.t === "^" && e.b.t === "+" && isInt(e.e) && e.e.p > 1n && e.e.p <= 12n) {
    let r = ONE;
    for (let i = 0n; i < e.e.p; i++) r = product(r, e.b, depth);
    return r;
  }
  if (e.t === "*") return e.a.reduce((r, a) => product(r, a.t === "^" ? expand(a, depth + 1) : a, depth), ONE);
  return e;
}
function product(a, b, depth) {
  const A = a.t === "+" ? a.a : [a], B = b.t === "+" ? b.a : [b];
  if (A.length * B.length > 600) throw new Undecided("نشر كبير جداً");
  const out = [];
  for (const p of A) for (const q of B) {
    const m = mul(p, q);
    // قد ينتج عن الضرب عامل مجموع جديد (مثل √u·√u = u)
    const again = m.t === "+" || (m.t === "*" && m.a.some(f => f.t === "+"));
    out.push(again && m.k !== p.k && m.k !== q.k ? expand(m, depth + 1) : m);
  }
  return add(...out);
}
/* تحليل الحد إلى معامل وعوامل {أساس ← أس كسري} */
function factorsOf(t) {
  let c = ONE;
  const m = new Map();
  for (const f of t.t === "*" ? t.a : [t]) {
    if (f.t === "n") { c = qmul(c, f); continue; }
    let b = f, x = ONE;
    if (f.t === "^" && f.b.k === "E") {
      const [k, r] = splitCoef(f.e);
      b = node({ t: "^", b: E, e: r }); x = k;
      if (r.k === "1") b = E;
    } else if (f.t === "^" && f.e.t === "n") { b = f.b; x = f.e; }
    m.set(b.k, { b, x });
  }
  return { c, m };
}
const powF = (b, x) => (b.k === "E" ? pow(E, x) : b.t === "^" && b.b.k === "E" ? pow(E, mul(x, b.e)) : pow(b, x));
const fromMap = m => mul(ONE, ...[...m.values()].map(v => powF(v.b, v.x)));
function together(e) { // {n: بسط منشور, d: Map للمقام}
  if (e.t === "+") {
    const ps = e.a.map(a => together(a));
    const D = new Map();
    for (const p of ps) for (const [k, v] of p.d)
      if (!D.has(k) || qcmp(v.x, D.get(k).x) > 0) D.set(k, v);
    const n = add(...ps.map(p => {
      let r = p.n;
      for (const [k, v] of D) {
        const x = p.d.has(k) ? qsub(v.x, p.d.get(k).x) : v.x;
        if (x.p !== 0n) r = mul(r, powF(v.b, x));
      }
      return expand(r);
    }));
    return reduce(n, D);
  }
  if (e.t === "*") {
    let n = ONE;
    const D = new Map();
    for (const f of e.a) {
      const p = together(f);
      n = mul(n, p.n);
      for (const [k, v] of p.d) D.set(k, { b: v.b, x: D.has(k) ? qadd(D.get(k).x, v.x) : v.x });
    }
    return reduce(expand(n), D);
  }
  if (e.t === "^") {
    if (e.b.k === "E") {
      const [c] = splitCoef(e.e);
      return c.p < 0n ? { n: ONE, d: factorsOf(pow(E, neg(e.e))).m } : { n: e, d: new Map() };
    }
    if (e.e.t === "n") {
      if (isInt(e.e)) {
        const p = together(e.b);
        const k = e.e.p > 0n ? e.e : qneg(e.e);
        const num = pow(p.n, k), den = pow(fromMap(p.d), k);
        if (e.e.p > 0n) return { n: expand(num), d: factorsOf(den).m };
        if (p.n.k === "0") throw new Undecided("قسمة على صفر");
        const f = factorsOf(num);
        return reduce(expand(mul(den, qinv(f.c))), f.m);
      }
      if (e.e.p < 0n) return { n: ONE, d: new Map([[e.b.k, { b: e.b, x: qneg(e.e) }]]) };
    }
  }
  return { n: e, d: new Map() };
}
function commonFactor(terms) {
  const fs = terms.map(factorsOf), g = new Map();
  for (const [k, v] of fs[0].m) {
    if (!has(v.b) && !(v.b.k === "E")) continue;
    let x = v.x, all = true;
    for (const f of fs) {
      if (!f.m.has(k)) { all = false; break; }
      if (qcmp(f.m.get(k).x, x) < 0) x = f.m.get(k).x;
    }
    if (all && x.p > 0n) g.set(k, { b: v.b, x });
  }
  return g;
}
function reduce(n, D) { // اختزال العوامل المشتركة مع المقام
  D = new Map(D);
  if (n.k === "0") return { n, d: D };
  const g = commonFactor(n.t === "+" ? n.a : [n]);
  for (const [k, v] of g) {
    if (!D.has(k)) continue;
    const x = qcmp(v.x, D.get(k).x) < 0 ? v.x : D.get(k).x;
    n = expand(add(...(n.t === "+" ? n.a : [n]).map(t => mul(t, powF(v.b, qneg(x))))));
    const rest = qsub(D.get(k).x, x);
    rest.p === 0n ? D.delete(k) : D.set(k, { b: v.b, x: rest });
  }
  return { n, d: D };
}
function pretty(e) { // صيغة محللة للعرض
  const { n, d } = together(e);
  let top = n;
  if (n.t === "+") {
    const g = commonFactor(n.a);
    if (g.size) {
      const inv = [...g.values()].map(v => powF(v.b, qneg(v.x)));
      const rest = add(...n.a.map(t => mul(t, ...inv)));
      return { g: fromMap(g), rest, d };
    }
  }
  return { g: ONE, rest: top, d };
}

/* إشارة ثابتة: 1 أو -1 أو 0 (مثبتة) أو null */
function sign(e) {
  if (e.t === "n") return qsign(e);
  let [lo, hi] = iv(e);
  if (lo > 0) return 1;
  if (hi < 0) return -1;
  try {
    const { n } = together(expand(e));
    if (n.k === "0") return 0;
    [lo, hi] = iv(n);
    if (n.t === "n") return iv(e)[0] >= 0 ? 1 * Math.abs(qsign(n)) : null;
  } catch (err) { if (!(err instanceof Undecided)) throw err; }
  return null;
}
const approx = e => { const [a, b] = iv(e); return (a + b) / 2; };
function compare(a, b) { // ترتيب ثابتين
  if (a === b) return 0;
  if (typeof a === "number") return a < 0 ? -1 : 1;
  if (typeof b === "number") return b < 0 ? 1 : -1;
  if (a.k === b.k) return 0;
  const s = sign(sub(a, b));
  if (s === null) throw new Undecided("تعذر ترتيب قيمتين");
  return s;
}
const isFin = v => typeof v !== "number";

/* ===================== 5. القراءة (قائمة بيضاء، دون eval) ===================== */
const FUNCS = ["sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "exp", "log", "ln", "sqrt", "abs", "Abs"];
const NAMES = new Set([...FUNCS, "pi", "E", "e", "x"]);
const BAD = "صيغة غير مقبولة. مثال: exp(x)/(x+1)";

function parseRaw(text) {
  text = String(text).trim().replace(/\|([^|]+)\|/g, "Abs($1)").replace(/\*\*/g, "^");
  if (!text || text.length > 150 || !/^[0-9A-Za-z+\-*/^(). ]+$/.test(text) ||
      /\.\s*[A-Za-z]|\^\s*\d{4}/.test(text) || (text.match(/[A-Za-z]+/g) || []).some(w => !NAMES.has(w)))
    throw new Error(BAD);
  const tok = text.match(/\d+(\.\d*)?|\.\d+|[A-Za-z]+|\S/g);
  let i = 0, depth = 0;
  const peek = () => tok[i];
  const eat = t => { if (tok[i++] !== t) throw new Error(BAD); };
  const starts = () => peek() !== undefined && /^[0-9A-Za-z.(]/.test(peek());
  const rn = (op, ...a) => ({ op, a });
  function expr() {
    if (++depth > 60) throw new Error(BAD);
    let v = term();
    while (peek() === "+" || peek() === "-") {
      const o = tok[i++], w = term();
      v = rn("+", v, o === "+" ? w : rn("neg", w));
    }
    depth--;
    return v;
  }
  function term() {
    let v = unary();
    for (;;) {
      if (peek() === "*") { i++; v = rn("*", v, unary()); }
      else if (peek() === "/") { i++; v = rn("*", v, rn("^", unary(), rn("num", Q(-1)))); }
      else if (starts()) v = rn("*", v, power());
      else return v;
    }
  }
  function unary() {
    if (++depth > 60) throw new Error(BAD);
    let v;
    if (peek() === "-") { i++; v = rn("neg", unary()); }
    else if (peek() === "+") { i++; v = unary(); }
    else v = power();
    depth--;
    return v;
  }
  function power() {
    const v = atom();
    if (peek() === "^") { i++; return rn("^", v, unary()); }
    return v;
  }
  function atom() {
    const t = tok[i++];
    if (t === undefined) throw new Error(BAD);
    if (/^[\d.]/.test(t)) {
      const m = /^(\d*)(?:\.(\d*))?$/.exec(t);
      if (!m || !(m[1] || m[2])) throw new Error(BAD);
      const dec = m[2] || "";
      return rn("num", Q(BigInt((m[1] || "0") + dec), 10n ** BigInt(dec.length)));
    }
    if (t === "(") { const v = expr(); eat(")"); return v; }
    if (t === "x") return rn("x");
    if (t === "pi") return rn("const", PI);
    if (t === "e" || t === "E") return rn("const", E);
    if (FUNCS.includes(t)) {
      let exp = null, u;
      if (peek() === "^") { i++; exp = atom(); }
      if (peek() === "(") { i++; u = expr(); eat(")"); }
      else { // مثل sin 2x
        u = unary();
        while (starts() && !FUNCS.includes(peek())) u = rn("*", u, power());
      }
      const v = { op: "fn", f: t, a: [u] };
      return exp ? rn("^", v, exp) : v;
    }
    throw new Error(BAD);
  }
  const res = expr();
  if (i !== tok.length) throw new Error(BAD);
  return res;
}
function build(r) {
  switch (r.op) {
    case "num": case "const": return r.a[0];
    case "x": return X;
    case "+": return add(build(r.a[0]), build(r.a[1]));
    case "*": return mul(build(r.a[0]), build(r.a[1]));
    case "neg": return neg(build(r.a[0]));
    case "^": return pow(build(r.a[0]), build(r.a[1]));
    default: return fn(r.f, build(r.a[0]));
  }
}

/* ===================== 6. كثيرات الحدود وحل المعادلات ===================== */
const none = () => ({ roots: [], complete: true, families: [] });
const unknownZeros = () => ({ roots: [], complete: false, families: [] });
function merge(list) {
  const out = none();
  for (const z of list) {
    for (const r of z.roots) if (!out.roots.some(s => compare(r, s) === 0)) out.roots.push(r);
    out.families.push(...z.families.filter(f => !out.families.includes(f)));
    out.complete = out.complete && z.complete;
    out.everywhere = out.everywhere || z.everywhere;
  }
  return out;
}
const horner = (c, v) => c.reduceRight((s, a) => qadd(qmul(s, v), a), ZERO); // c[i] معامل u^i
function polyDivide(a, b) {
  const r = a.slice(), q = [];
  for (let i = a.length - b.length; i >= 0; i--) {
    const f = qmul(r[i + b.length - 1], qinv(b[b.length - 1]));
    q[i] = f;
    b.forEach((v, j) => (r[i + j] = qsub(r[i + j], qmul(f, v))));
  }
  r.length = b.length - 1;
  while (r.length && r[r.length - 1].p === 0n) r.pop();
  return [q, r];
}
function sturmCount(c) { // عدد الجذور الحقيقية المختلفة (مبرهنة Sturm)
  const seq = [c, c.slice(1).map((v, i) => qmul(v, Q(i + 1)))];
  while (seq[seq.length - 1].length > 1) {
    const r = polyDivide(seq[seq.length - 2], seq[seq.length - 1])[1];
    if (!r.length) break;
    seq.push(r.map(qneg));
  }
  const changes = dir => {
    const s = seq.map(p => qsign(p[p.length - 1]) * (dir < 0 && p.length % 2 === 0 ? -1 : 1));
    return s.filter((v, i) => i && v !== s[i - 1]).length;
  };
  return changes(-1) - changes(1);
}
function divisors(n) {
  n = babs(n);
  if (n > 1000000n) return null;
  const m = Number(n), out = [];
  for (let d = 1; d * d <= m; d++) if (m % d === 0) out.push(d, m / d);
  return out;
}
function solvePoly(c) { // جذور Σ c[i] u^i = 0 ، المعاملات ثوابت
  c = c.slice();
  const res = none();
  while (c.length && sign(c[c.length - 1]) === 0) c.pop();
  if (!c.length) return Object.assign(res, { everywhere: true });
  if (sign(c[c.length - 1]) === null) return unknownZeros();
  if (c[0].k === "0") {
    res.roots.push(ZERO);
    while (c[0].k === "0") c.shift();
  }
  const rational = c.every(v => v.t === "n");
  if (rational && c.length > 3) {
    let lcm = 1n;
    c.forEach(v => (lcm = (lcm / bgcd(lcm, v.q)) * v.q));
    const P = divisors((c[0].p * lcm) / c[0].q), L = divisors((c[c.length - 1].p * lcm) / c[c.length - 1].q);
    if (P && L) for (const p of P) for (const q of L) for (const s of [1, -1]) {
      const r = Q(s * p, q);
      while (c.length > 1 && horner(c, r).p === 0n) {
        if (!res.roots.some(t => t.k === r.k)) res.roots.push(r);
        c = polyDivide(c, [qneg(r), ONE])[0];
      }
    }
  }
  const n = c.length - 1;
  if (n <= 0) return res;
  if (n === 1) return merge([res, { ...none(), roots: [expand(neg(div(c[0], c[1])))] }]);
  if (n === 2) {
    const [C, B, A] = c;
    const disc = expand(sub(mul(B, B), mul(Q(4), A, C)));
    const s = sign(disc);
    if (s === null) return merge([res, unknownZeros()]);
    if (s < 0) return res;
    const inv = pow(mul(TWO, A), MONE);
    const rs = (s === 0 ? [ZERO] : [neg(sqrtOf(disc)), sqrtOf(disc)]).map(d => expand(mul(add(neg(B), d), inv)));
    return merge([res, { ...none(), roots: rs }]);
  }
  // u^k = y
  let k = 0n;
  c.forEach((v, i) => { if (sign(v) !== 0) k = bgcd(k, BigInt(i)); });
  if (k > 1n) {
    const y = solvePoly(c.filter((_, i) => BigInt(i) % k === 0n));
    const list = y.roots.map(r => {
      const s = sign(r);
      if (s === null) return unknownZeros();
      return { ...none(), roots: nthRoots(r, s, k) };
    });
    return merge([res, { ...none(), complete: y.complete }, ...list]);
  }
  if (rational && sturmCount(c) === 0) return res;
  return merge([res, unknownZeros()]);
}
const sqrtOf = v => pow(v, HALF);
function nthRoots(r, s, n) {
  if (s === 0) return [ZERO];
  const p = pow(s > 0 ? r : neg(r), Q(1n, n));
  if (n % 2n === 0n) return s > 0 ? [neg(p), p] : [];
  return [s > 0 ? p : neg(p)];
}
function trigFamily(name, u, r) {
  const s = sign(r);
  if (name !== "tan") {
    const t = sign(sub(mul(r, r), ONE));
    if (t === null) return unknownZeros();
    if (t > 0) return none();
  }
  const a = expand(diff(u));
  if (has(a) || s === null) return unknownZeros();
  const arg = tex(u);
  const base = fn(name === "sin" ? "asin" : name === "cos" ? "acos" : "atan", r);
  let text;
  if (s === 0) text = `${arg}=${name === "cos" ? "\\frac{\\pi}{2}+" : ""}k\\pi`;
  else if (name === "tan") text = `${arg}=${tex(base)}+k\\pi`;
  else if (name === "cos") text = `${arg}=\\pm ${tex(base)}+2k\\pi`;
  else text = `${arg}=${tex(base)}+2k\\pi\\ \\text{أو}\\ ${arg}=\\pi-\\left(${tex(base)}\\right)+2k\\pi`;
  return { roots: [], complete: false, families: [text + ",\\ k\\in\\mathbb{Z}"] };
}
function invert(g, r, depth) { // حل g(x) = r
  if (g.t === "x") return { ...none(), roots: [r] };
  const s = sign(r);
  if (g.k === "E" || !has(g)) return unknownZeros();
  if (g.t === "^" && g.b.k === "E")
    return s === null ? unknownZeros() : s <= 0 ? none() : invert(g.e, fn("log", r), depth + 1);
  if (g.t === "f") {
    if (g.f === "log") return invert(g.u, pow(E, r), depth + 1);
    if (g.f === "abs") {
      if (s === null) return unknownZeros();
      if (s < 0) return none();
      return merge((s === 0 ? [ZERO] : [r, neg(r)]).map(v => invert(g.u, v, depth + 1)));
    }
    if (g.f === "sin" || g.f === "cos" || g.f === "tan") return trigFamily(g.f, g.u, r);
    const inverse = { asin: "sin", acos: "cos", atan: "tan" }[g.f];
    if (inverse) {
      const lo = g.f === "acos" ? ZERO : neg(mul(HALF, PI)), hi = g.f === "acos" ? PI : mul(HALF, PI);
      const a = sign(sub(r, lo)), b = sign(sub(hi, r));
      if (a === null || b === null) return unknownZeros();
      if (a < 0 || b < 0 || (g.f === "atan" && (a === 0 || b === 0))) return none();
      return invert(g.u, fn(inverse, r), depth + 1);
    }
  }
  return zeros(sub(g, r), depth + 1);
}
function findAbs(e) {
  if (e.t === "f") return e.f === "abs" && has(e) ? e : findAbs(e.u);
  if (e.t === "^") return findAbs(e.b) || findAbs(e.e);
  if (e.a) for (const a of e.a) { const r = findAbs(a); if (r) return r; }
  return null;
}
/* جميع أصفار العبارة (دون مراعاة المجال؛ الترشيح لاحقاً) */
function zeros(e, depth = 0) {
  if (depth > 8) return unknownZeros();
  try {
    if (!has(e)) {
      const s = sign(e);
      return s === 0 ? { ...none(), everywhere: true } : s === null ? unknownZeros() : none();
    }
    const [lo, hi] = iv(e);
    if (lo > 0 || hi < 0) return none();
    const ab = findAbs(e);
    if (ab) { // تجزئة القيمة المطلقة
      const list = [1, -1].map(s => {
        const g = rebuild(e, n => (n.k === ab.k ? mul(Q(s), ab.u) : null));
        const z = zeros(g, depth + 1);
        const roots = [];
        let complete = z.complete && !z.everywhere;
        for (const r of z.roots) {
          const t = sign(subs(ab.u, r));
          if (t === null) complete = false;
          else if (t === s || t === 0) roots.push(r);
        }
        return { roots, complete, families: z.families };
      });
      return merge(list);
    }
    const n = together(e).n;
    if (n.k === "0") return { ...none(), everywhere: true };
    if (!has(n)) return none();
    if (n.t !== "+") {
      const fs = [...factorsOf(n).m.values()].filter(v => has(v.b));
      return merge(fs.map(v => {
        if (v.b.k === "E" || (v.b.t === "^" && v.b.b.k === "E")) return none();
        if (v.b.t === "+") return v.x.p > 0n ? zeros(v.b, depth + 1) : none();
        if (v.x.p < 0n) return none();
        if (v.b.t === "x" || v.b.t === "f") return invert(v.b, ZERO, depth + 1);
        return unknownZeros();
      }));
    }
    const g = commonFactor(n.a);
    if (g.size) {
      const inv = [...g.values()].map(v => powF(v.b, qneg(v.x)));
      return merge([zeros(fromMap(g), depth + 1), zeros(add(...n.a.map(t => mul(t, ...inv))), depth + 1)]);
    }
    return sumZeros(n, depth);
  } catch (err) {
    if (err instanceof Undecided) return unknownZeros();
    throw err;
  }
}
function sumZeros(n, depth) {
  const terms = n.a.map(factorsOf);
  const atoms = new Map();
  for (const t of terms) for (const [k, v] of t.m) if (has(v.b)) atoms.set(k, v.b);
  if (atoms.size === 1) {
    const B = [...atoms.values()][0], key = [...atoms.keys()][0];
    let L = 1n;
    terms.forEach(t => { if (t.m.has(key)) { const q = t.m.get(key).x.q; L = (L / bgcd(L, q)) * q; } });
    const coef = [];
    for (const t of terms) {
      const x = t.m.has(key) ? t.m.get(key).x : ZERO;
      const d = Number((x.p * L) / x.q);
      if (d < 0 || d > 60) return unknownZeros();
      const rest = new Map(t.m); rest.delete(key);
      coef[d] = add(coef[d] || ZERO, mul(t.c, fromMap(rest)));
    }
    for (let i = 0; i < coef.length; i++) coef[i] = coef[i] || ZERO;
    if (B.t === "+" && L === 1n) return unknownZeros();
    const u = solvePoly(coef);
    if (u.everywhere) return u;
    const list = u.roots.map(r => {
      let target = r;
      if (L > 1n) {
        const s = sign(r);
        if (s === null) return unknownZeros();
        if (s < 0) return none();
        target = expand(pow(r, Q(L)));
      }
      if (B.k === "E") return unknownZeros();
      if (B.t === "^" && B.b.k === "E") {
        const s = sign(target);
        return s === null ? unknownZeros() : s <= 0 ? none() : invert(B.e, fn("log", target), depth + 1);
      }
      return invert(B, target, depth + 1);
    });
    return merge([{ ...none(), complete: u.complete }, ...list]);
  }
  // جذر تربيعي واحد: A + B√R = 0  ⇔  A² = B²R و AB ≤ 0
  for (const [key, R] of atoms) {
    const A = [], B = [];
    let ok = terms.some(t => t.m.has(key) && t.m.get(key).x.q === 2n);
    for (const t of terms) {
      const x = t.m.has(key) ? t.m.get(key).x : ZERO;
      const rest = new Map(t.m); rest.delete(key);
      const v = mul(t.c, fromMap(rest));
      if (x.k === "0") A.push(v);
      else if (x.k === "1/2") B.push(v);
      else ok = false;
    }
    if (!ok) continue;
    const a = add(...A), b = add(...B);
    const z = zeros(expand(sub(mul(a, a), mul(b, b, R))), depth + 1);
    if (z.everywhere) return unknownZeros();
    const roots = [];
    let complete = z.complete;
    for (const r of z.roots) {
      const sa = sign(subs(a, r)), sb = sign(subs(b, r));
      if (sa === null || sb === null) complete = false;
      else if (sa * sb <= 0) roots.push(r);
    }
    return { roots, complete, families: z.families };
  }
  return unknownZeros();
}

/* ===================== 7. المجالات ===================== */
const NEG = -Infinity, POS = Infinity;
const interval = (a, b, lo = true, ro = true) => ({ a, b, lo, ro }); // lo/ro : مفتوح
const contains = (I, p) => {
  const l = compare(p, I.a), r = compare(p, I.b);
  return (l > 0 || (l === 0 && !I.lo)) && (r < 0 || (r === 0 && !I.ro));
};
const inSet = (ivs, p) => ivs.some(I => contains(I, p));

function samples(a, b) {
  const la = a === NEG ? null : approx(a), lb = b === POS ? null : approx(b);
  let pts;
  if (la === null && lb === null) pts = [0, 1, -1, 0.5, 3];
  else if (la === null) pts = [Math.floor(lb) - 1, lb - 0.5, lb - 3, lb - 10];
  else if (lb === null) pts = [Math.ceil(la) + 1, la + 0.5, la + 3, la + 10];
  else pts = [0.5, 0.25, 0.75, 0.375].map(f => la + (lb - la) * f);
  return pts.filter(v => (la === null || v > la) && (lb === null || v < lb));
}
function signOn(g, a, b) { // إشارة g على مجال لا تنعدم فيه
  for (const v of samples(a, b)) {
    const [lo, hi] = iv(g, [v, v]);
    if (lo > 0) return 1;
    if (hi < 0) return -1;
  }
  return null;
}
function sortValues(list) {
  return list.slice().sort((p, q) => compare(p, q));
}
function splitAt(I, pts) {
  const inside = sortValues(pts.filter(p => compare(p, I.a) > 0 && compare(p, I.b) < 0));
  return [I.a, ...inside, I.b];
}
/* تقييد المجال بالشرط c {>,>=,!=} 0 */
function restrict(ivs, c, op) {
  if (!has(c)) {
    const s = sign(c);
    if (s === null) throw new Undecided("شرط ثابت غير محسوم");
    return (op === ">" ? s > 0 : op === ">=" ? s >= 0 : s !== 0) ? ivs : [];
  }
  const [lo] = iv(c);
  if (lo > 0 || (op === ">=" && lo >= 0)) return ivs;
  const z = zeros(c);
  if (z.everywhere) return op === ">=" ? ivs : [];
  if (!z.complete) {
    const err = new Undecided("تعذر حل شرط المجال");
    err.condition = `${tex(c)}${{ ">": ">0", ">=": "\\geq 0", "!=": "\\neq 0" }[op]}`;
    err.families = z.families;
    throw err;
  }
  const out = [];
  for (const I of ivs) {
    const pts = splitAt(I, z.roots);
    const pieces = [];
    for (let i = 0; i + 1 < pts.length; i++) {
      const a = pts[i], b = pts[i + 1];
      let ok = true;
      if (op !== "!=") {
        const s = signOn(c, a, b);
        if (s === null) throw new Undecided("تعذر تحديد إشارة شرط المجال");
        ok = s > 0;
      }
      if (ok) pieces.push(interval(a, b, i === 0 ? I.lo : true, i + 2 === pts.length ? I.ro : true));
    }
    // طرفا المجال والنقط الداخلية التي ينعدم عندها الشرط
    if (op === ">=") {
      for (const r of z.roots) {
        if (!contains(I, r)) continue;
        let touched = false;
        for (const p of pieces) {
          if (compare(p.a, r) === 0) { p.lo = false; touched = true; }
          if (compare(p.b, r) === 0) { p.ro = false; touched = true; }
        }
        if (!touched) pieces.push(interval(r, r, false, false));
      }
    } else {
      for (const p of pieces) {
        if (z.roots.some(r => compare(p.a, r) === 0)) p.lo = true;
        if (z.roots.some(r => compare(p.b, r) === 0)) p.ro = true;
      }
    }
    pieces.sort((p, q) => compare(p.a, q.a));
    for (const p of pieces) { // دمج القطع المتلاصقة
      const last = out[out.length - 1];
      if (last && compare(last.b, p.a) === 0 && (!last.ro || !p.lo)) { last.b = p.b; last.ro = p.ro; }
      else out.push(p);
    }
  }
  return out;
}
/* المجال من العبارة الأصلية قبل أي تبسيط */
function domainOf(raw) {
  let ivs = [interval(NEG, POS)];
  const restrictions = [], undecided = [];
  const apply = (c, op) => {
    try { ivs = restrict(ivs, c, op); }
    catch (err) {
      if (!(err instanceof Undecided)) throw err;
      (err.families && err.families.length ? restrictions : undecided)
        .push({ condition: err.condition || UNKNOWN_TEX, families: err.families || [] });
    }
  };
  (function walk(r) {
    if (r.op === "num" || r.op === "const" || r.op === "x") return;
    r.a.forEach(walk);
    if (!ivs.length) return;
    if (r.op === "^") {
      const b = build(r.a[0]), e = build(r.a[1]);
      if (has(e)) { if (b.k !== "E") apply(b, ">"); }
      else if (isInt(e)) { if (e.p < 0n) apply(b, "!="); }
      else {
        const s = sign(e);
        if (s === null) undecided.push({ condition: UNKNOWN_TEX, families: [] });
        else apply(b, s < 0 ? ">" : ">=");
      }
    } else if (r.op === "fn") {
      const u = build(r.a[0]);
      if (r.f === "log" || r.f === "ln") apply(u, ">");
      else if (r.f === "sqrt") apply(u, ">=");
      else if (r.f === "asin" || r.f === "acos") { apply(add(u, ONE), ">="); apply(sub(ONE, u), ">="); }
      else if (r.f === "tan") apply(fn("cos", u), "!=");
    }
  })(raw);
  if (!ivs.length) throw new Error("مجال التعريف خالٍ");
  const kind = undecided.length ? "unknown" : restrictions.length ? "periodic" : "intervals";
  return { kind, intervals: ivs, restrictions, undecided };
}
function parseFunction(text) {
  const raw = parseRaw(text);
  const domain = domainOf(raw);
  return { f: build(raw), domain };
}
const parts = d => (d.kind === "intervals" ? d.intervals : null);

function texBound(v) { return v === NEG ? "-\\infty" : v === POS ? "+\\infty" : tex(v); }
function texIntervals(ivs) {
  if (ivs.length === 1 && ivs[0].a === NEG && ivs[0].b === POS) return "\\mathbb{R}";
  return ivs.map(I => I.a !== NEG && I.b !== POS && compare(I.a, I.b) === 0 ? `\\left\\{${tex(I.a)}\\right\\}`
    : `\\left${I.lo ? "]" : "["}${texBound(I.a)};${texBound(I.b)}\\right${I.ro ? "[" : "]"}`).join("\\cup ");
}
function texDomain(d) {
  if (d.kind === "intervals") return texIntervals(d.intervals);
  if (d.kind === "unknown")
    return `${UNKNOWN_TEX}:\\ ${d.undecided.concat(d.restrictions).map(r => r.condition).join(",\\ ")}`;
  const conds = d.restrictions.map(r => `${r.condition}\\ \\left(\\text{القيم الحرجة: }${r.families.join(";\\ ")}\\right)`);
  return `\\left\\{x\\in ${texIntervals(d.intervals)}:\\ ${conds.join(",\\ ")}\\right\\}`;
}

/* ===================== 8. الاشتقاق ===================== */
function diff(e) {
  if (!has(e)) return ZERO;
  switch (e.t) {
    case "x": return ONE;
    case "+": return add(...e.a.map(diff));
    case "*": return add(...e.a.map((f, i) => mul(diff(f), ...e.a.filter((_, j) => j !== i))));
    case "^":
      if (!has(e.e)) return mul(e.e, pow(e.b, add(e.e, MONE)), diff(e.b));
      if (e.b.k === "E") return mul(e, diff(e.e));
      return mul(e, add(mul(diff(e.e), fn("log", e.b)), mul(e.e, diff(e.b), pow(e.b, MONE))));
    case "f": {
      const u = e.u, du = diff(u), sq = () => pow(sub(ONE, mul(u, u)), Q(-1, 2));
      const d = {
        sin: () => fn("cos", u), cos: () => neg(fn("sin", u)),
        tan: () => pow(fn("cos", u), Q(-2)),
        log: () => pow(u, MONE),
        abs: () => mul(u, pow(e, MONE)),
        asin: sq, acos: () => neg(sq()), atan: () => pow(add(ONE, mul(u, u)), MONE),
        sinh: () => fn("cosh", u), cosh: () => fn("sinh", u),
        tanh: () => pow(fn("cosh", u), Q(-2))
      }[e.f]();
      return mul(du, d);
    }
  }
  return ZERO;
}

/* ===================== 9. النهايات (مقاربات متقطعة) ===================== */
/* كل حد: c · exp(Σ k[m] t^m) · t^a · (ln t)^b  عندما t → +∞ */
const O = (a = ZERO, b = ZERO, k = {}) => ({ a, b, k });
const O1 = O();
const ksign = c => { const s = sign(c); if (s === null) throw new Undecided("معامل غير محسوم"); return s; };
function ocmp(p, q) {
  const ms = [...new Set([...Object.keys(p.k), ...Object.keys(q.k)])]
    .map(s => { const [n, d = "1"] = s.split("/"); return Q(BigInt(n), BigInt(d)); }).sort((a, b) => qcmp(b, a));
  for (const m of ms) {
    const s = ksign(sub(p.k[m.k] || ZERO, q.k[m.k] || ZERO));
    if (s) return s;
  }
  return qcmp(p.a, q.a) || qcmp(p.b, q.b);
}
function omul(p, q) {
  const k = { ...p.k };
  for (const m in q.k) {
    k[m] = add(k[m] || ZERO, q.k[m]);
    if (ksign(k[m]) === 0) delete k[m];
  }
  return O(qadd(p.a, q.a), qadd(p.b, q.b), k);
}
function opow(p, r) {
  const k = {};
  for (const m in p.k) k[m] = mul(r, p.k[m]);
  return O(qmul(p.a, r), qmul(p.b, r), k);
}
const omax = (...l) => l.filter(Boolean).reduce((m, v) => (!m || ocmp(v, m) > 0 ? v : m), null);
function S(terms, err = null) {
  terms = terms.slice().sort((p, q) => ocmp(q.o, p.o));
  const out = [];
  for (const t of terms) {
    const last = out[out.length - 1];
    if (last && ocmp(last.o, t.o) === 0) last.c = expand(add(last.c, t.c));
    else out.push({ c: t.c, o: t.o });
  }
  let res = out.filter(t => ksign(t.c) !== 0 && (!err || ocmp(t.o, err) > 0));
  if (res.length > 8) { err = omax(err, res[8].o); res = res.slice(0, 8); }
  return { t: res, e: err };
}
const sconst = c => S([{ c, o: O1 }]);
const sadd = (...l) => S(l.flatMap(s => s.t), omax(...l.map(s => s.e)));
const leadO = s => (s.t.length ? s.t[0].o : s.e);
function smul(A, B) {
  if ((!A.t.length && !A.e) || (!B.t.length && !B.e)) return S([]);
  const err = omax(A.e && omul(A.e, leadO(B)), B.e && omul(B.e, leadO(A)), A.e && B.e && omul(A.e, B.e));
  const terms = [];
  for (const p of A.t) for (const q of B.t) terms.push({ c: expand(mul(p.c, q.c)), o: omul(p.o, q.o) });
  return S(terms, err);
}
const sscale = (s, c) => smul(sconst(c), s);
function taylor(w, coefs, errPower) { // Σ coefs[n] w^n ، w → 0
  let acc = S([]), p = sconst(ONE);
  for (let n = 0; n < coefs.length; n++) {
    if (coefs[n].k !== "0") acc = sadd(acc, sscale(p, coefs[n]));
    p = smul(p, w);
  }
  const l = leadO(w);
  return l ? S(acc.t, omax(acc.e, opow(l, Q(errPower || coefs.length)))) : acc;
}
const fact = n => (n < 2 ? 1 : n * fact(n - 1));
const N = 6;
const expCoefs = [...Array(N)].map((_, n) => Q(1, fact(n)));
function spow(u, r) {
  if (!u.t.length) {
    if (!u.e) { if (r.p > 0n) return S([]); throw new Undecided("قسمة على صفر"); }
    if (r.p > 0n) return S([], opow(u.e, r));
    throw new Undecided("مقلوب كمية غير معروفة");
  }
  const L = u.t[0];
  const inv = S([{ c: pow(L.c, MONE), o: opow(L.o, MONE) }]);
  const w = smul(S(u.t.slice(1), u.e), inv);
  if (w.e && ocmp(w.e, O1) >= 0) throw new Undecided("دقة غير كافية");
  if (!isInt(r) && ksign(L.c) < 0 && r.q % 2n === 0n) throw new Undecided("خارج المجال");
  const coefs = [ONE];
  for (let n = 1; n < N; n++) coefs.push(qmul(coefs[n - 1], qmul(qsub(r, Q(n - 1)), Q(1, n))));
  const lead = S([{ c: pow(L.c, r), o: opow(L.o, r) }]);
  return smul(lead, taylor(w, coefs, isInt(r) && r.p > 0n && r.p < BigInt(N) ? Number(r.p) + 1 : N));
}
function splitSeries(u) {
  if (u.e && ocmp(u.e, O1) >= 0) throw new Undecided("دقة غير كافية");
  const big = u.t.filter(t => ocmp(t.o, O1) > 0);
  const c0 = u.t.filter(t => ocmp(t.o, O1) === 0).reduce((s, t) => add(s, t.c), ZERO);
  return { big, c0, w: S(u.t.filter(t => ocmp(t.o, O1) < 0), u.e) };
}
function sexp(u) {
  const { big, c0, w } = splitSeries(u);
  const k = {};
  let a = ZERO;
  for (const t of big) {
    if (Object.keys(t.o.k).length) throw new Undecided("نمو أسي مركب");
    if (t.o.b.p === 0n) k[t.o.a.k] = add(k[t.o.a.k] || ZERO, t.c);
    else if (t.o.a.p === 0n && t.o.b.k === "1" && t.c.t === "n") a = qadd(a, t.c);
    else throw new Undecided("نمو غير مدعوم");
  }
  return smul(S([{ c: pow(E, c0), o: O(a, ZERO, k) }]), taylor(w, expCoefs));
}
function slog(u) {
  if (!u.t.length) throw new Undecided("لوغاريتم كمية غير معروفة");
  const L = u.t[0];
  if (ksign(L.c) <= 0 || L.o.b.p !== 0n) throw new Undecided("لوغاريتم غير مدعوم");
  const terms = [{ c: fn("log", L.c), o: O1 }, { c: L.o.a, o: O(ZERO, ONE) }];
  for (const m in L.o.k) {
    const [n, d = "1"] = m.split("/");
    terms.push({ c: L.o.k[m], o: O(Q(BigInt(n), BigInt(d))) });
  }
  const w = smul(S(u.t.slice(1), u.e), S([{ c: pow(L.c, MONE), o: opow(L.o, MONE) }]));
  if (w.e && ocmp(w.e, O1) >= 0) throw new Undecided("دقة غير كافية");
  const coefs = [...Array(N)].map((_, n) => (n ? Q(n % 2 ? 1 : -1, n) : ZERO));
  return sadd(S(terms), taylor(w, coefs));
}
const sinC = [...Array(N)].map((_, n) => (n % 2 ? Q(n % 4 === 1 ? 1 : -1, fact(n)) : ZERO));
const cosC = [...Array(N)].map((_, n) => (n % 2 ? ZERO : Q(n % 4 === 0 ? 1 : -1, fact(n))));
function series(e, x) {
  if (!has(e)) return sconst(e);
  if (e.t === "x") return x;
  if (e.t === "+") return sadd(...e.a.map(a => series(a, x)));
  if (e.t === "*") return e.a.map(a => series(a, x)).reduce(smul);
  if (e.t === "^") {
    if (e.b.k === "E") return sexp(series(e.e, x));
    if (!has(e.e)) {
      if (e.e.t !== "n") return sexp(smul(sconst(e.e), slog(series(e.b, x))));
      return spow(series(e.b, x), e.e);
    }
    return sexp(smul(series(e.e, x), slog(series(e.b, x))));
  }
  const u = series(e.u, x), f = e.f;
  if (f === "log") return slog(u);
  if (f === "abs") {
    if (!u.t.length) return u;
    return ksign(u.t[0].c) > 0 ? u : sscale(u, MONE);
  }
  if (f === "sinh" || f === "cosh" || f === "tanh") {
    const p = sexp(u), m = sexp(sscale(u, MONE));
    const s = sscale(sadd(p, sscale(m, MONE)), HALF), c = sscale(sadd(p, m), HALF);
    return f === "sinh" ? s : f === "cosh" ? c : smul(s, spow(c, MONE));
  }
  const diverges = u.t.length && ocmp(u.t[0].o, O1) > 0;
  if (f === "atan" && diverges) {
    const s = Q(ksign(u.t[0].c)), i = spow(u, MONE);
    const r = sadd(sconst(mul(s, HALF, PI)), sscale(i, MONE), sscale(spow(u, Q(-3)), Q(1, 3)));
    return S(r.t, omax(r.e, opow(leadO(i), Q(5))));
  }
  if ((f === "sin" || f === "cos") && diverges) return S([], O1); // متذبذبة محدودة
  const { c0, w } = splitSeries(u);
  if (diverges) throw new Undecided("وسيط غير محدود");
  if (f === "sin" || f === "cos" || f === "tan") {
    const s0 = fn("sin", c0), k0 = fn("cos", c0), sw = taylor(w, sinC), cw = taylor(w, cosC);
    const s = sadd(sscale(cw, s0), sscale(sw, k0)), c = sadd(sscale(cw, k0), sscale(sw, neg(s0)));
    return f === "sin" ? s : f === "cos" ? c : smul(s, spow(c, MONE));
  }
  const l = leadO(w);
  if (f === "atan") {
    if (c0.k === "0") return taylor(w, [ZERO, ONE, ZERO, Q(-1, 3), ZERO], 5);
    const i = pow(add(ONE, mul(c0, c0)), MONE);
    const r = sadd(sconst(fn("atan", c0)), sscale(w, i));
    return l ? S(r.t, omax(r.e, opow(l, TWO))) : r;
  }
  // asin / acos
  const inside = ksign(sub(ONE, mul(c0, c0)));
  if (inside < 0) throw new Undecided("خارج المجال");
  let r;
  if (c0.k === "0") r = taylor(w, [ZERO, ONE, ZERO, Q(1, 6), ZERO], 5);
  else if (inside > 0) {
    r = sadd(sconst(fn("asin", c0)), sscale(w, pow(sub(ONE, mul(c0, c0)), Q(-1, 2))));
    if (l) r = S(r.t, omax(r.e, opow(l, TWO)));
  } else r = l ? S(sconst(fn("asin", c0)).t, omax(opow(l, HALF))) : sconst(fn("asin", c0));
  return f === "asin" ? r : sadd(sconst(mul(HALF, PI)), sscale(r, MONE));
}
function oscillates(f) {
  if (f.t === "f") return (f.f === "sin" || f.f === "cos") && has(f.u);
  if (f.t === "*") return f.a.filter(has).length === 1 && oscillates(f.a.find(has));
  if (f.t === "+") return f.a.filter(has).length === 1 && oscillates(f.a.find(has));
  return false;
}
/* النتيجة: {inf:±1} أو {v} أو {dne:true} أو null (غير محسوم) */
function lim(f, p, side = "+") {
  try {
    let x;
    if (p === POS) x = S([{ c: ONE, o: O(ONE) }]);
    else if (p === NEG) x = S([{ c: MONE, o: O(ONE) }]);
    else {
      const terms = [{ c: side === "+" ? ONE : MONE, o: O(MONE) }];
      if (ksign(p) !== 0) terms.push({ c: p, o: O1 });
      x = S(terms);
    }
    let s;
    try { s = series(f, x); }
    catch (err) {
      if (!(err instanceof Undecided)) throw err;
      s = series(together(f).n, x);
      const d = together(f).d;
      for (const v of d.values()) s = smul(s, series(powF(v.b, qneg(v.x)), x));
    }
    if (isFin(p) === false && oscillates(f)) {
      const g = f.t === "f" ? f : f.a.find(has);
      const h = g.t === "f" ? g : g.a.find(has);
      const u = series(h.u, x);
      if (u.t.length && ocmp(u.t[0].o, O1) > 0) return { dne: true };
    }
    if (!s.t.length) return !s.e || ocmp(s.e, O1) < 0 ? { v: ZERO } : null;
    const L = s.t[0];
    const c = ocmp(L.o, O1);
    if (c > 0) return { inf: ksign(L.c) };
    if (c === 0) return s.e && ocmp(s.e, O1) >= 0 ? null : { v: L.c };
    return { v: ZERO };
  } catch (err) {
    if (err instanceof Undecided) return null;
    throw err;
  }
}

/* ===================== 10. LaTeX ===================== */
const paren = s => `\\left(${s}\\right)`;
function degree(t) {
  let d = 0;
  for (const v of factorsOf(t).m.values()) if (has(v.b)) d += qnum(v.x);
  return d;
}
function texNum(q) {
  return q.q === 1n ? `${q.p}` : `${q.p < 0n ? "-" : ""}\\frac{${babs(q.p)}}{${q.q}}`;
}
function tex(e) {
  if (e === NEG) return "-\\infty";
  if (e === POS) return "+\\infty";
  switch (e.t) {
    case "n": return texNum(e);
    case "c": return e.v === "pi" ? "\\pi" : "e";
    case "x": return "x";
    case "+": {
      const list = e.a.slice().sort((a, b) => degree(b) - degree(a) || (has(b) ? 1 : 0) - (has(a) ? 1 : 0));
      // ثابتان: ابدأ بالموجب
      if (!has(e)) list.sort((a, b) => (a.t === "n" ? -1 : b.t === "n" ? 1 : 0));
      return list.map((t, i) => { const s = tex(t); return i && s[0] !== "-" ? "+" + s : s; }).join("");
    }
    case "f": {
      if (e.f === "abs") return `\\left|${tex(e.u)}\\right|`;
      const name = { log: "\\ln", asin: "\\arcsin", acos: "\\arccos", atan: "\\arctan" }[e.f] || "\\" + e.f;
      return `${name}${paren(tex(e.u))}`;
    }
  }
  let c = ONE;
  const num = [], den = [];
  for (const f of e.t === "*" ? e.a : [e]) {
    if (f.t === "n") c = qmul(c, f);
    else if (f.t === "^" && f.e.t === "n" && f.e.p < 0n) den.push(pow(f.b, qneg(f.e)));
    else if (f.t === "^" && f.b.k === "E" && splitCoef(f.e)[0].p < 0n) den.push(pow(E, neg(f.e)));
    else num.push(f);
  }
  const factor = f => {
    if (f.t === "+") return paren(tex(f));
    if (f.t === "n") return f.p < 0n || f.q !== 1n ? paren(tex(f)) : tex(f);
    if (f.t !== "^") return tex(f);
    if (f.b.k === "E") return `e^{${tex(f.e)}}`;
    if (f.e.t === "n" && f.e.p === 1n && f.e.q > 1n)
      return f.e.q === 2n ? `\\sqrt{${tex(f.b)}}` : `\\sqrt[${f.e.q}]{${tex(f.b)}}`;
    const b = f.b.t === "x" || f.b.t === "c" || (f.b.t === "n" && f.b.q === 1n && f.b.p >= 0n)
      || (f.b.t === "f" && f.b.f === "abs") ? tex(f.b) : paren(tex(f.b));
    return `${b}^{${tex(f.e)}}`;
  };
  const rank = f => (!has(f) ? 0 : f.t === "x" || (f.t === "^" && f.b.t === "x") ? 1 : f.t === "+" ? 3 : 2);
  const join = list => list.slice().sort((a, b) => rank(a) - rank(b))
    .map((f, i) => (list.length === 1 && f.t === "+" ? tex(f) : (i && f.t === "n" ? "\\cdot " : "") + factor(f))).join(" ");
  const sgn = c.p < 0n ? "-" : "";
  const p = babs(c.p);
  if (p !== 1n || !num.length) num.unshift(Q(p));
  if (c.q !== 1n) den.unshift(Q(c.q));
  if (!den.length) {
    const s = num.length === 1 && num[0].t === "+" && sgn ? paren(tex(num[0])) : join(num);
    return sgn + s;
  }
  return `${sgn}\\frac{${join(num)}}{${join(den)}}`;
}
function texPretty(e) {
  const { g, rest, d } = pretty(e);
  const den = [...d.values()].map(v => powF(v.b, v.x));
  const wrap = f => (f.t === "+" ? paren(tex(f)) : tex(f));
  let top = g.k === "1" ? tex(rest) : `${tex(g)}${paren(tex(rest))}`;
  if (!den.length) return top;
  const bottom = den.length === 1 ? tex(den[0]) : den.map(wrap).join(" ");
  return `\\frac{${top}}{${bottom}}`;
}
function texLimit(v) {
  if (v === null) return UNKNOWN_TEX;
  if (v.dne) return "\\text{لا توجد نهاية}";
  if (v.inf) return v.inf > 0 ? "+\\infty" : "-\\infty";
  return tex(v.v);
}

/* ===================== 11. الجذور وجدول التغيرات ===================== */
/* roots(g, d): الحلول داخل المجال مرتبة، وهل القائمة مثبتة الاكتمال */
function roots(g, d) {
  const z = zeros(g);
  const list = [];
  let complete = z.complete;
  try {
    for (const r of z.roots) {
      if (!inSet(d.intervals, r)) continue;
      const bad = d.restrictions.length + d.undecided.length > 0;
      if (bad && !definedAt(g, r)) { complete = false; continue; }
      list.push(r);
    }
    list.splice(0, list.length, ...sortValues(list));
  } catch (err) {
    if (!(err instanceof Undecided)) throw err;
    complete = false;
  }
  return { list, complete, families: z.families, everywhere: !!z.everywhere };
}
function definedAt(g, r) {
  try { const [a, b] = iv(subs(g, r)); return Number.isFinite(a) && Number.isFinite(b); }
  catch (e) { return false; }
}
function texRoots(z, d) {
  if (z.everywhere) return texDomain(d);
  if (z.complete) return z.list.length ? `\\left\\{${z.list.map(tex).join(";\\ ")}\\right\\}` : "\\emptyset";
  const known = z.list.map(r => `x=${tex(r)}`).concat(z.families);
  return known.length ? `${known.join(";\\ ")}\\quad(${d.kind === "intervals" ? "\\text{قد لا تكون القائمة كاملة}" : "\\text{مع مراعاة المجال}"})` : UNKNOWN_TEX;
}
/* نقط عدم تعريف g داخل المجال (مقامات، أو نقط زاوية) */
function singularities(g) {
  const found = [];
  (function walk(e) {
    if (e.t === "^") {
      if (has(e.b) && e.b.k !== "E" && sign(e.e) !== 1) found.push(e.b);
      walk(e.b); walk(e.e);
    } else if (e.t === "f") {
      if (e.f === "abs" && has(e.u)) found.push(e.u);
      walk(e.u);
    } else if (e.a) e.a.forEach(walk);
  })(g);
  return merge(found.map(b => zeros(b)));
}
function valueAt(f, a) {
  try { const v = subs(f, a); const [lo, hi] = iv(v); return Number.isFinite(lo) && Number.isFinite(hi) ? { v } : null; }
  catch (err) { if (err instanceof Undecided) return null; throw err; }
}
function table(f, g, d, cuts) {
  const rows = [];
  for (const I of parts(d)) {
    if (I.a !== NEG && I.b !== POS && compare(I.a, I.b) === 0) continue;
    const pts = splitAt(I, cuts);
    for (let i = 0; i + 1 < pts.length; i++) {
      const a = pts[i], b = pts[i + 1];
      const s = g.k === "0" ? 0 : signOn(g, a, b);
      const end = (p, side) => (p !== NEG && p !== POS && inSet(d.intervals, p) ? valueAt(f, p) : lim(f, p, side));
      rows.push({ a, b, sign: s === null ? "?" : s > 0 ? "+" : s < 0 ? "−" : "0", fa: end(a, "+"), fb: end(b, "-") });
    }
  }
  return rows;
}
function study(f, g, d) { // أصفار g + نقط القطع
  const z = roots(g, d);
  const sing = singularities(g);
  let cuts = [], ok = z.complete && sing.complete;
  try {
    for (const c of z.list.concat(sing.roots))
      if (!cuts.some(s => compare(s, c) === 0)) cuts.push(c);
    cuts = sortValues(cuts);
  } catch (err) { if (!(err instanceof Undecided)) throw err; ok = false; }
  return { z, cuts, ok };
}
const changes = (l, r) => (l.sign === "+" && r.sign === "−") || (l.sign === "−" && r.sign === "+");
const same = (p, q) => p !== NEG && p !== POS && q !== NEG && q !== POS && compare(p, q) === 0;

function periodOf(f) {
  let num = 0n, den = 1n, piFactor = null, ok = true;
  (function walk(e) {
    if (!ok || !has(e)) return;
    if (e.t === "x") { ok = false; return; }
    if (e.t === "f" && ["sin", "cos", "tan"].includes(e.f)) {
      const a = expand(diff(e.u));
      let q = null, kind = false;
      if (a.t === "n") q = a;
      else { q = piMultiple(a); kind = true; }
      if (!has(a) && q && q.p !== 0n && (piFactor === null || piFactor === kind)) {
        piFactor = kind;
        const p = (e.f === "tan" ? 1n : 2n) * q.q, r = babs(q.p); // T = p/r
        num = num ? (num / bgcd(num, p)) * p : p;
        den = num === p && den === 1n && piFactor !== null && !walk.seen ? r : bgcd(den, r);
        walk.seen = true;
      } else walk(e.u);
      return;
    }
    if (e.t === "^") { walk(e.b); walk(e.e); } else if (e.t === "f") walk(e.u); else e.a.forEach(walk);
  })(f);
  if (!ok || !num) return null;
  return piFactor ? Q(num, den) : mul(Q(num, den), PI);
}

function parityOf(f, d) {
  const ps = parts(d);
  if (!ps) return UNKNOWN;
  const flip = v => (v === NEG ? POS : v === POS ? NEG : neg(v));
  const mirrored = ps.map(I => interval(flip(I.b), flip(I.a), I.ro, I.lo)).reverse();
  const symmetric = mirrored.length === ps.length && mirrored.every((m, i) =>
    compare(m.a, ps[i].a) === 0 && compare(m.b, ps[i].b) === 0 && m.lo === ps[i].lo && m.ro === ps[i].ro);
  if (!symmetric) return "ليست زوجية ولا فردية (المجال غير متناظر)";
  const g = subs(f, neg(X));
  const isZero = e => { try { return e.k === "0" || together(expand(e)).n.k === "0"; } catch (_) { return false; } };
  const even = isZero(sub(g, f)), odd = isZero(add(g, f));
  if (even && odd) return "زوجية وفردية (دالة معدومة)";
  if (even) return "زوجية";
  if (odd) return "فردية";
  const pts = [0.3, 0.7, 1.3, 2.9, 5.1].filter(v => ps.some(I =>
    (I.a === NEG || approx(I.a) < v) && (I.b === POS || approx(I.b) > v)));
  const differs = h => pts.some(v => { const [a, b] = iv(h, [v, v]); return a > 0 || b < 0; });
  if (differs(sub(g, f)) && differs(add(g, f))) return "ليست زوجية ولا فردية";
  return UNKNOWN;
}

/* قيم تقريبية للمعلومة فقط (ليست برهاناً ولا يُدّعى اكتمالها) */
function approximateZeros(f, d) {
  const out = [];
  const val = t => { const [a, b] = iv(f, [t, t]); return a > 0 ? 1 : b < 0 ? -1 : 0; };
  for (const I of d.intervals) {
    const lo = Math.max(I.a === NEG ? -50 : approx(I.a), -50), hi = Math.min(I.b === POS ? 50 : approx(I.b), 50);
    const n = 2000;
    let prevT = null, prevS = 0;
    for (let i = 0; i < n && out.length < 10; i++) {
      const t = lo + ((hi - lo) * (i + 0.5)) / n, s = val(t);
      if (s && prevS && s !== prevS) {
        let a = prevT, b = t;
        for (let j = 0; j < 60; j++) { const m = (a + b) / 2; val(m) === prevS ? (a = m) : (b = m); }
        out.push("≈ " + ((a + b) / 2).toPrecision(10));
      }
      if (s) { prevS = s; prevT = t; }
    }
  }
  return out;
}

/* ===================== 12. الدراسة الكاملة ===================== */
function analyzeFunction(text) {
  const { f, domain: d } = parseFunction(text);
  const out = {
    function: tex(f), domain: texDomain(d), d1: UNKNOWN_TEX, d2: UNKNOWN_TEX, limits: [], asymptotes: [],
    table: null, extrema: [], inflections: null, convexity: null, zeros: UNKNOWN_TEX, approxZeros: [],
    critical: UNKNOWN_TEX, period: null, parity: UNKNOWN, notes: []
  };
  const safe = (label, job) => {
    try { job(); }
    catch (err) {
      if (!(err instanceof Undecided) && !(err instanceof RangeError)) throw err;
      out.notes.push(`${label}: ${UNKNOWN}`);
    }
  };
  let f1 = null, f2 = null, zs = null;
  safe("المشتقة الأولى", () => { f1 = diff(f); out.d1 = texPretty(f1); });
  safe("المشتقة الثانية", () => { if (f1) { f2 = diff(f1); out.d2 = texPretty(f2); } });
  safe("الدورية", () => { const p = periodOf(f); if (p) out.period = tex(p); });
  safe("الجذور", () => { zs = roots(f, d); out.zeros = texRoots(zs, d); });
  if (out.period) out.notes.push("الدور المعطى دور للدالة وليس بالضرورة أصغر دور.");
  if (d.kind !== "intervals") {
    out.notes.push(d.kind === "periodic"
      ? "المجال دوري أو غير منتهي الأجزاء: لم تُدرس النهايات والتغيرات."
      : `تعذر تحديد مجال التعريف (${UNKNOWN}): لم تُدرس النهايات والتغيرات.`);
    return out;
  }
  if (zs && !zs.complete) safe("الجذور التقريبية", () => {
    out.approxZeros = approximateZeros(f, d);
    if (out.approxZeros.length) out.notes.push("approxZeros قيم عددية تقريبية وليست حلولاً دقيقة، وقد لا تكون كاملة.");
  });

  /* النهايات والمقاربات */
  safe("النهايات والمقاربات", () => {
    for (const I of d.intervals) {
      if (I.a !== NEG && I.b !== POS && compare(I.a, I.b) === 0) continue;
      for (const [p, side, closed] of [[I.a, "+", !I.lo], [I.b, "-", !I.ro]]) {
        const finite = p !== NEG && p !== POS;
        if (finite && closed) continue;
        const v = lim(f, p, side);
        const at = texBound(p) + (finite ? (side === "+" ? "^+" : "^-") : "");
        out.limits.push([at, texLimit(v)]);
        if (v === null) continue;
        if (finite) {
          if (v.inf) {
            const eq = "x=" + tex(p);
            if (out.asymptotes.every(k => k.tex !== eq))
              out.asymptotes.push({ kind: "عمودي", tex: eq, x: approx(p) });
          }
        } else if (v.v) {
          out.asymptotes.push({ kind: "أفقي", tex: `y=${tex(v.v)}\\ (${at})`, a: 0, b: approx(v.v) });
        } else if (v.inf) {
          const a = lim(div(f, X), p, side);
          if (a === null) { out.notes.push(`المقارب المائل عند ${at}: ${UNKNOWN}`); continue; }
          if (a.v && sign(a.v) !== 0) {
            const g = sub(f, mul(a.v, X));
            const b = lim(g, p, side);
            if (b === null) { out.notes.push(`المقارب المائل عند ${at}: ${UNKNOWN}`); continue; }
            if (b.v) {
              const line = add(mul(a.v, X), b.v);
              out.asymptotes.push({ kind: "مائل", a: approx(a.v), b: approx(b.v),
                tex: `y=${tex(line)}\\ (${at}),\\quad f(x)-y=${texPretty(sub(f, line))}` });
            }
          }
        }
      }
    }
  });

  safe("الزوجية", () => { out.parity = parityOf(f, d); });

  /* التغيرات والقيم الحدية */
  let rows = null, first = null;
  safe("جدول التغيرات", () => {
    if (!f1) return;
    first = study(f, f1, d);
    out.critical = texRoots(first.z, d);
    if (!first.ok) {
      out.notes.push("حلول f'(x)=0 غير منتهية أو غير محسومة: لا يُنشأ جدول تغيرات كامل.");
      return;
    }
    rows = table(f, f1, d, first.cuts);
    out.table = rows.map(r => ({ a: texBound(r.a), b: texBound(r.b), sign: r.sign,
                                 fa: texLimit(r.fa), fb: texLimit(r.fb) }));
    for (let i = 0; i + 1 < rows.length; i++) {
      const l = rows[i], r = rows[i + 1];
      if (same(l.b, r.a) && inSet(d.intervals, l.b) && changes(l, r)) {
        const kind = l.sign === "+" ? "قيمة حدية كبرى محلية" : "قيمة حدية صغرى محلية";
        const v = valueAt(f, l.b);
        out.extrema.push([kind, tex(l.b), v ? tex(v.v) : UNKNOWN_TEX]);
      }
    }
  });

  /* التحقق من الجذور بمبرهنة القيم المتوسطة */
  safe("التحقق من الجذور", () => {
    if (!zs) return;
    let expected = null;
    const sg = v => (v === null || v.dne ? null : v.inf ? v.inf : sign(v.v));
    if (rows && rows.every(r => r.sign !== "?" && sg(r.fa) !== null && sg(r.fb) !== null)) {
      const at = first.cuts.filter(c => inSet(d.intervals, c));
      const ends = d.intervals.flatMap(I => [!I.lo && I.a !== NEG ? I.a : null, !I.ro && I.b !== POS ? I.b : null])
        .filter(Boolean);
      const pts = [];
      for (const p of at.concat(ends)) if (!pts.some(q => compare(p, q) === 0)) pts.push(p);
      expected = rows.filter(r => r.sign !== "0" && sg(r.fa) * sg(r.fb) < 0).length
        + pts.filter(p => { const v = valueAt(f, p); return v && sign(v.v) === 0; }).length;
    }
    out.notes.push(zs.complete && expected === zs.list.length
      ? "عدد الجذور يوافق جدول التغيرات (مبرهنة القيم المتوسطة)."
      : "تنبيه: لم يثبت من جدول التغيرات أن قائمة الجذور كاملة.");
  });

  /* التقعر والتحدب ونقاط الانعطاف */
  safe("التقعر", () => {
    if (!f2) return;
    const second = study(f, f2, d);
    if (!second.ok) { out.notes.push(`التقعر ونقاط الانعطاف: ${UNKNOWN}`); return; }
    const r2 = table(f, f2, d, second.cuts);
    out.convexity = r2.map(r => [texBound(r.a), texBound(r.b),
      r.sign === "+" ? "محدب" : r.sign === "−" ? "مقعر" : r.sign === "0" ? "خطية (f''=0)" : UNKNOWN]);
    const found = [];
    let unsure = r2.some(r => r.sign === "?");
    for (let i = 0; i + 1 < r2.length; i++) {
      const l = r2[i], r = r2[i + 1];
      if (same(l.b, r.a) && second.z.list.some(z => compare(z, l.b) === 0) && changes(l, r)) {
        const v = valueAt(f, l.b);
        found.push([tex(l.b), v ? tex(v.v) : UNKNOWN_TEX]);
      }
    }
    out.inflections = unsure ? null : found;
  });
  return out;
}

const MathEngine = {
  analyzeFunction, parseRaw, parseFunction, domainOf, parts, roots, table, diff, tex, UNKNOWN,
  lim: (f, p, side) => lim(f, p, side),
  limitTex: texLimit
};
if (typeof module !== "undefined" && module.exports) module.exports = MathEngine;
else root.MathEngine = MathEngine;
})(typeof self !== "undefined" ? self : this);
