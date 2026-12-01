// Exact rationals on BigInt.
function gcd(a: bigint, b: bigint): bigint {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
}

export class Q {
  readonly n: bigint;
  readonly d: bigint;
  constructor(n: bigint | number, d: bigint | number = 1n) {
    let a = BigInt(n), b = BigInt(d);
    if (b === 0n) throw new Error("division by zero");
    if (b < 0n) { a = -a; b = -b; }
    const g = gcd(a, b) || 1n;
    this.n = a / g;
    this.d = b / g;
  }
  static zero = new Q(0);
  static one = new Q(1);
  static parse(s: string): Q {
    const neg = s.startsWith("-");
    const t = neg ? s.slice(1) : s;
    const [a, b] = t.split("/");
    let r: Q;
    if (a!.includes(".")) {
      const [i, f] = a!.split(".");
      r = new Q(BigInt(i! + f!), 10n ** BigInt(f!.length));
    } else r = new Q(BigInt(a!));
    if (b !== undefined) r = r.div(new Q(BigInt(b)));
    return neg ? r.neg() : r;
  }
  add(o: Q): Q { return new Q(this.n * o.d + o.n * this.d, this.d * o.d); }
  sub(o: Q): Q { return new Q(this.n * o.d - o.n * this.d, this.d * o.d); }
  mul(o: Q): Q { return new Q(this.n * o.n, this.d * o.d); }
  div(o: Q): Q { return new Q(this.n * o.d, this.d * o.n); }
  neg(): Q { return new Q(-this.n, this.d); }
  abs(): Q { return this.n < 0n ? this.neg() : this; }
  sgn(): number { return this.n < 0n ? -1 : this.n > 0n ? 1 : 0; }
  cmp(o: Q): number { return this.sub(o).sgn(); }
  eq(o: Q): boolean { return this.n === o.n && this.d === o.d; }
  isInt(): boolean { return this.d === 1n; }
  floor(): Q {
    let q = this.n / this.d;
    if (this.n < 0n && this.n % this.d !== 0n) q -= 1n;
    return new Q(q);
  }
  ceil(): Q { return this.neg().floor().neg(); }
  toString(): string { return this.d === 1n ? `${this.n}` : `${this.n}/${this.d}`; }
}

/** A rational plus an infinitesimal multiple, for strict bounds. */
export class Delta {
  constructor(readonly r: Q, readonly k: Q = Q.zero) {}
  add(o: Delta): Delta { return new Delta(this.r.add(o.r), this.k.add(o.k)); }
  sub(o: Delta): Delta { return new Delta(this.r.sub(o.r), this.k.sub(o.k)); }
  scale(q: Q): Delta { return new Delta(this.r.mul(q), this.k.mul(q)); }
  cmp(o: Delta): number { return this.r.cmp(o.r) || this.k.cmp(o.k); }
  toString(): string {
    if (this.k.sgn() === 0) return this.r.toString();
    return `${this.r}${this.k.sgn() > 0 ? "+" : "−"}${this.k.abs().eq(Q.one) ? "" : this.k.abs()}δ`;
  }
}
