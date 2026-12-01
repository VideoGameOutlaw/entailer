// Exact integers and rationals. Values that fit in 63 bits stay inline; larger
// ones use a sign plus a little-endian base-2^32 magnitude.
#pragma once
#include <algorithm>
#include <cstdint>
#include <functional>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace entailer {

class BigInt {
  using Mag = std::vector<uint32_t>;
  int64_t s_ = 0;  // the value when m_ is empty, otherwise the sign (+1/-1)
  Mag m_;

  static Mag magOf(const BigInt& a) {
    if (!a.m_.empty()) return a.m_;
    uint64_t u = a.s_ < 0 ? uint64_t(0) - uint64_t(a.s_) : uint64_t(a.s_);
    Mag r;
    while (u) { r.push_back(uint32_t(u)); u >>= 32; }
    return r;
  }
  static BigInt make(bool neg, Mag m) {
    while (!m.empty() && m.back() == 0) m.pop_back();
    BigInt r;
    if (m.size() <= 1 || (m.size() == 2 && m[1] < 0x40000000u)) {
      uint64_t u = 0;
      for (size_t i = m.size(); i--;) u = (u << 32) | m[i];
      r.s_ = neg ? -int64_t(u) : int64_t(u);
    } else {
      r.s_ = neg ? -1 : 1;
      r.m_ = std::move(m);
    }
    return r;
  }
  static int cmpMag(const Mag& a, const Mag& b) {
    if (a.size() != b.size()) return a.size() < b.size() ? -1 : 1;
    for (size_t i = a.size(); i--;)
      if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    return 0;
  }
  static Mag addMag(const Mag& a, const Mag& b) {
    Mag r(std::max(a.size(), b.size()) + 1);
    uint64_t c = 0;
    for (size_t i = 0; i < r.size(); i++) {
      c += (i < a.size() ? a[i] : 0u);
      c += (i < b.size() ? b[i] : 0u);
      r[i] = uint32_t(c);
      c >>= 32;
    }
    return r;
  }
  static Mag subMag(const Mag& a, const Mag& b) {  // a >= b
    Mag r(a.size());
    int64_t c = 0;
    for (size_t i = 0; i < a.size(); i++) {
      c += int64_t(a[i]) - (i < b.size() ? int64_t(b[i]) : 0);
      r[i] = uint32_t(c);
      c = c < 0 ? -1 : 0;
    }
    return r;
  }
  static Mag mulMag(const Mag& a, const Mag& b) {
    Mag r(a.size() + b.size());
    for (size_t i = 0; i < a.size(); i++) {
      uint64_t c = 0;
      for (size_t j = 0; j < b.size(); j++) {
        c += uint64_t(a[i]) * b[j] + r[i + j];
        r[i + j] = uint32_t(c);
        c >>= 32;
      }
      r[i + b.size()] = uint32_t(c);
    }
    return r;
  }
  // Knuth algorithm D on normalised magnitudes.
  static void divMag(const Mag& a, const Mag& b, Mag& q, Mag& r) {
    if (cmpMag(a, b) < 0) { q.clear(); r = a; return; }
    if (b.size() == 1) {
      q.assign(a.size(), 0);
      uint64_t c = 0;
      for (size_t i = a.size(); i--;) {
        c = (c << 32) | a[i];
        q[i] = uint32_t(c / b[0]);
        c %= b[0];
      }
      r.assign(1, uint32_t(c));
      return;
    }
    int sh = __builtin_clz(b.back());
    Mag u(a.size() + 1), v(b.size());
    for (size_t i = b.size(); i--;)
      v[i] = (b[i] << sh) | (sh && i ? uint32_t(uint64_t(b[i - 1]) >> (32 - sh)) : 0u);
    u[a.size()] = sh ? a.back() >> (32 - sh) : 0u;
    for (size_t i = a.size(); i--;)
      u[i] = (a[i] << sh) | (sh && i ? uint32_t(uint64_t(a[i - 1]) >> (32 - sh)) : 0u);
    size_t n = v.size(), m = a.size() - n;
    q.assign(m + 1, 0);
    for (size_t j = m + 1; j--;) {
      uint64_t num = (uint64_t(u[j + n]) << 32) | u[j + n - 1];
      uint64_t qh = num / v[n - 1], rh = num % v[n - 1];
      while (qh >> 32 || qh * v[n - 2] > ((rh << 32) | u[j + n - 2])) {
        qh--;
        rh += v[n - 1];
        if (rh >> 32) break;
      }
      int64_t borrow = 0;
      uint64_t carry = 0;
      for (size_t i = 0; i < n; i++) {
        carry += qh * v[i];
        int64_t t = int64_t(u[i + j]) - int64_t(uint32_t(carry)) + borrow;
        u[i + j] = uint32_t(t);
        borrow = t < 0 ? -1 : 0;
        carry >>= 32;
      }
      int64_t t = int64_t(u[j + n]) - int64_t(carry) + borrow;
      u[j + n] = uint32_t(t);
      if (t < 0) {
        qh--;
        uint64_t c = 0;
        for (size_t i = 0; i < n; i++) {
          c += uint64_t(u[i + j]) + v[i];
          u[i + j] = uint32_t(c);
          c >>= 32;
        }
        u[j + n] += uint32_t(c);
      }
      q[j] = uint32_t(qh);
    }
    r.assign(n, 0);
    for (size_t i = 0; i < n; i++)
      r[i] = (u[i] >> sh) | (sh ? uint32_t(uint64_t(u[i + 1]) << (32 - sh)) : 0u);
  }

 public:
  BigInt() = default;
  BigInt(int64_t v) {
    if (v > int64_t(0x3fffffffffffffff) || v < -int64_t(0x3fffffffffffffff)) {
      uint64_t u = v < 0 ? uint64_t(0) - uint64_t(v) : uint64_t(v);
      *this = make(v < 0, Mag{uint32_t(u), uint32_t(u >> 32)});
    } else s_ = v;
  }
  BigInt(int v) : s_(v) {}
  static BigInt parse(const std::string& t) {
    BigInt r;
    size_t i = t.size() && t[0] == '-' ? 1 : 0;
    for (; i < t.size(); i++) r = r * BigInt(10) + BigInt(t[i] - '0');
    return t.size() && t[0] == '-' ? -r : r;
  }
  static BigInt pow2(unsigned k) {
    Mag m(k / 32 + 1);
    m[k / 32] = 1u << (k % 32);
    return make(false, std::move(m));
  }
  bool small() const { return m_.empty(); }
  int64_t i64() const { return s_; }  // valid only when small()
  int sgn() const { return s_ < 0 ? -1 : s_ > 0; }
  bool isZero() const { return s_ == 0; }
  bool isOne() const { return m_.empty() && s_ == 1; }
  bool odd() const { return m_.empty() ? (s_ & 1) : (m_[0] & 1); }
  unsigned bits() const {
    Mag m = magOf(*this);
    return m.empty() ? 0 : unsigned(m.size() * 32 - size_t(__builtin_clz(m.back())));
  }
  // Bit k of a nonnegative value.
  bool bit(unsigned k) const {
    if (m_.empty()) return k < 63 && ((s_ >> k) & 1);
    return k / 32 < m_.size() && ((m_[k / 32] >> (k % 32)) & 1);
  }
  BigInt operator-() const {
    BigInt r = *this;
    r.s_ = -r.s_;
    return r;
  }
  friend BigInt operator+(const BigInt& a, const BigInt& b) {
    if (a.m_.empty() && b.m_.empty()) return BigInt(a.s_ + b.s_);
    return addSigned(a, b, b.s_ < 0);
  }
  friend BigInt operator-(const BigInt& a, const BigInt& b) {
    if (a.m_.empty() && b.m_.empty()) return BigInt(a.s_ - b.s_);
    return addSigned(a, b, !(b.s_ < 0));
  }
  static BigInt addSigned(const BigInt& a, const BigInt& b, bool bneg) {
    Mag x = magOf(a), y = magOf(b);
    bool an = a.s_ < 0;
    if (an == bneg) return make(an, addMag(x, y));
    int c = cmpMag(x, y);
    if (c == 0) return BigInt();
    return c > 0 ? make(an, subMag(x, y)) : make(bneg, subMag(y, x));
  }
  friend BigInt operator*(const BigInt& a, const BigInt& b) {
    if (a.m_.empty() && b.m_.empty()) {
      int64_t r;
      if (!__builtin_mul_overflow(a.s_, b.s_, &r)) return BigInt(r);
    }
    if (a.isZero() || b.isZero()) return BigInt();
    return make((a.s_ < 0) != (b.s_ < 0), mulMag(magOf(a), magOf(b)));
  }
  // Truncated division.
  static void divmod(const BigInt& a, const BigInt& b, BigInt& q, BigInt& r) {
    if (b.isZero()) throw std::runtime_error("division by zero");
    if (a.m_.empty() && b.m_.empty()) {
      int64_t qq = a.s_ / b.s_, rr = a.s_ % b.s_;
      q = BigInt(qq);
      r = BigInt(rr);
      return;
    }
    Mag x = magOf(a), y = magOf(b), mq, mr;
    bool qn = (a.s_ < 0) != (b.s_ < 0), rn = a.s_ < 0;
    divMag(x, y, mq, mr);
    q = make(qn, std::move(mq));
    r = make(rn, std::move(mr));
  }
  static BigInt floorDiv(const BigInt& a, const BigInt& b) {
    BigInt q, r;
    divmod(a, b, q, r);
    if (!r.isZero() && (r.sgn() < 0) != (b.sgn() < 0)) q = q - BigInt(1);
    return q;
  }
  static BigInt floorMod(const BigInt& a, const BigInt& b) { return a - floorDiv(a, b) * b; }
  friend BigInt operator/(const BigInt& a, const BigInt& b) { BigInt q, r; divmod(a, b, q, r); return q; }
  friend BigInt operator%(const BigInt& a, const BigInt& b) { BigInt q, r; divmod(a, b, q, r); return r; }
  static int cmp(const BigInt& a, const BigInt& b) {
    if (a.m_.empty() && b.m_.empty()) return a.s_ < b.s_ ? -1 : a.s_ > b.s_;
    int sa = a.sgn(), sb = b.sgn();
    if (sa != sb) return sa < sb ? -1 : 1;
    int c = cmpMag(magOf(a), magOf(b));
    return sa < 0 ? -c : c;
  }
  friend bool operator==(const BigInt& a, const BigInt& b) { return a.s_ == b.s_ && a.m_ == b.m_; }
  friend bool operator!=(const BigInt& a, const BigInt& b) { return !(a == b); }
  friend bool operator<(const BigInt& a, const BigInt& b) { return cmp(a, b) < 0; }
  friend bool operator<=(const BigInt& a, const BigInt& b) { return cmp(a, b) <= 0; }
  friend bool operator>(const BigInt& a, const BigInt& b) { return cmp(a, b) > 0; }
  friend bool operator>=(const BigInt& a, const BigInt& b) { return cmp(a, b) >= 0; }
  BigInt abs() const { return s_ < 0 ? -*this : *this; }
  static BigInt gcd(BigInt a, BigInt b) {
    a = a.abs();
    b = b.abs();
    if (a.m_.empty() && b.m_.empty()) {
      uint64_t x = uint64_t(a.s_), y = uint64_t(b.s_);
      while (y) { uint64_t t = x % y; x = y; y = t; }
      return BigInt(int64_t(x));
    }
    while (!b.isZero()) { BigInt t = a % b; a = b; b = t; }
    return a;
  }
  std::string str() const {
    if (m_.empty()) return std::to_string(s_);
    Mag m = m_;
    std::string r;
    while (!m.empty()) {
      uint64_t c = 0;
      for (size_t i = m.size(); i--;) {
        c = (c << 32) | m[i];
        m[i] = uint32_t(c / 1000000000u);
        c %= 1000000000u;
      }
      while (!m.empty() && m.back() == 0) m.pop_back();
      for (int k = 0; k < 9; k++) { r.push_back(char('0' + c % 10)); c /= 10; }
    }
    while (r.size() > 1 && r.back() == '0') r.pop_back();
    if (s_ < 0) r.push_back('-');
    std::reverse(r.begin(), r.end());
    return r;
  }
  size_t hash() const {
    size_t h = std::hash<int64_t>()(s_);
    for (uint32_t x : m_) h = h * 1000003u + x;
    return h;
  }
};

class Rat {
  BigInt n_, d_ = 1;
  void norm() {
    if (d_.isOne()) return;
    if (d_.sgn() < 0) { n_ = -n_; d_ = -d_; }
    BigInt g = BigInt::gcd(n_, d_);
    if (!g.isOne()) { n_ = n_ / g; d_ = d_ / g; }
  }

 public:
  Rat() = default;
  Rat(int v) : n_(v) {}
  Rat(int64_t v) : n_(v) {}
  Rat(BigInt n) : n_(std::move(n)) {}
  Rat(BigInt n, BigInt d) : n_(std::move(n)), d_(std::move(d)) {
    if (d_.isZero()) throw std::runtime_error("zero denominator");
    norm();
  }
  const BigInt& num() const { return n_; }
  const BigInt& den() const { return d_; }
  bool isInt() const { return d_.isOne(); }
  bool isZero() const { return n_.isZero(); }
  int sgn() const { return n_.sgn(); }
  Rat operator-() const { Rat r = *this; r.n_ = -r.n_; return r; }
  friend Rat operator+(const Rat& a, const Rat& b) {
    if (a.d_.isOne() && b.d_.isOne()) return Rat(a.n_ + b.n_);
    return Rat(a.n_ * b.d_ + b.n_ * a.d_, a.d_ * b.d_);
  }
  friend Rat operator-(const Rat& a, const Rat& b) {
    if (a.d_.isOne() && b.d_.isOne()) return Rat(a.n_ - b.n_);
    return Rat(a.n_ * b.d_ - b.n_ * a.d_, a.d_ * b.d_);
  }
  friend Rat operator*(const Rat& a, const Rat& b) {
    if (a.d_.isOne() && b.d_.isOne()) return Rat(a.n_ * b.n_);
    return Rat(a.n_ * b.n_, a.d_ * b.d_);
  }
  friend Rat operator/(const Rat& a, const Rat& b) { return Rat(a.n_ * b.d_, a.d_ * b.n_); }
  Rat& operator+=(const Rat& b) { return *this = *this + b; }
  Rat& operator-=(const Rat& b) { return *this = *this - b; }
  static int cmp(const Rat& a, const Rat& b) {
    if (a.d_ == b.d_) return BigInt::cmp(a.n_, b.n_);
    return BigInt::cmp(a.n_ * b.d_, b.n_ * a.d_);
  }
  friend bool operator==(const Rat& a, const Rat& b) { return a.n_ == b.n_ && a.d_ == b.d_; }
  friend bool operator!=(const Rat& a, const Rat& b) { return !(a == b); }
  friend bool operator<(const Rat& a, const Rat& b) { return cmp(a, b) < 0; }
  friend bool operator<=(const Rat& a, const Rat& b) { return cmp(a, b) <= 0; }
  friend bool operator>(const Rat& a, const Rat& b) { return cmp(a, b) > 0; }
  friend bool operator>=(const Rat& a, const Rat& b) { return cmp(a, b) >= 0; }
  BigInt floor() const { return BigInt::floorDiv(n_, d_); }
  BigInt ceil() const { return -BigInt::floorDiv(-n_, d_); }
  Rat frac() const { return *this - Rat(floor()); }
  Rat abs() const { return sgn() < 0 ? -*this : *this; }
  std::string str() const { return isInt() ? n_.str() : n_.str() + "/" + d_.str(); }
  size_t hash() const { return n_.hash() * 31 + d_.hash(); }
};

}  // namespace entailer
