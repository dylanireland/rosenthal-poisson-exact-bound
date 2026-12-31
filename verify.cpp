// verify.cpp, a part of the proof in "The exact Rosenthal-type bound for mean-zero random variables and p > 4", Section 6, Step 4.
//
// It proves the inequalities of the proposition on two integrals,
//     (P)  int_0^tau l_t(x) t^-5 dt >= 0,        (N)  int_0^tau (l_t(x) + n_t(x)) t^-5 dt >= 0        for all tau > 0,
// for the parameters that the paper leaves to the computer:
//     (P) for all lam > 0 and x > 0,   (N) for 0.02 <= lam <= 5 and x > 0, and for 0 < lam <= 0.02 and 0 < x <= 0.05.
//
// Compile:  c++ -O2 -std=c++17 -o verify verify.cpp        Run:  ./verify        (about 5 minutes, 500 MB)
// The last line is CONFIRMED if all lower bounds are positive.
//
// Method. The t-axis from 0.3 to 3000 is cut into cells, and the parameters (lam, x) are cut into boxes. For every cell and every box the
// program computes a lower bound of the integrand that holds for all t in the cell and all (lam, x) in the box: the value at the center
// minus explicit bounds of the variation (Taylor's formula of order two). It multiplies the bound by the integral of t^-5 over the cell and
// adds up. All partial sums have to be positive (they are >= 0 as long as all terms are >= 0). For the table at the end the smallest partial
// sum from t = pi on is divided by the sum of all positive terms.
//
// Notation as in the paper:  z = 1 - cos t,  w = t - sin t,  z1 = z' = t sin t - 2z,  w1 = w' = t z - 2w,  eta(x) = (x^2 - 1)/2,
//   U = U_t(x) = (1 - cos tx)/x^2 = t^2 a(tx),   W = W_t(x) = (tx - sin tx)/x^2 = t^2 b(tx),   a(y) = (1 - cos y)/y^2, b(y) = (y - sin y)/y^2,
//   Uh = U - z - z1 eta,   Wh = W - w - w1 eta,   Qh = W^2 - w^2 - 2 w w1 eta   (all three have a double zero at x = 1),
//   u0 = lam z,  V0 = lam w,  T: lam (T - sin T) = pi,  sigma(v) = min((1 - cos v)/v, sin v),  k = lam sin(V0)/(2 V0).
//   t <= min(T,pi):  l = (1-e^-u0) Uh - e^-u0 sigma(V0) Wh,                                                    n = 2 e^-u0 sigma(V0) (t/T)^3 W_T(x)
//   pi < t <= T:     l = (1-e^-u0) Uh - e^-u0 k Qh  - [t > 2 pi] ((1 - cos V0) Uh^- + u0 k Qh^+),              n = 0
//   t > T:           l = (1-e^-u0) Uh - e^-u0 |Wh|  - [t > 2 pi] 2 Uh^-,                                       n = -2 e^-u0 W
// For lam <= 1 (and always in (N)) everything is divided by lam. The one box lam >= 1 of (P) is treated without this division.
//
// Rounding: double precision without directed rounding. Every bound below contains an allowance (1e-13 to 1e-10 times the size of the terms) that is
// more than a hundred times larger than the rounding errors of its few operations, and a sum counts as positive only if it is larger than 1e-6 times
// the sum of its positive terms; the rounding errors of adding 84701 numbers are below 1e-10 of that.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <vector>
using namespace std;
typedef double D;
const D PI = 3.14159265358979323846;
const D END = 3000;                 // end of the t-axis, the rest is bounded by hand (functions tail_*)
const D DEL = 0.002;                // half width of the box around x = 1
const D BIG = 1e300;                // stands for lam = infinity

// ---------- the functions a, b and their derivatives ----------
D a0(D y) { if (y < 0.3) { D s = y*y; return 0.5 - s/24*(1 - s/30*(1 - s/56*(1 - s/90))); } return (1 - cos(y))/(y*y); }
D b0(D y) { if (y < 0.3) { D s = y*y; return y/6*(1 - s/20*(1 - s/42*(1 - s/72*(1 - s/110)))); } return (y - sin(y))/(y*y); }
D a1(D y) { if (y < 0.3) { D s = y*y; return -y/12*(1 - s/15*(1 - s*3/112*(1 - s*4/270))); } return sin(y)/(y*y) - 2*(1 - cos(y))/(y*y*y); }
D b1(D y) { if (y < 0.3) { D s = y*y; return 1.0/6*(1 - 3*s/20*(1 - 5*s/126*(1 - 7*s/360))); } return (-1 - cos(y))/(y*y) + 2*sin(y)/(y*y*y); }
// Bounds of |a'|, |b'|, |a''|, |b''|, |a'''|, |b'''| on [y, infinity). The constants 1/((j+1)(j+2)) come from
// a(y) = int_0^1 (1-s) cos(sy) ds and b(y) = int_0^1 (1-s) sin(sy) ds, the rest from the formulas for the derivatives.
D A1(D y) { D i = 1/y; return min(1.0/6, i*i*(1 + 4*i)); }
D B1(D y) { D i = 1/y; return min(1.0/6, i*i*(2 + 2*i)); }
D A2(D y) { D i = 1/y; return min(1.0/12, i*i*(1 + i*(4 + 12*i))); }
D B2(D y) { D i = 1/y; return min(1.0/12, i*i*(1 + i*(6 + 6*i))); }
D A3(D y) { D i = 1/y; return min(1.0/20, i*i*(1 + i*(6 + i*(18 + 48*i)))); }
D B3(D y) { D i = 1/y; return min(1.0/20, i*i*(1 + i*(6 + i*(24 + 24*i)))); }
D B0(D lo, D hi) { D m = min(hi/6, 1/PI); return lo > 0 ? min(m, (1 + 1/lo)/lo) : m; }        // bound of b on [lo, hi]
D sigma(D v) { return v <= 0 ? 0 : min((1 - cos(v))/v, sin(v)); }
D sinc(D v) { return v < 1e-4 ? 1 - v*v/6 : sin(v)/v; }
D eta(D x) { return (x*x - 1)/2; }
D T_of(D lam) { D lo = 0, hi = PI/lam + 2; for (int i = 0; i < 200; i++) { D m = (lo + hi)/2; if (lam*(m - sin(m)) >= PI) hi = m; else lo = m; } return hi*(1 + 1e-12); }

// ---------- cells of the t-axis ----------
struct Cell { D t, H, tp, mass, s, c, z, w, z1, w1, zlo, zhi, wlo, whi; int range; };         // t center, H half width, tp = t + H, mass = int t^-5; range 0: t < pi, 1: pi < t < 2 pi, 2: t > 2 pi
vector<Cell> cells;
void add_cells(D from, D to, D step, int range) {
  int n = (int)ceil((to - from)/step);
  for (int i = 0; i < n; i++) {
    D l = from + (to - from)*i/n, r = from + (to - from)*(i + 1)/n;
    Cell c;
    c.t = (l + r)/2; c.H = (r - l)/2*(1 + 1e-12) + 1e-15*r; c.tp = c.t + c.H; c.range = range;
    c.mass = (1/(l*l*l*l) - 1/(r*r*r*r))/4;
    c.s = sin(c.t); c.c = cos(c.t); c.z = 1 - c.c; c.w = c.t - c.s;
    c.z1 = c.t*c.s - 2*c.z; c.w1 = c.t*c.z - 2*c.w;
    D dz = c.H*fabs(c.s) + c.H*c.H/2 + 1e-14, dw = c.H*c.z + c.H*c.H/2 + 1e-14*c.t;           // dz/dt = sin t, dw/dt = z
    c.zlo = max(0.0, c.z - dz); c.zhi = min(2.0, c.z + dz); c.wlo = c.w - dw; c.whi = c.w + dw;
    cells.push_back(c);
  }
}

// ---------- bounds of the coefficients for lam in [la, lb] ----------
// where: 0 if t <= T for all t in the cell and all lam in the box, 1 if t >= T for all of them, 2 otherwise.
struct Coef { D c1lo, c1hi, c2lo, c3lo, c3hi, c4, c5, c6, c7; int where; };
// c1 = (1-e^-u0)/lam, c2 = e^-u0 sigma(V0)/lam, c3 = e^-u0 k/lam, c4 = (1-cos V0)/lam, c5 = u0 k/lam, c6 = e^-u0/lam, c7 = 2/lam (c6 and c7 are used for t > T only).
// c1, c2, c3, c6 are nonincreasing functions of lam. If t > T, then lam > pi/w.
void coefficients(D la, D lb, vector<Coef>& K) {
  bool one = lb >= BIG;                                                                       // the box lam >= la = 1, not divided by lam; here T <= pi, so c3, c4, c5 do not matter
  K.resize(cells.size());
  for (size_t i = 0; i < cells.size(); i++) {
    const Cell& c = cells[i]; Coef& k = K[i];
    k.where = lb*c.whi <= PI*(1 - 1e-12) ? 0 : (la*c.wlo >= PI*(1 + 1e-12) ? 1 : 2);
    k.c1lo = one ? -expm1(-la*c.zlo) : -expm1(-lb*c.zlo)/lb;
    k.c1hi = one ? 1 : (la > 0 ? -expm1(-la*c.zhi)/la : c.zhi);
    k.c2lo = k.where == 0 ? exp(-lb*c.zhi)*min(sigma(lb*c.wlo), sigma(lb*c.whi))/lb : 0;      // sigma first increases and then decreases, so its minimum is at an end point
    k.c3lo = k.where == 0 ? max(0.0, exp(-lb*c.zhi)*sinc(lb*c.whi)/2) : 0;
    k.c3hi = la*c.wlo < PI ? exp(-la*c.zlo)*sinc(la*c.wlo)/2 : 0;
    k.c4 = min(lb*c.whi*c.whi/2, 0.72462*c.whi); if (la > 0) k.c4 = min(k.c4, 2/la);          // 1 - cos v <= v^2/2, <= 0.72462 v, <= 2
    k.c5 = min(lb*c.zhi/2, c.zhi/(2*c.wlo));
    D l = max(la, PI/c.whi*(1 - 1e-12));
    k.c6 = one ? exp(-l*c.zlo) : exp(-l*c.zlo)/l;
    k.c7 = one ? 2 : 2/l;
    k.c1lo *= 1 - 1e-12; k.c2lo *= 1 - 1e-12; k.c3lo *= 1 - 1e-12;
    k.c1hi *= 1 + 1e-12; k.c3hi *= 1 + 1e-12; k.c4 *= 1 + 1e-12; k.c5 *= 1 + 1e-12; k.c6 *= 1 + 1e-12; k.c7 *= 1 + 1e-12;
  }
}

// ---------- bounds for x in a box ----------
// Ulo <= Uh,  mWlo <= -Wh,  |Wh| <= Wabs,  Qh <= Qhi,  W <= Whi, everywhere divided by a factor f(x) > 0 that depends on the kind of the box.
struct Geo { D Ulo, mWlo, Wabs, Qhi, Whi; };

// Kind 1: xa <= x <= xb, not containing 1, f = 1.
void box_general(D xa, D xb, vector<Geo>& G) {
  D x = (xa + xb)/2, h = (xb - xa)/2*(1 + 1e-12) + 1e-15, e = eta(x), em = max(fabs(eta(xa)), fabs(eta(xb))), d = max(fabs(xa - 1), fabs(xb - 1));
  D r = 1/min(1.0, xa), r3 = r*r*r, r4 = r3*r, r5 = r4*r;                                    // 1/xi <= r for all xi between 1 and x
  bool near = d < 0.15;
  G.resize(cells.size());
  for (size_t i = 0; i < cells.size(); i++) {
    const Cell& c = cells[i]; Geo& g = G[i];
    D t = c.t, H = c.H, p = c.tp, y = t*x, sy = sin(y), cy = cos(y), y0 = t*xa, t2 = t*t, t3 = t2*t, t4 = t2*t2;
    D z1t = t*c.c - c.s, w1t = t*c.s - c.z;                                                   // derivatives of z1 and w1 with respect to t
    D U = t2*a0(y), W = t2*b0(y);
    D Uh = U - c.z - c.z1*e, Wh = W - c.w - c.w1*e;
    // f(t',x') = f(t,x) + (t'-t) f_t(t,x) + (t'-t)(x'-x) f_tx(t,.) + (t'-t)^2/2 f_tt(.,x') + (x'-x) f_x(t,x) + (x'-x)^2/2 f_xx(t,.)
    D Ut = sy/x - c.s - z1t*e, Wt = (1 - cy)/x - c.z - w1t*e;
    D Ux = t3*a1(y) - c.z1*x, Wx = t3*b1(y) - c.w1*x;
    D Uxx = t4*A2(y0) + fabs(c.z1), Wxx = t4*B2(y0) + fabs(c.w1);
    D tt = min(2 + p*em, d*d/2*(p*p + p));                                                    // f_tt = cos tx - cos t + eta t sin t, and sin tx - sin t - eta t cos t. The second bound uses the double zero at x = 1.
    D Utx = t2/2 + (t + 1)*xb, Wtx = t2/2 + (t + 2)*xb;                                       // d/dx (sin(tx)/x) and d/dx ((1-cos tx)/x) are at most t^2/2
    if (near) { Utx = min(Utx, d*((t2 + 2*t + 2)*r3 + t + 1)); Wtx = min(Wtx, d*((t2 + 2*t + 4)*r3 + t + 2)); }          // f_tx = 0 at x = 1, times a bound of f_txx
    D round = 1e-13*(1 + t2 + p*em);
    D eU = H*fabs(Ut) + H*H/2*tt + H*h*Utx + h*fabs(Ux) + h*h/2*Uxx + round;
    D eW = H*fabs(Wt) + H*H/2*tt + H*h*Wtx + h*fabs(Wx) + h*h/2*Wxx + round;
    g.Ulo = Uh - eU; g.mWlo = -Wh - eW; g.Wabs = fabs(Wh) + eW;
    D Wsup = p*p*B0((t - H)*xa, p*xb)*(1 + 1e-12), Wxs = t3*B1(y0), Wxxs = t4*B2(y0);         // bounds of W, W_x, W_xx
    g.Whi = min(Wsup, W + H*(1 - cy)/x + H*H/2 + h*Wxs + H*h*t2/2 + round);
    if (c.range == 0) { g.Qhi = 0; continue; }                                                // Qh is not used for t < pi
    D w = c.w, w1 = c.w1, z = c.z, Wt0 = (1 - cy)/x;
    D Q = W*W - w*w - 2*w*w1*e, Qt = 2*W*Wt0 - 2*w*z - 2*(z*w1 + w*w1t)*e, Qx = 2*W*t3*b1(y) - 2*w*w1*x;
    D Qxx = 2*(Wxs*Wxs + Wsup*Wxxs) + 2*fabs(w*w1);
    D Qtt = 2*(4/(xa*xa) + Wsup) + 2*(4 + p + 1) + 2*em*((2*p + 2) + 4*(p + 2) + (p + 1)*p);  // |W_t| <= 2/x, |W_tt| <= 1, w <= t+1, z <= 2, |w1| <= 2t+2, |w1_t| <= t+2, |w1_tt| <= t
    D Qtx = 2*(Wxs*2/xa + Wsup*t2/2) + 2*(2*(2*t + 2) + (t + 1)*(t + 2))*xb;
    if (near) {                                                                               // Q_tx = 0 and Q_tt = Q_ttx = 0 at x = 1; bounds of Q_txx and Q_ttxx between 1 and x, from
      // |W| <= (t+1)r^2, |W_t| <= 2r, |W_x| <= (2t+2)r^3, |W_tx| <= (t+2)r^2, |W_xx| <= (t^2+6t+6)r^4, |W_txx| <= (t^2+2t+4)r^3, |W_tt| <= 1
      D m1 = 2*r5*(4*(p + 1)*(p + 2) + 2*(p*p + 6*p + 6) + (p + 1)*(p*p + 2*p + 4)) + 2*(2*(2*p + 2) + (p + 1)*(p + 2));
      D m2 = r4*(4*(p + 2)*(p + 2) + 8*(p*p + 2*p + 4) + 2*(p*p + 6*p + 6) + 8*(p + 1)*p + 2*(p + 1)*p*p) + 2*((2*p + 2) + 4*(p + 2) + (p + 1)*p);
      Qtx = min(Qtx, d*m1); Qtt = min(Qtt, d*d/2*m2);
    }
    g.Qhi = Q + H*fabs(Qt) + H*H/2*Qtt + H*h*Qtx + h*fabs(Qx) + h*h/2*Qxx + 1e-12*(1 + t2)*(1 + em);
  }
}

// Kind 2: |x - 1| <= DEL, f = (x-1)^2. By Taylor's formula Uh/f, Wh/f, Qh/f are half the second x-derivatives at a point between 1 and x.
// Whi is a bound of W itself here (f = 1), because (N) is replaced by the integral of n_t alone in this box.
void box_one(vector<Geo>& G) {
  G.resize(cells.size());
  for (size_t i = 0; i < cells.size(); i++) {
    const Cell& c = cells[i]; Geo& g = G[i];
    D t = c.t, H = c.H, p = c.tp, s = c.s, k = c.c, z = c.z, w = c.w, w1 = c.w1, t2 = t*t, t3 = t2*t, y0 = (t - H)*(1 - DEL), p3 = p*p*p, p4 = p3*p, p5 = p4*p;
    D gU = t2*k - 5*t*s + 8*z, gUt = -t2*s - 3*t*k + 3*s;                                     // second x-derivative of Uh at x = 1 (the function n of the paper), and its t-derivative
    D gW = 3*t + t2*s + 5*t*k - 8*s, gWt = t2*k - 3*t*s + 3*z;                                // the same for Wh (the function m of the paper)
    D tt = p*p + p, round = 1e-11*(1 + t2);                                                   // |n''|, |m''| <= t^2 + t
    D eU = H*fabs(gUt) + H*H/2*tt + DEL*p5*A3(y0) + round, eW = H*fabs(gWt) + H*H/2*tt + DEL*p5*B3(y0) + round;
    g.Ulo = (gU - eU)/2; g.mWlo = (-gW - eW)/2; g.Wabs = (fabs(gW) + eW)/2;
    D S0 = p*p*B0(y0, p*(1 + DEL)), S1 = p3*B1(y0), S2 = p4*B2(y0), S3 = p5*B3(y0);           // bounds of W, W_x, W_xx, W_xxx
    g.Whi = min(S0, c.whi + DEL*S1);
    D w1t = t*s - z, W2 = gW + w1, W2t = t2*k - 2*t*s + 2*z;                                  // W2 = W_xx at x = 1
    D gQ = 2*(w1*w1 + w*W2 - w*w1), gQt = 2*(2*w1*w1t + z*W2 + w*W2t - z*w1 - w*w1t);
    D Qtt = 2*(2*(p + 2)*(p + 2) + 2*(2*p + 2)*p + (p*p + 6*p + 6) + 4*(p*p + 2*p + 4) + (p + 1)*p*p + (2*p + 2) + 4*(p + 2) + (p + 1)*p);
    D bound1 = gQ + H*fabs(gQt) + H*H/2*Qtt + DEL*2*(3*S1*S2 + S0*S3) + 1e-10*(1 + t3);
    D bound2 = 2*(S1*S1 + S0*S2) + 2*c.whi*(fabs(w1) + H*(p + 2) + round);
    g.Qhi = min(bound1, bound2)/2;
  }
}

// Kind 3: x >= X, f = eta(x). Here W <= (t/x)(1 + 1/(tx)).
void box_large(D X, vector<Geo>& G) {
  D q = 1/eta(X);
  G.resize(cells.size());
  for (size_t i = 0; i < cells.size(); i++) {
    const Cell& c = cells[i]; Geo& g = G[i];
    D p = c.tp, H = c.H, round = 1e-12*(1 + p*p);
    D dz1 = H*fabs(c.t*c.c - c.s) + H*H/2*p, dw1 = H*fabs(c.t*c.s - c.z) + H*H/2*p;           // variation of z1 and w1 in the cell
    D w1lo = c.w1 - dw1, w1hi = c.w1 + dw1, Wsup = min(p*p/PI, p/X*(1 + 1/((c.t - H)*X)));
    g.Ulo = -(c.z1 + dz1) - c.zhi*q - round;
    g.mWlo = w1lo - Wsup*q - round;
    g.Wabs = max(fabs(w1lo), fabs(w1hi)) + max(c.whi, Wsup)*q + round;
    g.Qhi = max(-2*c.wlo*w1lo, -2*c.whi*w1lo) + Wsup*Wsup*q + round;
    g.Whi = Wsup*q;
  }
}

// Kind 4: 0 < x <= X, f = 1. Qhi is a bound of Qh - W^2; the part W^2 is treated in sum_small.
void box_small(D X, vector<Geo>& G) {
  D e0 = -0.5, e1 = eta(X);
  G.resize(cells.size());
  for (size_t i = 0; i < cells.size(); i++) {
    const Cell& c = cells[i]; Geo& g = G[i];
    D p = c.tp, H = c.H, lo = c.t - H, round = 1e-12*(1 + p*p);
    D dz1 = H*fabs(c.t*c.c - c.s) + H*H/2*p, dw1 = H*fabs(c.t*c.s - c.z) + H*H/2*p;
    D z1max = max(max((c.z1 - dz1)*e0, (c.z1 - dz1)*e1), max((c.z1 + dz1)*e0, (c.z1 + dz1)*e1));                              // max and min of z1 eta and w1 eta
    D w1min = min(min((c.w1 - dw1)*e0, (c.w1 - dw1)*e1), min((c.w1 + dw1)*e0, (c.w1 + dw1)*e1));
    D w1max = max(max((c.w1 - dw1)*e0, (c.w1 - dw1)*e1), max((c.w1 + dw1)*e0, (c.w1 + dw1)*e1));
    D Umin = p*X < 2*PI ? lo*lo*a0(p*X) : 0, Wsup = min(p*p*p*X/6, p*p/PI);                   // a decreases on [0, 2 pi]
    g.Ulo = Umin - c.zhi - z1max - round;
    g.mWlo = c.wlo + w1min - Wsup - round;
    g.Wabs = max(fabs(c.wlo + w1min), fabs(c.whi + w1max)) + Wsup + round;
    D b = c.wlo + 2*w1min;                                                                    // w^2 + 2 w w1 eta >= w b
    g.Qhi = -(b >= 0 ? c.wlo*b : c.whi*b) + round;
    g.Whi = Wsup;
  }
}

// ---------- the part t > END, for a sum that is divided by lam ----------
// Bounds for t > 3000 and x >= 0.05:  W <= 1.01 t/x, w <= 1.01 t, |z1| <= 1.01 t, |w1| <= 2.02 t, c1 <= 2, c3 <= 1/2, c4 <= 1.01 t, c5 <= 1.01/t, c6 <= 1.01 t/pi, c7 <= 2.02 t/pi.
// The sums of all possible negative terms are integrated with t^-5. For lam >= 1 without the division by lam the same bounds are true.
D tail_far(D x, bool withN) {
  D e = fabs(eta(x)), i2 = 1/(2*END*END), i3 = 1/(3*END*END*END), i4 = 1/(4*END*END*END*END);
  D U0 = 2, U1 = 1.01*e, Q2 = 1.03/(x*x) + 4.1*e, W1 = 1.01/x + 1.01 + 2.02*e;                // Uh^- <= U0 + U1 t, Qh^+ <= Q2 t^2, |Wh| <= W1 t
  D s = 2*(U0*i4 + U1*i3) + Q2/2*i2 + 1.01*(U0*i3 + U1*i2) + 1.01*Q2*i3 + 1.01/PI*W1*i2 + 2.02/PI*(U0*i3 + U1*i2);
  return s + (withN ? 2*1.01/PI*1.01/x*i2 : 0);
}
// For |x-1| <= 0.15 the double zero gives Uh^-, |Wh| <= 0.71 t^2 (x-1)^2 and Qh^+ <= 1.65 t^3 (x-1)^2. So for t <= T the negative terms are at most
// (1.65/2 + 0.73*1.01*0.71 + 0.01) t^3 (x-1)^2, and for t > T they are smaller.
D tail_near(D x, bool withN) { return (x - 1)*(x - 1)*1.36/END + (withN ? 2*1.01/PI*1.01/x/(2*END*END) : 0); }

// ---------- the sums ----------
struct Res { D smallest, positive; };                                                         // smallest partial sum from t = pi on (with the tail), sum of the positive terms
D term(const Cell& c, const Geo& g, const Coef& k, bool withN, D gain) {                      // lower bound of l_t (or l_t + n_t) in the cell; gain is a lower bound of W_T(x)/T^3
  D before, after;                                                                            // bounds for t <= T and for t > T
  if (c.range == 0) {                                                                         // here Uh >= 0 and Wh <= 0 by the lemma on the signs
    D u = k.c1lo*max(g.Ulo, 0.0), lo = c.t - c.H;
    before = u + k.c2lo*max(g.mWlo, 0.0) + (withN ? 2*k.c2lo*lo*lo*lo*gain : 0);
    after = u - k.c6*g.Wabs;
    if (!withN && c.tp <= 1) after = max(after, 0.0);                                         // Step 1 of the section
  } else {
    D u = g.Ulo >= 0 ? k.c1lo*g.Ulo : (c.range == 1 ? 0 : k.c1hi*g.Ulo), neg = c.range == 2 ? max(-g.Ulo, 0.0) : 0;
    before = u - (g.Qhi > 0 ? k.c3hi : k.c3lo)*g.Qhi - k.c4*neg - (c.range == 2 ? k.c5*max(g.Qhi, 0.0) : 0);
    after = u - k.c6*g.Wabs - k.c7*neg;
  }
  if (withN) after -= 2*k.c6*g.Whi;
  return k.where == 0 ? before : (k.where == 1 ? after : min(before, after));
}
Res sum(const vector<Geo>& G, const vector<Coef>& K, bool withN, D gain, D tail) {
  D S = 0, low = BIG, pos = 0; bool negative = false, ok = true;
  for (size_t i = 0; i < cells.size(); i++) {
    D v = term(cells[i], G[i], K[i], withN, gain)*cells[i].mass;
    S += v; if (v > 0) pos += v; if (v < 0) negative = true;
    if (negative && !(S > 1e-6*pos)) ok = false;
    if (cells[i].range > 0) low = min(low, S);
  }
  return {ok ? min(low, S - tail) : -pos, pos};                                                 // quotient -1 for a failure
}
// x <= 0.05: the terms with W^2 are  c3 W^2 for pi < t <= T  and  c5 W^2 for 2 pi < t <= T. Their integrals are bounded cell by cell, and also with
// c3 <= 1/2, c5 <= max c5 and  int_0^infinity W_t(x)^2 t^-5 dt = int_0^infinity (y - sin y)^2 y^-5 dy = (4 log 2 - 1)/12 = 0.147715..  for every x.
Res sum_small(const vector<Geo>& G, const vector<Coef>& K, bool withN) {
  const D CW = 0.14772;
  D S = 0, low = BIG, pos = 0, r3 = 0, r5 = 0, c5max = 0; bool negative = false, ok = true;
  for (size_t i = 0; i < cells.size(); i++) if (cells[i].range == 2 && K[i].where != 1) c5max = max(c5max, K[i].c5);
  for (size_t i = 0; i < cells.size(); i++) {
    const Cell& c = cells[i]; const Coef& k = K[i];
    D v = term(c, G[i], k, withN, 0)*c.mass, before = S;
    S += v; if (v > 0) pos += v; if (v < 0) negative = true;
    if (c.range > 0 && k.where != 1) { D W2 = G[i].Whi*G[i].Whi*c.mass; r3 += k.c3hi*W2; if (c.range == 2) r5 += k.c5*W2; }
    D L = min(before, S) - min(CW/2, r3) - min(c5max*CW, r5);                                 // a bound for all tau in the cell
    if ((negative || r3 > 0) && !(L > 1e-6*pos)) ok = false;
    if (c.range > 0) low = min(low, L);
  }
  // t > 3000: W <= t^2/pi, Uh^- <= 2 + 0.51 t, Qh - W^2 <= 2.05 t^2, |Wh| <= t^2/pi + 2.02 t; T may be larger than 3000, so the full bounds for W^2 are used
  bool open = K.back().where != 1;
  D last = S - (open ? CW/2 : min(CW/2, r3)) - (open ? c5max*CW : min(c5max*CW, r5)) - ((withN ? 0.31 : 0.11)/END + 2/(END*END));
  return {ok ? min(low, last) : -pos, pos};
}

// ---------- all boxes ----------
struct Row { D P = BIG, N = BIG; } small_x, general_x, one_x, large_x;                        // smallest quotients (smallest partial sum)/(sum of the positive terms)
bool all_positive = true;
void record(D& entry, Res r) { D q = r.smallest/r.positive; entry = min(entry, q); if (!(q > 1e-6)) all_positive = false; }
vector<pair<D, D>> split(D from, D to, D ratio) {
  vector<pair<D, D>> v;
  for (D l = from; l < to*(1 - 1e-12);) { D m = min(l*ratio, to); if (m > to*(1 - 1e-9)) m = to; v.push_back({l, m}); l = m; }
  return v;
}
int main() {
  add_cells(0.3, PI, 0.001, 0); add_cells(PI, 2*PI, 0.001, 1); add_cells(2*PI, 20, 0.001, 2); add_cells(20, 100, 0.004, 2); add_cells(100, 500, 0.02, 2); add_cells(500, END, 0.1, 2);
  vector<pair<D, D>> X, LP = {{0, 0.02}, {1, BIG}}, LN;
  for (D d = DEL; 1 - d > 0.05*(1 + 1e-12);) { D e = min(min(d*1.03, d + 0.03*(1 - d)), 0.95); if (e > 0.95*(1 - 1e-9)) e = 0.95; X.push_back({1 - e, 1 - d}); d = e; }
  for (D d = DEL; 1 + d < 10;) { D e = min(d*1.03, 9.0); X.push_back({1 + d, 1 + e}); d = e; }
  for (auto& b : split(0.02, 1, 1.04)) LP.push_back(b);
  for (auto& b : split(0.02, 0.48, 1.04)) LN.push_back(b);
  for (auto& b : split(0.48, 0.53, 1.002)) LN.push_back(b);                                   // finer, because T passes 2 pi at lam = 1/2
  for (auto& b : split(0.53, 5, 1.04)) LN.push_back(b);
  printf("%zu cells; %zu intervals for x between 0.05 and 10 without |x-1| < 0.002; %zu intervals for lam in (P), %zu in (N) (and one for x <= 0.05)\n", cells.size(), X.size(), LP.size(), LN.size());
  vector<Geo> g; vector<Coef> k;
  // three special intervals for x
  auto special = [&](D la, D lb, bool P, bool N) {
    coefficients(la, lb, k);
    if (P) {
      box_one(g); record(one_x.P, sum(g, k, false, 0, 1.36/END));
      box_large(10, g); record(large_x.P, sum(g, k, false, 0, 2/(END*END)));                  // t > 3000, divided by eta: at most 3.1 t^2 + 7 t
      box_small(0.05, g); record(small_x.P, sum_small(g, k, false));
    }
    if (N) {
      box_small(0.05, g); record(small_x.N, sum_small(g, k, true));
      if (la > 0) {
        box_large(10, g); record(large_x.N, sum(g, k, true, 0, 2/(END*END)));                 // without the gain
        box_one(g); for (Geo& q : g) q.Ulo = q.mWlo = q.Wabs = q.Qhi = 0;                     // the integral of n_t alone
        D T = T_of(la); record(one_x.N, sum(g, k, true, (1 - DEL)*b0(T*(1 + DEL))/(T*(1 + DEL)), 0.35/(END*END)));
      }
    }
  };
  for (auto& L : LP) special(L.first, L.second, true, false);
  for (auto& L : LN) special(L.first, L.second, false, true);
  special(0, 0.02, false, true);
  printf("x <= 0.05, |x-1| <= 0.002 and x >= 10 are done, smallest quotients: (P) %.4f %.4f %.4f   (N) %.4f %.4f %.4f\n", small_x.P, one_x.P, large_x.P, small_x.N, one_x.N, large_x.N);
  // the other x, in blocks of at most 25 intervals for lam to save memory
  for (int withN = 0; withN < 2; withN++) {
    auto& L = withN ? LN : LP; D& entry = withN ? general_x.N : general_x.P;
    for (size_t from = 0; from < L.size(); from += 25) {
      size_t to = min(L.size(), from + 25); vector<vector<Coef>> C(to - from);
      for (size_t j = from; j < to; j++) coefficients(L[j].first, L[j].second, C[j - from]);
      D block = BIG;
      for (auto& x : X) {
        box_general(x.first, x.second, g);
        D tail = max(tail_far(x.first, withN), tail_far(x.second, withN));                    // convex or monotone functions of x, so the maximum is at an end point
        if (x.first > 0.85 && x.second < 1.15) tail = min(tail, max(tail_near(x.first, withN), tail_near(x.second, withN)));
        for (size_t j = from; j < to; j++) {
          D gain = 0;                                                                         // W_T(x)/T^3 = x (y - sin y)/y^3 with y = Tx decreases with T, and T decreases with lam
          if (withN) { D T = T_of(L[j].first); gain = x.first*b0(T*x.second)/(T*x.second)*(1 - 1e-12); }
          record(block, sum(g, C[j - from], withN, gain, tail));
        }
      }
      entry = min(entry, block);
      printf("(%s) lam-intervals %zu to %zu, 0.05 <= x <= 10: smallest quotient %.4f\n", withN ? "N" : "P", from + 1, to, block); fflush(stdout);
    }
  }
  printf("\nsmallest quotients        (P)      (N)\n0 < x <= 0.05          %.4f   %.4f\n0.05 <= x <= 10        %.4f   %.4f\n|x-1| <= 0.002         %.4f   %.4f\nx >= 10                %.4f   %.4f\n",
    small_x.P, small_x.N, general_x.P, general_x.N, one_x.P, one_x.N, large_x.P, large_x.N);
  printf(all_positive ? "CONFIRMED\n" : "FAILED\n");
  return all_positive ? 0 : 1;
}
