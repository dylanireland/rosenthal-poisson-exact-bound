# The counterexample of Section 2 of the paper, with exact fractions. Python 3, no packages.
#
# Theorem 1.3 of I. Pinelis, Exact Rosenthal-type bounds, Ann. Probab. 43 (2015), says for p = q = 5 and E Y = 0:
#   E|Y + X_1 + ... + X_n|^5 <= max( E|Y + c(P - lam)|^5, E|Y - c(P - lam)|^5 ),   P a Poisson variable with mean lam,
# if the X_i are independent, have mean zero and are independent of Y. Here c^2 lam = B = sum E X_i^2 and c^5 lam = A = sum E|X_i|^5.
# This program shows that it is false for n = 1, the variable Y below and X_1 with the values 16, -12, 0.
from fractions import Fraction as F
from math import factorial

Y = {-10: F(90, 1000), 1: F(830, 1000), 70: F(1, 1000), 0: F(79, 1000)}
assert sum(Y.values()) == 1 and sum(y * p for y, p in Y.items()) == 0


def mean(shift):
    """E|Y + shift|^5"""
    return sum(p * abs(y + shift) ** 5 for y, p in Y.items())


def J(x):
    """J(x) = E( |Y+x|^5 - |Y|^5 - 5 x Y |Y|^3 ) / x^2"""
    return sum(p * (abs(y + x) ** 5 - abs(y) ** 5 - 5 * x * y * abs(y) ** 3) for y, p in Y.items()) / x ** 2


# 1. The formulas for J. Both sides, multiplied by x^2, are polynomials of degree 5 on 10 <= x <= 70, so six points are enough.
for x in (F(10), F(12), F(16), F(30), F(50), F(70)):
    assert J(x) == x ** 3 + F(1473, 10) * x + F(25383, 10) + 9000 / x - 18000 / x ** 2
    assert J(-x) == F(998, 1000) * x ** 3 + F(7, 10) * x ** 2 + F(493, 10) * x + F(43217, 10) + F(83, 10) / x - F(166, 100) / x ** 2
print('the formulas for J(x) and J(-x), 10 <= x <= 70, are right')


def cube_root(r, digits=40):
    """fractions a <= r^(1/3) <= b with b - a = 10^(-digits)"""
    n = r.numerator * 10 ** (3 * digits) // r.denominator
    a = 1 << (n.bit_length() // 3 + 1)
    while a ** 3 > n:                       # Newton's method from above for the integer cube root
        a = min(a - 1, (2 * a + n // a ** 2) // 3)
    while (a + 1) ** 3 <= n:
        a += 1
    return F(a, 10 ** digits), F(a + 1, 10 ** digits)


def poisson_side(sign, c, lam):
    """an upper bound of E|Y + sign c (P - lam)|^5, if c and lam are only known to lie in the given intervals"""
    lo, hi = lam
    e = 1 - lo + lo ** 2 / 2 - lo ** 3 / 6 + lo ** 4 / 24           # upper bound of exp(-lam)
    K, s = 12, F(0)
    for k in range(K + 1):                  # y + sign c (k - l) is linear in c and in l, so its extreme values are at the corners
        s += e * hi ** k / factorial(k) * sum(p * max(abs(y + sign * a * (k - l)) ** 5 for a in c for l in lam) for y, p in Y.items())
    # for k > K the fifth powers are at most (70 + 20 k)^5, and every term of this bound is less than half of the one before it
    return s + 2 * hi ** (K + 1) / factorial(K + 1) * F(70 + 20 * (K + 1)) ** 5


# 2. The theorem fails for X_1 = 16, -12, 0 with the probabilities 3 theta, 4 theta, 1 - 7 theta.
base = mean(0)
for theta in (F(1, 10 ** 6), F(1, 10 ** 5), F(3, 10 ** 5)):
    X = {16: 3 * theta, -12: 4 * theta, 0: 1 - 7 * theta}
    assert sum(X.values()) == 1 and sum(x * q for x, q in X.items()) == 0
    B = sum(q * x ** 2 for x, q in X.items())
    A = sum(q * abs(x) ** 5 for x, q in X.items())
    assert B == 1344 * theta and A / B == F(21568, 7)
    c = cube_root(A / B)
    assert c[0] ** 3 <= A / B <= c[1] ** 3 and c[1] < 20
    lam = (B / c[1] ** 2, B / c[0] ** 2)
    assert 0 < lam[0] <= lam[1] < F(1, 100)
    left = sum(q * mean(x) for x, q in X.items())
    assert left == base + theta * (768 * J(F(16)) + 576 * J(F(-12)))
    right = max(poisson_side(1, c, lam), poisson_side(-1, c, lam))
    assert left > right
    print('theta = %.0e: E|Y+X_1|^5 = %.4f, both Poisson values are below %.4f' % (theta, left, right))
print('c = %.6f, (J(c), J(-c)) = (%.3f, %.3f), (768 J(16) + 576 J(-12))/1344 = %.3f' % (c[0], J(c[0]), J(-c[0]), (768 * J(F(16)) + 576 * J(F(-12))) / 1344))
print('CONFIRMED')
