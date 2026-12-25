# Tests for the paper "The exact Rosenthal-type bound for mean-zero random variables and p > 4". Python 3, no packages, less than a minute.
# This program shares no code with verify.cpp and counterexample.py. It is not part of the proofs. It tests, at random points and with ordinary
# floating point numbers: Theorem 1, the lemmas of Section 4, formula (6), Lemmas 10 to 12 and Proposition 13, and Steps 1 to 3 of Section 6.
import itertools
import math
import random

rng = random.Random(2026)
pi = math.pi


def need(condition, *what):
    if not condition:
        raise SystemExit('ERROR ' + ' '.join(str(w) for w in what))


def poisson(lam):
    """list of (k, probability) without the negligible part"""
    lo, hi = max(0, int(lam - 12 * math.sqrt(lam) - 25)), int(lam + 14 * math.sqrt(lam) + 45)
    return [(k, math.exp(-lam + k * math.log(lam) - math.lgamma(k + 1))) for k in range(lo, hi)]


def bound(q, lam):
    """E|P - lam|^q for a Poisson variable P with mean lam"""
    return sum(p * abs(k - lam) ** q for k, p in poisson(lam))


# ---------- Theorem 1 ----------
def centered(values, probabilities):
    m = sum(v * p for v, p in zip(values, probabilities))
    return [(v - m, p) for v, p in zip(values, probabilities)]


def theorem_1(tests):
    worst = -1.0
    for _ in range(tests):
        family = []
        for _ in range(rng.choice([1, 2, 2, 3, 4, 5, 6])):
            if family and rng.random() < 0.4:
                family.append(family[-1])
                continue
            if rng.random() < 0.8:
                a = rng.random() ** rng.choice([1, 3]) * 0.5 + 1e-3
                s = math.exp(rng.gauss(0, rng.choice([0.1, 1]))) * rng.choice([1, 1, 1, -1])
                family.append(centered([s, 0], [a, 1 - a]))
            else:
                w = [rng.random() for _ in range(3)]
                family.append(centered([rng.gauss(0, 1) for _ in range(3)], [x / sum(w) for x in w]))
        q = rng.uniform(4, 8)
        p = q if rng.random() < 0.6 else rng.uniform(q, 10)
        A = sum(b * abs(a) ** p for X in family for a, b in X)
        B = sum(b * a * a for X in family for a, b in X)
        c = (A / B) ** (1 / (p - 2))
        lam = B / c ** 2
        m = 0.0
        for outcome in itertools.product(*family):
            pr, s = 1.0, 0.0
            for a, b in outcome:
                pr *= b
                s += a
            m += pr * abs(s) ** q
        worst = max(worst, m / (c ** q * bound(q, lam)) - 1)
        need(worst < 0, 'Theorem 1', p, q, family)
    # the example with the coin: E|S|^p is close to the best constant
    for p, constant in ((4.5, 6.6771), (5, 11.7358), (6, 41.0)):
        n = 20000
        t, m = (1 - 1 / n) ** n, 0.0
        for k in range(60):
            m += t * abs(k - 1) ** p
            t *= (n - k) / (k + 1) / (n - 1)
        need(abs(m - constant) < 2e-2 and abs(bound(p, 1.0) - constant) < 6e-5, 'best constant', p, m)
    print('Theorem 1: %d random families, largest value of E|S|^q / bound - 1 is %.4f' % (tests, worst))


# ---------- Section 2 ----------
def section_2():
    """the examples for p = 5, 7 and 4.5: a mixture of two jumps against one jump size, first order in theta"""
    for p, Y, b, a in ((5, {-10: .09, 1: .83, 70: .001, 0: .079}, 16, 12), (7, {-10: .0875, 1: .84, 35: .001, 0: .0715}, 15, 17), (4.5, {-10: .1, 1: .82, 60: .003, 0: .077}, 13, 9)):
        need(abs(sum(Y.values()) - 1) < 1e-12 and abs(sum(y * w for y, w in Y.items())) < 1e-12, 'Y')

        def J(x):
            return sum(w * (abs(y + x) ** p - abs(y) ** p - p * x * spow(y, p - 1)) for y, w in Y.items()) / x ** 2
        B, A = a * b * b + b * a * a, a * b ** p + b * a ** p       # X_1 = b, -a, 0 with the probabilities a theta, b theta, 1 - (a+b) theta (or a multiple)
        c = (A / B) ** (1 / (p - 2))
        two, one = (a * b * b * J(b) + b * a * a * J(-a)) / B, max(J(c), J(-c))
        need(two > one * 1.001, 'Section 2', p, two, one)
        print('Section 2, p = %s: %.6g for the mixture, %.6g for one jump size' % (p, two, one))


# ---------- Section 4 ----------
def compound(jumps):
    """distribution of the centered variable with independent Poisson numbers of jumps, for a list of (jump, mean)"""
    law = [(0.0, 1.0)]
    for x, g in jumps:
        law = [(a + x * (k - g), u * v) for a, u in law for k, v in poisson(g) if u * v > 1e-19]
    return law


def spow(y, r):
    return abs(y) ** r * (1 if y > 0 else -1 if y < 0 else 0)


def section_4(tests):
    for _ in range(tests):
        jumps = [(math.exp(rng.gauss(0, 0.6)), math.exp(rng.uniform(-4, 0.7))) for _ in range(rng.choice([1, 2]))]
        law = compound(jumps)
        r = rng.uniform(1, 4)
        s = rng.choice([0.0, 1.0]) * math.exp(rng.gauss(-0.5, 1.2))
        size = sum(u * abs(y) * (abs(y) + s) ** r for y, u in law)
        need(sum(u * spow(y + s, r + 1) for y, u in law) > -1e-9 * size, 'Lemma 8, first part')
        need(sum(u * y * abs(y + s) ** r for y, u in law) > -1e-9 * size, 'Lemma 8, second part', jumps, r, s)
        q = r + 4
        other = compound([(math.exp(rng.gauss(0, 0.6)), math.exp(rng.uniform(-3, 0)))])
        plus = sum(u * v * abs(y + z) ** q for y, u in law for z, v in other)
        minus = sum(u * v * abs(y - z) ** q for y, u in law for z, v in other)
        need(minus <= plus * (1 + 1e-9), 'Lemma 7', jumps, q)

        def J(x):
            return sum(u * (abs(y + x) ** q - abs(y) ** q - q * x * spow(y, q - 1)) for y, u in law) / x ** 2
        v = [math.exp(rng.uniform(-1.5, 1.5)) for _ in range(2)]
        a, b = min(v), max(v) * 1.2
        e = 1 / (q - 2)
        ja, jm, jb = J(a ** e), J(((a + b) / 2) ** e), J(b ** e)
        need(jm >= (ja + jb) / 2 - 1e-9 * jb and jb >= ja, 'Lemma 9', jumps, q, a, b)
        # the identity in the proof of Lemma 9, with the third form of the left side
        x, h = b ** e, 1e-3 * b ** e
        d1 = (J(x + h) - J(x - h)) / (2 * h)
        d2 = (J(x + h) - 2 * J(x) + J(x - h)) / h ** 2
        n = 40
        right = -q * (q - 1) * (q - 2) * (q - 3) * sum((i + .5) * x / n * (x - (i + .5) * x / n) * sum(u * y * abs(y + (i + .5) * x / n) ** (q - 4) for y, u in law) for i in range(n)) * x / n
        left = x ** 2 * (x * x * d2 - (q - 3) * x * d1)
        need(abs(left - right) < 5e-3 * (abs(right) + x ** 4 * abs(d2) + x ** 3 * abs(d1)), 'identity in Lemma 9', left, right)
    print('Section 4: Lemmas 7, 8 and 9 at %d random points' % tests)


# ---------- Section 5 ----------
def U(t, x):
    return 2 * math.sin(t * x / 2) ** 2 / x ** 2


def W(t, x):
    y = t * x
    return (y - math.sin(y) if y > 0.03 else y ** 3 / 6 * (1 - y * y / 20 * (1 - y * y / 42))) / x ** 2


def sigma(v):
    return v / 2 * (1 - v * v / 12) if v < 1e-3 else min((1 - math.cos(v)) / v, math.sin(v))


def T_of(lam):
    a, b = 0.0, pi / lam + 2
    for _ in range(80):
        m = (a + b) / 2
        if lam * (m - math.sin(m)) >= pi:
            b = m
        else:
            a = m
    return b


def ell_and_n(t, x, lam, T, gain):
    """l_t(x) and n_t(x); gain is W_T(x)/T^3. For x = None: the limit of l_t(x)/x^2 for x to infinity."""
    z, w = U(t, 1.0), W(t, 1.0)
    z1, w1 = t * math.sin(t) - 2 * z, t * z - 2 * w
    if t < 0.02:                                                    # less cancellation
        z1, w1 = -t ** 4 / 12 + t ** 6 / 180, t ** 3 / 6 - t ** 5 / 40
    if x is None:
        Uh, Wh, Qh, Wx = -z1 / 2, -w1 / 2, -w * w1, 0.0
    else:
        e, Wx = (x * x - 1) / 2, W(t, x)
        Uh, Wh, Qh = U(t, x) - z - z1 * e, Wx - w - w1 * e, Wx ** 2 - w * w - 2 * w * w1 * e
    u0, V0 = lam * z, lam * w
    E = math.exp(-u0)
    big = t > 2 * pi
    if t <= min(T, pi):
        return -math.expm1(-u0) * Uh - E * sigma(V0) * Wh, 2 * E * sigma(V0) * t ** 3 * gain
    if t <= T:
        k = lam * math.sin(V0) / (2 * V0)
        return -math.expm1(-u0) * Uh - E * k * Qh - big * ((1 - math.cos(V0)) * max(-Uh, 0) + u0 * k * max(Qh, 0)), 0.0
    return -math.expm1(-u0) * Uh - E * abs(Wh) - big * 2 * max(-Uh, 0), -2 * E * Wx


def random_measure(q):
    """points x_j (with signs) and masses g_j with total mass lam and int |x|^(q-2) dG = lam"""
    lam = math.exp(rng.uniform(-3.5, 3))
    n = rng.choice([1, 2, 2, 3, 4])
    x = [math.exp(rng.gauss(0, rng.choice([0.05, 0.4, 1.0]))) for _ in range(n)]
    g = [rng.random() + 0.01 for _ in range(n)]
    g = [lam * a / sum(g) for a in g]
    c = (sum(a * b ** (q - 2) for a, b in zip(g, x)) / lam) ** (1 / (q - 2))
    return lam, [b / c * rng.choice([1, 1, -1]) for b in x], g


def section_5(tests):
    for _ in range(tests):
        t, x = rng.uniform(1e-2, 2 * pi), math.exp(rng.gauss(0, 1.5))
        e, z, w = (x * x - 1) / 2, U(t, 1.0), W(t, 1.0)
        z1, w1 = t * math.sin(t) - 2 * z, t * z - 2 * w
        need(z1 <= 1e-15 and U(t, x) - z - z1 * e >= -1e-13 * (1 + e * e), 'Lemma 10 (a)', t, x)
        if t <= pi:
            need(w1 >= -1e-14 and W(t, x) - w - w1 * e <= 1e-13 * (1 + e * e), 'Lemma 10 (b)', t, x)
        a, b = rng.uniform(0.01, 30), rng.uniform(0.01, 30)
        need(W(max(a, b), x) / max(a, b) ** 3 <= W(min(a, b), x) / min(a, b) ** 3 * (1 + 1e-9), 'Lemma 10 (c)')
        v0 = pi * rng.random() + 1e-9
        v = v0 * rng.random()
        need(math.cos(v) - math.cos(v0) >= sigma(v0) * (v0 - v) - 1e-14, 'Lemma 11 (a)', v, v0)
        v = rng.gauss(0, 4)
        need(math.cos(v0) - math.cos(v) <= math.sin(v0) / (2 * v0) * (v * v - v0 * v0) + 1e-14, 'Lemma 11 (b)', v, v0)
    print('Section 5: Lemmas 10 and 11 at %d random points' % tests)
    count = 0
    for _ in range(tests // 10):
        q = rng.uniform(4, 6)
        lam, x, g = random_measure(q)
        T = T_of(lam)

        def part(t, sign):
            return sum(a * W(t, abs(b)) for a, b in zip(g, x) if b * sign > 0)
        if part(T, -1) > part(T, 1):
            x = [-b for b in x]
        kappa = lam - sum(a * b * b for a, b in zip(g, x))
        need(kappa > -1e-9 * lam, 'Hoelder')
        for _ in range(20):
            t = rng.choice([rng.uniform(0.05, pi), rng.uniform(0.05, 2 * pi), rng.uniform(2 * pi, 40), T * rng.uniform(0.5, 1.5)])
            u, V = sum(a * U(t, abs(b)) for a, b in zip(g, x)), part(t, 1) - part(t, -1)
            u0, V0 = lam * U(t, 1.0), lam * W(t, 1.0)
            delta = (math.exp(-u) * math.cos(V) + u) - (math.exp(-u0) * math.cos(V0) + u0)
            low = kappa * ell_and_n(t, None, lam, T, 0.0)[0]
            for a, b in zip(g, x):
                l, n = ell_and_n(t, abs(b), lam, T, W(T, abs(b)) / T ** 3)
                low += a * (l + (n if b < 0 else 0.0))
            need(delta >= low - 1e-10 * (1 + u + u0 + abs(low)), 'Lemma 12', q, lam, t, x, g)
            count += 1
    print('Section 5: Lemma 12 at %d random points' % count)


NODES = [(0.1834346424956498, 0.3626837833783620), (0.5255324099163290, 0.3137066458778873), (0.7966664774136267, 0.2223810344533745), (0.9602898564975363, 0.1012285362903763)]
NODES += [(-a, b) for a, b in NODES]


def formula_6(tests):
    """formula (6) with the integral from 0 to infinity: the part t < 0.05 is negligible, the part t > M is added by hand"""
    for _ in range(tests):
        q = rng.uniform(4.3, 5.7)
        lam, x, g = random_measure(q)
        while lam > 3 or max(map(abs, x)) > 3:
            lam, x, g = random_measure(q)
        law = compound([(b, a / b ** 2) for a, b in zip(g, x)])
        left = bound(q, lam) - sum(u * abs(y) ** q for y, u in law)

        def D(t):
            u, V = sum(a * U(t, abs(b)) for a, b in zip(g, x)), sum(a * W(t, abs(b)) * (1 if b > 0 else -1) for a, b in zip(g, x))
            u0, V0 = lam * U(t, 1.0), lam * W(t, 1.0)
            return (math.exp(-u) * math.cos(V) + u) - (math.exp(-u0) * math.cos(V0) + u0)
        integral, power, a = 0.0, 0.0, 0.05
        while a < 400:
            h = min(0.05 * a, 0.25)
            for s, weight in NODES:
                t = a + h / 2 * (1 + s)
                integral += weight * h / 2 * D(t) / t ** (q + 1)
                power += weight * h / 2 * (1 - t * t / 2 + t ** 4 / 24 - math.cos(t)) / t ** (q + 1)
            a += h
        c = 0.05
        d = D(c) / c ** 6                                          # both integrands behave like t^(5-q) near 0
        integral += d * c ** (6 - q) / (6 - q)
        power += c ** (6 - q) / (720 * (6 - q)) + a ** (4 - q) / (24 * (q - 4)) - a ** (2 - q) / (2 * (q - 2)) + a ** -q / q
        need(abs(left - integral / power) < 2e-3 * (abs(left) + 1e-2 * bound(q, lam)), 'formula (6)', q, lam, x, g, left, integral / power)
    print('Section 5: formula (6) for %d random measures by numerical integration' % tests)


# ---------- Proposition 13 ----------
def integrals(lam, x):
    """smallest partial integrals of (P) and (N) after t = min(T, pi), divided by the value there"""
    T = T_of(lam)
    gain = W(T, x) / T ** 3
    ends = sorted([0.02, pi, 2 * pi, T, 30.0, 150.0, max(500.0, 3 * T)])
    P = N = 0.0
    low_p = low_n = 1e9
    first = None
    for a, b in zip(ends, ends[1:]):
        if a < 0.02 or b - a < 1e-12:
            continue
        m = int((b - a) * max(1.0, x / 2) / (0.2 if a < 30 else 0.5 if a < 150 else 1.0)) + 1
        h = (b - a) / m
        for i in range(m):
            for s, weight in NODES:
                t = a + (i + 0.5 + s / 2) * h
                l, n = ell_and_n(t, x, lam, T, gain)
                P += weight * h / 2 * l / t ** 5
                N += weight * h / 2 * (l + n) / t ** 5
            if a + (i + 1) * h >= min(T, pi) - 1e-9:
                first = first or (P, N)
                low_p, low_n = min(low_p, P), min(low_n, N)
    return low_p / first[0], low_n / first[1]


def proposition_13(tests):
    points = [(0.128, 0.99), (0.128, 1.01), (0.02, 0.99), (0.5, 1.06), (0.6, 0.61), (1.0, 0.05), (0.07, 0.77), (2.4, 0.05), (0.005, 0.99), (0.3, 1e-3), (0.3, 12.0)]
    while len(points) < tests:
        points.append((math.exp(rng.uniform(-5, 3)), abs(1 + rng.choice([-1, 1]) * math.exp(rng.uniform(-5, 2)))))
    low = [min(v) for v in zip(*(integrals(*z) for z in points))]
    need(low[0] > 0 and low[1] > 0, 'Proposition 13')
    print('Proposition 13: %d points (lam, x), smallest quotients %.3f for (P) and %.3f for (N)' % (len(points), low[0], low[1]))


# ---------- Section 6 ----------
def integrate(f, a, b, m):
    h = (b - a) / m
    return sum(weight * h / 2 * f(a + (i + 0.5 + s / 2) * h) for i in range(m) for s, weight in NODES)


def section_6():
    for _ in range(20000):
        t, x = rng.uniform(0.2, 1), math.exp(rng.uniform(-3, 4))
        e, z, w = (x * x - 1) / 2, U(t, 1.0), W(t, 1.0)
        Uh, Wh = U(t, x) - z - (t * math.sin(t) - 2 * z) * e, W(t, x) - w - (t * z - 2 * w) * e
        need(abs(Wh) <= 3125 / t ** 3 * Uh + 1e-13 * (1 + e), 'Step 1', t, x)
        need(pi * z / w > 8.6 / t and math.exp(8.6 / t) - 1 > 3125 / t ** 3, 'Step 1, exponential')

    def sides(lam, x):
        T = T_of(lam)
        left = W(T, x) / T ** 3 * integrate(lambda t: math.exp(-lam * U(t, 1.0)) * sigma(lam * W(t, 1.0)) / t ** 2, 1e-6, min(T, pi), 60)
        right = integrate(lambda t: math.exp(-lam * U(t, 1.0)) * W(t, x) / t ** 5, T, 2 * T + 60, int((T + 60) * max(4, 2 * x)))
        return left, right
    for lam in (0.004, 0.02):
        for x in (0.05, 0.3, 1.0, 3.0):
            left, right = sides(lam, x)
            T = T_of(lam)
            need(left > 0.78 / (x * T ** 3) > 0.37 / (x * T ** 3) > right, 'Step 2', lam, x)
    for lam in (5.0, 7.0, 20.0, 100.0):
        T = T_of(lam)
        gamma = integrate(lambda t: math.exp(-lam * U(t, 1.0)) * sigma(lam * W(t, 1.0)) / t ** 2, 1e-6, T, 200)
        h = integrate(lambda t: math.exp(-lam * U(t, 1.0)) / t ** 2, T, 300, 3000) + 1 / 300
        need(T < 1.63 and gamma > 0.079 and h < 0.066, 'Step 3', lam, gamma, h)
        for x in (0.05, 0.5, 1.0, 3.0):
            left, right = sides(lam, x)
            need(left > right, 'Step 3', lam, x)
    need(abs(sum(2.5 ** (2 * k) / math.factorial(k) ** 2 for k in range(40)) * math.exp(-5) - 0.18354) < 1e-5, 'mean of exp(-5(1-cos s))')
    total = integrate(lambda y: W(y, 1.0) ** 2 / y ** 5, 1e-6, 400, 4000) + 1 / (2 * 400 ** 2)
    need(abs(total - (4 * math.log(2) - 1) / 12) < 1e-6, 'integral of W^2', total)
    print('Section 6: Steps 1, 2 and 3 and the integral of (y - sin y)^2 / y^5')


theorem_1(6000)
section_2()
section_4(250)
section_5(20000)
formula_6(12)
proposition_13(400)
section_6()
print('CONFIRMED')
