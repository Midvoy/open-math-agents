"""Exact interval certificates for the Fourier version of MathOverflow 136061.

Run with Python 3. No third-party packages or floating-point operations.
Read contact-bounds.txt for the geometric inference and the scope of the result.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt


SCALE = 10**52


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int

    def __add__(self, y):
        y = interval(y)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-interval(y))

    def __rsub__(self, y):
        return interval(y) + (-self)

    def __mul__(self, y):
        y = interval(y)
        ends = [a * b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Interval(min(ends) // SCALE, -(-max(ends) // SCALE))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = interval(y)
        if y.lo <= 0 <= y.hi:
            raise ZeroDivisionError("interval contains zero")
        return self * Interval(SCALE**2 // y.hi, -(-SCALE**2 // y.lo))

    def midpoint(self):
        return Fraction(self.lo + self.hi, 2 * SCALE)

    def magnitude(self):
        return max(-self.lo, self.hi)


def interval(value):
    if isinstance(value, Interval):
        return value
    v = Fraction(value) * SCALE
    return Interval(v.numerator // v.denominator, -(-v.numerator // v.denominator))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def transpose(matrix):
    return list(zip(*matrix, strict=True))


def inverse(matrix):
    """Exact Gauss–Jordan inverse of a rational point matrix."""
    size = len(matrix)
    rows = [list(row) + [Fraction(i == j) for j in range(size)]
            for i, row in enumerate(matrix)]
    for j in range(size):
        k = next(i for i in range(j, size) if rows[i][j])
        rows[j], rows[k] = rows[k], rows[j]
        rows[j] = [a / rows[j][j] for a in rows[j]]
        for i in range(size):
            if i != j:
                rows[i] = [a - rows[i][j] * b for a, b in zip(rows[i], rows[j])]
    return [r[size:] for r in rows]


def basis(x, m):
    """T_j, T'_j, T''_j at x, for j = 1,3,...,2m-1."""
    a, b = (1, 0, 0), (x, 1, 0)
    values = []
    for j in range(1, 2*m):
        if j % 2:
            values.append(b)
        a, b = b, (2*x*b[0] - a[0], 2*b[0] + 2*x*b[1] - a[1],
                   4*b[1] + 2*x*b[2] - a[2])
    return transpose(values)


def weights(m):
    return [Fraction(8, 9*j*j - 1) for j in range(1, 2*m, 2)]


def unpack(m, point):
    k = m // 2
    return point[:m], point[m:m+k], point[m+k:]


def equations(m, point):
    """Constraints at contacts and the weighted stationarity equations, with Jacobian."""
    u, roots, y = unpack(m, point)
    end = m % 2
    nodes = ([1] if end else []) + list(roots)
    data = [basis(x, m) for x in nodes]
    f, jac = [], []
    for i, (v, d, _) in enumerate(data):
        f.append(dot(v, u) - 1)
        jac.append(list(v) + [dot(d, u) if i == l+end else 0 for l in range(len(roots))]
                   + [0] * len(y))
    for l, (_, d, dd) in enumerate(data[end:]):
        f.append(dot(d, u))
        jac.append(list(d) + [dot(dd, u) if l == h else 0 for h in range(len(roots))]
                   + [0] * len(y))
    for j, w in enumerate(weights(m)):
        f.append(w*u[j] - sum(y[i]*v[j] for i, (v, _, _) in enumerate(data)))
        jac.append([w if i == j else 0 for i in range(m)]
                   + [-y[i+end]*data[i+end][1][j] for i in range(len(roots))]
                   + [-v[j] for v, _, _ in data])
    return f, jac


def grid(v):
    """A rational point estimate. Correctness comes from the enclosure check below."""
    return Fraction(round(v * 10**34), 10**34)


def validated_root(m, seeds, box_digits=18):
    roots = [Fraction(s, 10**12) for s in seeds]
    nodes = ([1] if m % 2 else []) + roots
    e = [basis(x, m)[0] for x in nodes]
    w = weights(m)
    gram = [[sum(a*b/c for a,b,c in zip(x,y,w)) for y in e] for x in e]
    y = [sum(row) for row in inverse(gram)]
    u = [dot(col,y)/c for col,c in zip(transpose(e), w)]
    center = list(map(grid, u + roots + y))
    for _ in range(2):
        f, j = equations(m, center)
        j = [[Fraction(v) for v in row] for row in j]
        center = [grid(c-dot(row,f)) for c,row in zip(center,inverse(j))]

    f, j = equations(m, center)
    pre = [[interval(grid(v)) for v in row]
           for row in inverse([[Fraction(v) for v in row] for row in j])]
    radius = SCALE // 10**box_digits
    box = [interval(v) + Interval(-radius, radius) for v in center]
    _, jbox = equations(m, box)
    for i, row in enumerate(pre):
        residual = dot(row,f).magnitude()
        defect = sum((int(i == k) - dot(row,col)).magnitude()
                     for k,col in enumerate(transpose(jbox)))
        # T(x) = x - pre*f(x) is a contraction mapping the whole box into itself.
        assert residual*SCALE + defect*radius < radius*SCALE
    return unpack(m, box)


def positive_profile(u):
    """F(x)/x > 0 on 0 ≤ x ≤ 1, by subdivision in x²."""
    for i in range(2048):
        y = Interval(i*SCALE//2048, -(-((i+1)*SCALE)//2048))
        a, b = 1, 4*y-3
        basis_odd = [a,b]
        while len(basis_odd) < len(u):
            a,b = b, 2*(2*y-1)*b-a
            basis_odd.append(b)
        assert dot(basis_odd[:len(u)],u).lo > 0


def sample_moments(m, n, roots, y):
    nodes = ([1] if m % 2 else []) + list(roots)
    mass = sum(y)
    assert all(a.lo > 0 for a in y)
    out = [interval(0) for _ in range(2*n+1)]
    out[0] = interval(1)
    for x, weight in zip(nodes,y):
        z = 2*x*x-1
        a, b = 1, z
        for j in range(6, len(out), 6):
            out[j] += (weight/mass)*b
            a, b = b, 2*z*b-a
    return out, interval(1)/mass


def pivot_signs(m, n, roots, y, odd):
    moments, lam = sample_moments(m, n, roots, y)
    freqs = range(5,n+1,2)
    matrix = []
    for i in freqs:
        row = []
        for j in freqs:
            c = Fraction(i*j,n*n)
            value = ((1+c)*moments[abs(i-j)] + (-1 if odd else 1)*(1-c)*moments[i+j])/2
            if i == j:
                value -= lam*Fraction(8,i*i-1)
            row.append(value)
        matrix.append(row)
    return symmetric_pivots(matrix)


def symmetric_pivots(matrix):
    signs = []
    for k in range(len(matrix)):
        pivot = matrix[k][k]
        assert pivot.lo > 0 or pivot.hi < 0, "increase precision"
        signs.append(1 if pivot.lo > 0 else -1)
        for i in range(k+1,len(matrix)):
            multiplier = matrix[i][k] / pivot
            for j in range(i,len(matrix)):
                matrix[i][j] -= multiplier * matrix[k][j]
                matrix[j][i] = matrix[i][j]
    return signs


def sqrt_bounds(x):
    x = interval(x)
    assert x.lo >= 0
    return Interval(isqrt(x.lo*SCALE), isqrt(x.hi*SCALE)+1)


def pi_bounds():
    # Machin's identity and the alternating series for arctangent.
    def arctan(d):
        terms = [Fraction((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(36)]
        s = sum(terms[:-1])
        return Interval(interval(s + terms[-1]).lo, interval(s).hi)
    return 16*arctan(5) - 4*arctan(239)


def energy_loss_upper(delta):
    """Maximize the decreasing weighted sum under coordinate and Parseval caps."""
    upper = Fraction(delta.hi, SCALE)
    remaining = Fraction(sqrt_bounds(32*upper).hi, SCALE)
    result = Fraction(0)
    for j in range(3, 2001, 2):
        amount = min(remaining, (round(Fraction(j,3))*upper)**2)
        result += Fraction(8,j*j-1)*amount
        remaining -= amount
        if not remaining:
            return interval(result)
    return interval(result + Fraction(8,2001**2-1)*remaining)


def projection_lower_bound(u, y):
    """Enclose the third-harmonic deficit and bound the candidate projection."""
    pi = pi_bounds()
    root3 = sqrt_bounds(3)
    gmin = 8*(interval(2)/root3 - 1)
    js = 32*root3/pi - 16
    jstar = sum(y)
    delta = interval(4)/pi - sqrt_bounds((3*jstar-2)/2)
    gap = js - jstar
    for _ in range(30):
        improved = (gap + energy_loss_upper(delta))/(2*gmin)
        if improved.hi >= delta.hi:
            break
        delta = improved
    square_pairing, slope = interval(0), interval(0)
    for k, (coeff, w) in enumerate(zip(u,weights(len(u)))):
        d = 2*k+1
        square_pairing += coeff*w*(4*(-1)**k)/(pi*d)
        slope += interval(Fraction(coeff.magnitude(),SCALE))*w*d
    return (square_pairing - slope*delta)/jstar


def contact_moments(nodes, masses, n):
    out = [interval(0) for _ in range(2*n+1)]
    for x, mass in zip(nodes, masses, strict=True):
        a, b = 1, x
        for j in range(0,2*n+1,3):
            out[j] += mass*a
            a,b = b,2*x*b-a
    return out


def deficit_certificate(m, seeds):
    """Control the quadratic form on the near-optimal slice using contact losses."""
    n = 6*m+1
    u, roots, y = validated_root(m,seeds,box_digits=26)
    assert all(0 < x.lo <= x.hi < SCALE for x in roots)
    assert all(a.lo > b.hi for a,b in zip(roots,roots[1:]))
    assert u[0].lo > 0 and all(mass.lo > 0 for mass in y)
    positive_profile(u)
    nodes = ([1] if m%2 else []) + list(roots)
    mass = sum(y)
    probs = [v/mass for v in y]
    alpha = []
    for index, prob in enumerate(probs):
        count = 3 if m%2 and index == 0 else 6
        w = prob/count
        assert (1-2*w).lo > 0
        alpha.append(prob*w/(1-2*w))
    moments = contact_moments(nodes,probs,n)
    correction = contact_moments(nodes,alpha,n)
    beta, gamma = Fraction(9,10), Fraction(3*m*m,7)
    lam = interval(1)/mass
    xmin = projection_lower_bound(u,y)
    ratio = gamma*(1+sum(alpha))/(1-beta)
    assert (1+xmin - ratio*(1-xmin)).lo > 0
    for sign in (1,-1):
        matrix = []
        for i in range(5,n+1,2):
            row = []
            for j in range(5,n+1,2):
                c = Fraction(i*j,n*n)
                entry = beta*((1+c)*moments[abs(i-j)] + sign*(1-c)*moments[i+j])/2
                entry += gamma*(correction[abs(i-j)] + sign*correction[i+j])/2
                if sign == 1:
                    entry += (1-beta+gamma*correction[0])*moments[i]*moments[j]
                    entry -= gamma*(moments[i]*correction[j]+moments[j]*correction[i])
                if i == j:
                    entry -= lam*Fraction(8,i*i-1)
                row.append(entry)
            matrix.append(row)
        assert min(symmetric_pivots(matrix)) == 1
    print(f"Contact-deficit certificate: every minimizer is symmetric for {6*m-3} <= N <= {n+1}")


def check(m, seeds, last_good, first_bad=None):
    assert len(seeds) == m//2 and 6*m-3 <= last_good <= 6*m+1
    u, roots, y = validated_root(m, seeds)
    assert all(0 < x.lo <= x.hi < SCALE for x in roots)
    assert all(a.lo > b.hi for a,b in zip(roots,roots[1:]))
    assert u[0].lo > 0
    positive_profile(u)
    for odd in (False,True):
        assert all(s == 1 for s in pivot_signs(m,last_good,roots,y,odd))
    print(f"Certified all minimizers for {6*m-3} <= N <= {last_good+1}")
    if first_bad is not None:
        assert any(s < 0 for s in pivot_signs(m,first_bad,roots,y,False))
        print(f"At N={first_bad} this sampling matrix has a negative direction.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires Python assertions to be enabled.")
    check(3, [702677932855], 19)
    check(4, [950148628578,582895077796], 25)
    check(5, [863975884936,495293041534], 29, 31)
    deficit_certificate(5, [863975884936,495293041534])
    deficit_certificate(6, [974552274416,779073075182,429565532932])
    deficit_certificate(7, [922895045228,704009799037,378790515125])
    deficit_certificate(8, [984621498939,864526851228,639586411361,338528802759])
