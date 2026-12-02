"""Rational bounds for the finite bridge in the MO 136061 comparison.

Run with Python 3, with assertions enabled. All numerical enclosures use
integer endpoints in units of 1/Q. Only the displayed diagnostics are rounded.
"""

from fractions import Fraction
from math import isqrt


Q = 10**12


def ceildiv(a, b):
    return -(-a // b)


def upper(value):
    return ceildiv(Q * value.numerator, value.denominator)


def lower(value):
    return Q * value.numerator // value.denominator


def sqrt_upper(value):
    return isqrt(value * Q) + 1


def kernel_bounds(L):
    """Enclose each coefficient of the normalized endpoint kernel."""
    m = L - 1
    deficit = Fraction(185, 100*L**2)
    pi_low, pi_high = Fraction(31415926, 10**7), Fraction(31415927, 10**7)
    low, high = [0] * L, [0] * L
    for k in reversed(range(m)):
        d = 2*k + 1
        weight = Fraction(8, 9*d*d-1)
        low[k] = low[k+1] + lower(weight * (4/(pi_high*d) - d*deficit))
        high[k] = high[k+1] + upper(weight * (4/(pi_low*d) + d*deficit))
    # Write b_i=(1+e_i)/sum(1+e_j). T e equals the discarded exterior
    # tails of T times the constant vector. The inverse norm is at most 1/.96.
    low_tail = [sum(low[i+1:]) for i in range(L)]
    high_tail = [sum(high[i+1:]) for i in range(L)]
    exterior = [(low_tail[i]+low_tail[m-i], high_tail[i]+high_tail[m-i])
                for i in range(L)]
    radius = ceildiv(max(max(-lo, hi) for lo, hi in exterior)*100, 96)
    # A single Jacobi step with the uniform error bound suffices here.
    offdiag = 2*sum(max(-lo, hi) for lo, hi in zip(low[1:], high[1:]))
    error = ceildiv(radius*offdiag, Q)
    z = []
    assert low[0] > 0
    for lo, hi in exterior:
        lo, hi = lo-error, hi+error
        z.append((Q+min(lo*Q//p for p in (low[0], high[0])),
                  Q+max(ceildiv(hi*Q,p) for p in (low[0], high[0]))))
    total_lo, total_hi = map(sum, zip(*z))
    assert all(lo > 0 for lo, _ in z)
    return [(lo*Q//total_hi, ceildiv(hi*Q,total_lo)) for lo, hi in z]


def bridge(L):
    m = L-1
    bounds = kernel_bounds(L)
    lo, hi = ([0], [0])
    for a,b in bounds:
        lo.append(lo[-1]+a)
        hi.append(hi[-1]+b)

    def mass(i,j):
        # Indices in the half-open interval [i,j), extended by zero.
        i,j = max(0,min(L,i)), max(0,min(L,j))
        return lo[j]-lo[i], min(Q,hi[j]-hi[i])

    differences = [(0,0)]
    norm_lo = sum(a*a for a,_ in bounds)
    norm_hi = sum(b*b for _,b in bounds)
    for k in range(1,L):
        sq_lo = sq_hi = 0
        for i in range(L+k):
            a,b = bounds[i] if i<L else (0,0)
            c,d = bounds[i-k] if i>=k else (0,0)
            sq_lo += max(0,a-d,c-b)**2
            sq_hi += max(b-c,d-a)**2
        differences.append((sq_lo*Q//(2*norm_hi),
                            min(Q,ceildiv(sq_hi*Q,2*norm_lo))))

    # d <= (1.85/L^2)^2 * 2 S, where S=sum W_j round(j/3)^2 <= 3L.
    sd = sqrt_upper(upper(6*Fraction(185, 100)**2 / L**3))
    # sin(pi/(2L)) >= (pi/(2L))*(1-(pi/(2L))^2/6) > 1.56/L.
    inv_s = Fraction(100*L,156)
    # 2 sqrt(2 M L / a_min), with M <= 1.72/L and a_min >= .96.
    factor = sqrt_upper(upper(Fraction(8*172,96)))
    total = 0
    for j in range(3,6*m+2,2):
        third = j%3 == 0
        k = (j-3)//6 if third else (j+1)//6
        r = 3 if third else j-6*k
        dl,du = differences[k]
        C = 2*k+1 if third else 2*k+Fraction(du,Q)*inv_s
        # In a fixed B residue class the m entries have consecutive F
        # indices. Use the m+1 partial sums, including the initial zero.
        width = 0
        for h in (-2,0,2):
            top = 3*m-1
            p = top - ((top-(r-h+3*m))%6)
            first = (r-p-h+3*m)//6
            min_g, max_g = 3*Q, -3*Q
            for i in range(first, first+L):
                # i counts the entries preceding the current index, so
                # CDF(i+k)-CDF(i) is the mass of [i,i+k).
                gl,gu = mass(i,i+k)
                if third:
                    al,au = mass(i-1,i)
                    gl,gu = gl+al//2, gu+ceildiv(au,2)
                else:
                    al,au = mass(0,i)
                    gl,gu = gl+dl*al//Q, gu+ceildiv(du*au,Q)
                min_g, max_g = min(min_g,gl), max(max_g,gu)
            width = max(width,max_g-min_g)
        coefficient = ceildiv(factor*width,Q)+ceildiv(upper(C)*sd*100,96*Q)
        total += ceildiv(8*coefficient**2,(j*j-1)*Q)
    return total


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=19)
    parser.add_argument("--last", type=int, default=191)
    args = parser.parse_args()
    if not __debug__ or not 19 <= args.first <= args.last:
        raise ValueError("require assertions and 19 <= first <= last")
    worst = (0, 0)
    for L in range(args.first, args.last+1):
        value = bridge(L)
        print(f"L={L}: J(v)/d <= {ceildiv(value*10000,Q)}/10000", flush=True)
        assert value < 2*Q, "bound does not force uniqueness"
        worst = max(worst,(value,L))
    print(f"All {args.last-args.first+1} blocks certified; largest bound at L={worst[1]}.")
