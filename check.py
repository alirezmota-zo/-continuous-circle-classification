"""Independent numerical checks. Requires Python 3.10+ and only its standard library."""
from decimal import Decimal as D, localcontext
from math import atan2, cos, factorial, fsum, pi, sin, sqrt, tau
from cmath import exp, sinh, cosh


def atan_inv(k):
    x = D(1)/k
    return sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(120))


def series():
    with localcontext() as ctx:
        ctx.prec = 110
        p = 16*atan_inv(5) - 4*atan_inv(239)
        # Integrate the Taylor polynomial for sin(pi*u) term by term.
        # This uses neither the closed form for F nor complex exponentials.
        coeff = [(-1)**j * p**(2*j+1) / factorial(2*j+1) for j in range(90)]
        x = [D(0), D(0)]
        N = 80
        for m in range(2, N+1):
            a = m*(m-1)*sum(c/(m+2*j) for j, c in enumerate(coeff))
            if not 0 < a <= p:
                raise ArithmeticError((m, a))
            x[(m+1) % 2] += 2*(-1)**((m+1)//2) * a*p**m/factorial(m)
        err = max(abs(x[0]-p*p), abs(x[1]))
        # a_m <= pi by the sum of inscribed chords. Only the infinite
        # series tail is bounded here. Floating arithmetic is a separate check.
        tail = 2*p*p**(N+1)/factorial(N+1)/(1-p/(N+2))
        if not err <= tail < D('1e-77'):
            raise ArithmeticError((err,tail))
        print(f"m = 2..{N}, max component residual {err:.6E}, series tail bound {tail:.6E}")


def semi(points):
    """Monotone-chain hull, half its closed perimeter, including the segment case."""
    def chain(seq):
        h = []
        for z in seq:
            while len(h) > 1 and ((h[-1]-h[-2]).conjugate() * (z-h[-1])).imag <= 0:
                h.pop()
            h.append(z)
        return h[:-1]
    a = sorted(set(points), key=lambda z:(z.real,z.imag))
    h = chain(a) + chain(a[::-1])
    return fsum(abs(v-h[i-1]) for i,v in enumerate(h))/2


def hull_egf(x,p,z):
    # Group the independent samples by their nonempty occupied sites.
    s = 0j
    for mask in range(1,1 << len(x)):
        ind = [j for j in range(len(x)) if mask >> j & 1]
        a = semi([x[j] for j in ind])
        for j in ind:
            a *= exp(p[j]*z) - 1
        s += a
    return s


def cross(x,p,z,L):
    """Integrate projected quantiles on each region of fixed projection order."""
    cuts = {0.0, tau}
    for i,v in enumerate(x):
        for w in x[:i]:
            t = (atan2((v-w).imag,(v-w).real)+pi/2) % pi
            cuts.update([t,t+pi])
    cuts = sorted(cuts)
    # Q(u)=L*sinh(z*(u-1/2))/sinh(z/2). Compute its primitive.
    def prim(u):
        return (L*cosh(z*(u-.5))/(z*sinh(z/2))).real
    out = []
    for a,b in zip(cuts,cuts[1:]):
        t = (a+b)/2
        order = sorted(range(len(x)),key=lambda j:x[j].real*cos(t)+x[j].imag*sin(t))
        u = 0
        for j in order:
            projection = x[j].real*(sin(b)-sin(a))+x[j].imag*(cos(a)-cos(b))
            out.append(projection*(prim(u+p[j])-prim(u)))
            u += p[j]
    return 2*fsum(out)/tau


def tests():
    # The first four points form a quadrilateral, the last two are inside.
    x = [-2-1j, 2-1j, 1+2j, -1+2j, 0j, .4+.7j]
    p = [.13,.22,.17,.09,.31,.08]
    assert abs(sum(p)-1) < 1e-15 and semi(x) == semi(x[:4])
    for z in (1.25,-2.2,1.4j,-2.7j,1j*pi,-1j*pi):
        L = 1 if abs(z) == pi else 1.3
        factor = 2*L/(pi*z*exp(z/2)*sinh(z/2))
        err = abs(factor*hull_egf(x,p,z) - cross(x,p,z,L))
        if err > 2e-12:
            raise ArithmeticError((z,err))
        print(f"z = {str(z):>21}   hull/quantile cross-term discrepancy {err:.3e}")
        if abs(z)==pi:
            continue
        # Verify the disk marginal numerically, after removing the endpoint
        # square-root singularity by the substitution y=sqrt(L^2-x^2)*sin(t).
        C = ((L*z/sinh(z/2))**2).real
        k = (z*z).real
        N = 4096
        worst = 0
        for u in (.0,.14,.53,.76,.97):
            a = L*u
            def integrand(t):
                r2 = a*a + (L*L-a*a)*sin(t)**2
                return sqrt(C+k*L*L)/(pi*(C+k*r2))
            v = pi/N*fsum(integrand(pi*((i+.5)/N-.5)) for i in range(N))
            worst = max(worst,abs(v-1/sqrt(C+k*a*a)))
        if worst > 2e-12:
            raise ArithmeticError((z,worst))
        print(f"    five disk chords, largest marginal discrepancy {worst:.3e}")


if __name__ == '__main__':
    series()
    tests()
    print('All comparisons passed.')
