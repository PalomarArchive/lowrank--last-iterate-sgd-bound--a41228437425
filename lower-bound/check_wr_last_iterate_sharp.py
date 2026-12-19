"""Audit the Gaussian-kernel block in wr_last_iterate_sharp.tex.

Each x, δ and a coordinate is represented by its integer numerator over k².
The stationary-record inequality, the update identity and the exponents of
all kernel products are checked exactly. Decimal evaluates the remaining
exponentials for a separate numerical check of the directed signs.
The proof at arbitrary k and T is the analytic one in the manuscript.
"""

from decimal import Decimal, getcontext
from functools import lru_cache
from itertools import permutations, product
from random import Random

getcontext().prec = 55
EPSILON = Decimal(1) / 1024
ZERO_TOLERANCE = Decimal("1e-44")


@lru_cache(maxsize=8192)
def kernel(distance_numerator, k):
    return (-Decimal(distance_numerator) / (2 * k**5)).exp()


@lru_cache(maxsize=4096)
def radius(r, k):
    f = Decimal(max(0, min(r - k, k))) / k
    return Decimal(k).sqrt() * (4 * Decimal(r) / k**2 + EPSILON * f).exp()


def data(word, n, N, k):
    ages = dict(zip(reversed(word), range(len(word))))
    ages.update((n + j, j + len(word)) for j in range(N))
    x = tuple(max(0, k - ages.get(i, k)) ** 2 for i in range(n + N))
    e = tuple(int(i in ages) for i in range(n + N))
    a = tuple(k*k*b - p for b, p in zip(e, x))
    b = tuple(4 * (k*k*c + p) for c, p in zip(e, x))
    return (N - len(word), e, x, a, b)


def exact_and_numeric_checks(w, prior, v, k):
    r, e, x, a, b = w
    _, _, _, a0, b0 = prior
    s, f, y, c, d = v
    h = abs(s-r)
    j0 = j2 = ds = dx = inner = d01 = d12 = d02 = count = 0
    for i, j, t, z, p, q, m, n, l, g in zip(e, f, x, y, a, c, a0, b, d, b0):
        delta = p - m
        assert 0 <= delta <= 2*k
        count += delta
        j0 += delta * (i-j)
        j2 += (t-z)**2
        ds += delta * (p-q)
        dx += delta * (z-t)
        inner += (g-n)*(l-n)
        d01 += (m-p)**2
        d12 += (p-q)**2
        d02 += (m-q)**2

    assert count == k*k
    assert 0 <= j0 <= k*k
    assert 2*k*dx <= -j2
    assert inner == 16*(dx - k*k*j0)
    assert ds == dx + k*k*j0
    assert d01 <= 2*k**3
    assert d02 == d01 + d12 - 2*ds
    assert h*k**4 <= 2*(d12+j2)
    assert d12 >= 0 and j2 >= 0

    # Kernel directly on the three pairs of states. This calculation does
    # not use the exponential factorization or a linearization of the step.
    D0, D, E = radius(r+1, k), radius(r, k), radius(s, k)
    K0, K, Km = kernel(d01, k), kernel(d12, k), kernel(d02, k)
    direct = D0*E*Km - D*E*K - D0*D*K0 + D*D + Decimal(inner)/k**4
    S = D*(D0*K0-D)
    P = (Decimal(ds)/k**5).exp()
    identity = S*((E/D)*K - 1) + E*D0*K0*K*(P-1) + Decimal(inner)/k**4
    assert abs(direct - identity) < ZERO_TOLERANCE
    assert S >= 0 and (not k <= r < 2*k or S >= EPSILON)
    assert direct <= S*((E/D)*K - 1) - Decimal(j2)/k**5 + ZERO_TOLERANCE
    assert direct <= -(S/32)*min(1, Decimal(h)/k) + ZERO_TOLERANCE
    return 1


def exhaustive(n, N, k):
    # Up to relabeling we may fix the common final letter to n-1.
    words = [p+(n-1,) for j in range(n) for p in permutations(range(n-1), j)]
    states = [data(w,n,N,k) for w in words]
    previous = [data(w[:-1],n,N,k) for w in words]
    return sum(exact_and_numeric_checks(w,p,v,k)
               for (w,p),v in product(zip(states,previous),states))


def random_comparisons(samples):
    rng = Random(379521)
    for _ in range(samples):
        k = rng.choice((128, 256, 512))
        N = rng.choice((k+2, 2*k+1, 3*k+1))
        n = N+1
        t, u = (rng.randrange(1, N) for _ in range(2))
        w = tuple(rng.sample(range(N),t-1))+(N,)
        if rng.choice((0,1)):
            v = tuple(rng.sample(range(N),u-1))+(N,)
        elif t >= u:
            v = w[-u:]
        else:
            v = tuple(rng.sample(sorted(set(range(N))-set(w)),u-t))+w
        exact_and_numeric_checks(data(w,n,N,k),data(w[:-1],n,N,k),data(v,n,N,k),k)
    return samples


def boundary_comparisons():
    # Test the three consecutive depths r=k-1,k,k+1 and the corresponding
    # switch at r=2k. Here N/k² satisfies the proof's stated smallness bound.
    # The many unused indices may be removed, as their three vectors vanish.
    count = 0
    n = 7
    words = [tuple(range(j)) + (n-1,) for j in range(n)]
    for k, N in ((8192, 8195), (16384, 32771)):
        assert N*4096 <= k*k
        states = [data(w,n,N,k) for w in words]
        previous = [data(w[:-1],n,N,k) for w in words]
        for (w,p),v in product(zip(states,previous),states):
            count += exact_and_numeric_checks(w,p,v,k)
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print("Exhaustive comparisons:",exhaustive(6,131,128))
    print("Additional directed comparisons:",random_comparisons(2000))
    print("Comparisons at the two switches:",boundary_comparisons())
