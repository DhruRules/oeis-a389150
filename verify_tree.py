"""Verify the complete prime-prefix tree for OEIS A389150, using Python 3."""

from itertools import combinations
from math import gcd, isqrt, prod


def sieve(limit):
    prime = bytearray(b"\x01") * (limit + 1)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p :: p] = bytes((limit - p * p) // p + 1)
    return prime


def factor(n):
    result = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            result.append(d)
            n //= d
        d += 1
    if n > 1:
        result.append(n)
    return result


def roots_of_unity(primes):
    """All residues whose square is one modulo the product of the primes."""
    modulus, roots = 1, {0}
    for p in primes:
        inverse = pow(modulus, -1, p)
        roots = {
            r + modulus * (((sign - r) * inverse) % p)
            for r in roots
            for sign in {-1, 1}
        }
        modulus *= p
    return roots


def meets_definition(n, divisors):
    return all(gcd(d * d - 1, n) > 1 for d in divisors if d < n)


def verify():
    # Enumerate candidates by factoring prefix products plus and minus one.
    # Independently reconstruct every child using CRT roots and a prime sieve.
    queue = [(2, 3)]
    terms = {1}
    for primes in queue:
        n = prod(primes)
        assert n not in terms
        terms.add(n)
        divisors = [prod(s) for k in range(len(primes) + 1) for s in combinations(primes, k)]
        assert meets_definition(n, divisors)
        minus, plus = factor(n - 1), factor(n + 1)
        candidates = sorted(set(minus + plus))
        children = [q for q in candidates if q > primes[-1] and (q * q - 1) % n == 0]

        prime = sieve(n + 1)
        residues = roots_of_unity(primes)
        in_range = residues | {r + n for r in residues if r <= 1}
        alternate = sorted(q for q in in_range if q > primes[-1] and prime[q] and n % q in {1, q - 1})
        assert alternate == children, (primes, alternate, children)
        print(f"{n:>7}   {str(minus):<22} {str(plus):<22} {children}")
        queue.extend(primes + (q,) for q in children)

    expected = {1, 6, 30, 42, 870, 930, 1722, 1806, 863970, 2963562, 2967006}
    assert terms == expected
    print(f"Verified {len(terms)} terms: {sorted(terms)}")


if __name__ == "__main__":
    verify()
