import os
from math import gcd, isqrt, prod

# Sieve primes to BOUND once.  They are packed into subchunks whose
# product fits in about 256 bits, and subchunks are packed into groups
# of about 2048 bits, so that stripping small factors is mostly a few
# C-implemented gcd calls instead of a Python trial-division loop.
BOUND = 30000
_sieve = bytearray(b"\x01") * (BOUND + 1)
_sieve[0] = _sieve[1] = 0
for _i in range(2, isqrt(BOUND) + 1):
    if _sieve[_i]:
        _sieve[_i * _i :: _i] = b"\x00" * len(_sieve[_i * _i :: _i])

_primes = []
_find = _sieve.find
_append = _primes.append
_p = _find(1)
while _p != -1:
    _append(_p)
    _p = _find(1, _p + 1)
del _sieve, _find, _append

# pi(1000)=168, pi(3000)=430, pi(10000)=1229 split the prime list
# into the first stripping pass, the extended pass, and the four
# Pollard p-1 stages (bounds 1000, 3000, 10000, 30000).
_first = _primes[:168]
_rest = _primes[168:]
_stage_powers = [_primes[:168], _primes[168:430],
                 _primes[430:1229], _primes[1229:]]
# Small primes contribute prime powers, not just themselves, to the
# p-1 stage exponents: add the extra ratio for each stage bound.
for _p in _primes[:40]:            # primes up to 173, p*p <= BOUND
    _included = 1
    for _stage, _bound in enumerate((1000, 3000, 10000, 30000)):
        _power = 1
        while _power * _p <= _bound:
            _power *= _p
        if _power > _included:
            # The prime itself is already in the stage's slice; only
            # the extra prime-power ratio needs appending.
            _extra = _power // max(_included, _p)
            if _extra > 1:
                _stage_powers[_stage].append(_extra)
            _included = _power
del _primes


def _make_groups(primes, per_sub):
    subs = []
    for i in range(0, len(primes), per_sub):
        chunk = primes[i:i + per_sub]
        subs.append((prod(chunk), chunk))
    groups = []
    for i in range(0, len(subs), 8):
        group = subs[i:i + 8]
        groups.append((prod([s[0] for s in group]), group))
    return groups


FIRST_GROUPS = _make_groups(_first, 24)
REST_GROUPS = _make_groups(_rest, 17)
del _first, _rest

_stage_exponents = [None, None, None, None]


def stage_exponent(stage):
    exp = _stage_exponents[stage]
    if exp is None:
        exp = prod(_stage_powers[stage])
        _stage_exponents[stage] = exp
    return exp


def strip(n, groups, out):
    """Divide out every prime factor covered by groups; return remainder."""
    for group_prod, subs in groups:
        if n == 1:
            break
        if gcd(n, group_prod) == 1:
            continue
        for sub_prod, primes in subs:
            if n == 1:
                break
            g = gcd(n, sub_prod)
            if g == 1:
                continue
            for p in primes:
                if g == 1:
                    break
                if g % p == 0:
                    while n % p == 0:
                        n //= p
                        out.append(p)
                    while g % p == 0:
                        g //= p
    return n


def mr_passes(n, bases):
    """Strong Miller-Rabin test of odd n to the given bases."""
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    nm1 = n - 1
    for a in bases:
        if a >= n:
            a %= n
            if a == 0:
                continue
        x = pow(a, d, n)
        if x == 1 or x == nm1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == nm1:
                break
        else:
            return False
    return True


def is_prime(n, base2_done=False):
    """Deterministic primality for n < 2**62 (proven base sets by size)."""
    if n < 4759123141:
        bases = (7, 61) if base2_done else (2, 7, 61)
    elif n < 2152302898747:
        bases = (3, 5, 7, 11) if base2_done else (2, 3, 5, 7, 11)
    elif n < 3474749660383:
        bases = (3, 5, 7, 11, 13) if base2_done else (2, 3, 5, 7, 11, 13)
    elif n < 341550071728321:
        bases = (3, 5, 7, 11, 13, 17) if base2_done else (2, 3, 5, 7, 11, 13, 17)
    elif base2_done:
        bases = (325, 9375, 28178, 450775, 9780504, 1795265022)
    else:
        bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
    return mr_passes(n, bases)


def rho_steps(n, c):
    """Pollard-Brent search for a factor of composite n, as a generator.

    Yields the cumulative inner-step count after each batch so the
    caller can pause the walk, try something else, and resume it
    without losing progress.  Returns a nontrivial factor, or None
    if this polynomial collapsed onto n itself.
    """
    y = 2
    r = 1
    q = 1
    steps = 0
    g = 1
    x = ys = 2
    while g == 1:
        x = y
        for _ in range(r):
            y = (y * y + c) % n
        k = 0
        while k < r:
            ys = y
            batch = 128 if r - k > 128 else r - k
            for _ in range(batch):
                y = (y * y + c) % n
                q = q * (x - y) % n
            g = gcd(q, n)
            if g > 1:
                break
            k += batch
            steps += batch
            yield steps
        r <<= 1
    # Replay the last batch one step at a time to isolate the factor.
    while True:
        ys = (ys * ys + c) % n
        g = gcd(x - ys, n)
        if g > 1:
            break
    return g if g < n else None


def p_minus_1_stages(n):
    """Staged Pollard p-1: cheap C pow() lottery for a smooth p-1.

    Stage exponents multiply to lcm(1..bound); a factor appears as
    soon as the cumulative exponent is a multiple of p-1 for some
    prime factor p of n.  Yields None after each stage that finds
    nothing, so the caller decides how far to take it; returns a
    nontrivial factor, or None when every stage is exhausted.
    """
    a = 2
    for stage in range(4):
        prev_a = a
        a = pow(a, stage_exponent(stage), n)
        g = gcd(a - 1, n)
        if g == 1:
            yield None
            continue
        if g < n:
            return g
        # Every factor turned up in this stage at once: replay the
        # stage in small groups of prime powers to isolate one.
        powers = _stage_powers[stage]
        a = prev_a
        for i in range(0, len(powers), 16):
            group = powers[i:i + 16]
            prev_a = a
            a = pow(a, prod(group), n)
            g = gcd(a - 1, n)
            if g == 1:
                continue
            if g < n:
                return g
            a = prev_a
            for power in group:
                prev_a = a
                a = pow(a, power, n)
                g = gcd(a - 1, n)
                if 1 < g < n:
                    return g
                if g == n:
                    a = prev_a
                    break
            else:
                continue
            break
        return None
    return None


def find_factor(n):
    """One nontrivial factor of composite n with no factor <= BOUND.

    Brent's rho does the work; at growing step thresholds the walk
    pauses for one Pollard p-1 stage, whose C-implemented pow() is
    a cheap lottery ticket on a smooth p-1 that rho cannot match.
    The thresholds adapt on their own: a small factor ends the walk
    before the expensive stages are ever reached.
    """
    root = isqrt(n)
    if root * root == n:
        return root
    p1 = p_minus_1_stages(n)
    thresholds = (1000, 4000, 16000, 64000)
    stage = 0
    c = 1
    while True:
        walk = rho_steps(n, c)
        steps = 0
        while True:
            if stage < 4 and steps >= thresholds[stage]:
                stage += 1
                try:
                    next(p1)
                except StopIteration as done:
                    if done.value is not None:
                        return done.value
                    stage = 4
                continue
            try:
                steps = next(walk)
            except StopIteration as done:
                if done.value is not None:
                    return done.value
                break
        c += 1


def factorize(n):
    out = []
    rem = strip(n, FIRST_GROUPS, out)
    if rem == 1:
        return out
    if rem < 1000000:
        # Any composite remainder would have a factor below 1000.
        out.append(rem)
        out.sort()
        return out
    if mr_passes(rem, (2,)):
        if is_prime(rem, base2_done=True):
            out.append(rem)
            out.sort()
            return out
    # Composite remainder: strip medium factors, then split what is
    # left with p-1 / rho.  Stack items are (value, needs_strip).
    stack = [(rem, True)]
    while stack:
        m, needs_strip = stack.pop()
        if needs_strip:
            m = strip(m, REST_GROUPS, out)
            if m == 1:
                continue
            if m < 900000000:
                # Any composite remainder would have a factor <= BOUND.
                out.append(m)
                continue
            if is_prime(m):
                out.append(m)
                continue
        elif is_prime(m):
            out.append(m)
            continue
        d = find_factor(m)
        stack.append((d, False))
        stack.append((m // d, False))
    out.sort()
    return out


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    name = None
    for entry in os.listdir(in_dir):
        if entry.endswith(".in"):
            name = entry
            break
    with open(os.path.join(in_dir, name), "rb") as fh:
        data = fh.read().split()
    count = int(data[0])
    lines = []
    cache = {}
    for token in data[1:1 + count]:
        x = int(token)
        line = cache.get(x)
        if line is None:
            line = " ".join(map(str, factorize(x)))
            cache[x] = line
        lines.append(line)
    out_name = name[:-3] + ".out"
    with open(os.path.join(out_dir, out_name), "w") as fh:
        fh.write("\n".join(lines))
        fh.write("\n")


if __name__ == "__main__":
    main()
