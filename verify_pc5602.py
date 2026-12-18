"""Exact checks of the finite construction in PC-5602, using only Python integers.

Run with python3 -I -B verify_pc5602.py. Geometry and the spectral arguments
are proved separately in PROOF.md.
"""

from itertools import product

COPIES = range(3)
MAIN = range(256)
AUX = range(4)
SHEETS = tuple(product(COPIES, MAIN, AUX))
BETA = 0x55


def check(ok, claim):
    if not ok:
        raise AssertionError(claim)


def turn(v, power=1):
    # Bit 0 is the first coordinate. The matrix sends (a,b) to (b,a+b).
    for _ in range(power % 3):
        v = (v >> 1) | (((v & 1) ^ (v >> 1)) << 1)
    return v


def spin(x, r=0, s=0, extra=0):
    return sum(turn((x >> (2*j)) & 3, exponent + extra) << (2*j)
               for j, exponent in enumerate((r, s, r+s, r-s)))


def sign(k, x):
    return 1 - 2 * (bin(k & x).count("1") % 2)


def cycle(p):
    i, x, y = p
    return ((i+1) % 3, spin(x, extra=1), y)


def generators():
    for j in range(8):
        yield lambda p, b=1 << j: (p[0], p[1] ^ b, p[2])
    for i, b in product(COPIES, (1, 2)):
        yield lambda p, i=i, b=b: (p[0], p[1], p[2] ^ (b if p[0] == i else 0))
    for r, s in ((1, 0), (0, 1)):
        yield lambda p, r=r, s=s: (p[0], spin(p[1], r, s), turn(p[2], r))
    yield cycle


def graph_check(count):
    # Two 16-cycles and 16 rungs. A spanning tree uses one rung and two paths.
    edges = [(16*k+j, 16*k+(j+1) % 16) for k in range(2) for j in range(16)]
    edges += [(j, j+16) for j in range(16)]
    stars = [tuple(e for e in edges if v in e) for v in range(32)]
    check(all(len(star) == 3 for star in stars), "trivalent graph")
    check(len(set(stars)) == 32, "distinct incident edge triples")
    check(len(edges)-32+1 == count, "enough free generators")


def action_check(perms):
    space = set(SHEETS)
    check(len(space) == 3072, "sheet count")
    for g in perms:
        check(set(g.values()) == space, "permutation")
    origin = (0, 0, 0)
    seen, stack = {origin}, [origin]
    while stack:
        p = stack.pop()
        for g in perms:
            q = g[p]
            if q not in seen:
                stack.append(q)
                seen.add(q)
    check(seen == space, "transitive monodromy")
    # A commuting map's value at the origin is fixed by every generator
    # fixing the origin. Transitivity then determines the entire map.
    stabilizers = [g for g in perms if g[origin] == origin]
    check({p for p in space if all(g[p] == p for g in stabilizers)}
          == {origin}, "trivial centralizer")


def fourier_check(perms):
    # Construct dual permutations from the actual images of bit vectors.
    # Auxiliary functions are unrestricted in each Fourier subspace.
    for g in perms:
        for i in COPIES:
            j, b, _ = g[i, 0, 0]
            images = [g[i, 1 << t, 0][1] ^ b for t in range(8)]
            for x in MAIN:
                lx = b
                for t, image in enumerate(images):
                    if x & (1 << t):
                        lx ^= image
                for y in AUX:
                    check(g[i, x, y] == (j, lx, g[i, 0, y][2]), "affine action")
    todo = set(product(COPIES, MAIN))
    blocks, pairs = 0, 0
    char = [[sign(k, x) for x in MAIN] for k in MAIN]
    check(sum(char[BETA]) == 0, "zero mean")
    while todo:
        p = todo.pop()
        orbit, stack = {p}, [p]
        while stack:
            j, k = stack.pop()
            # Pull back a character on copy j by each permutation.
            for g in perms:
                i, = (i for i in COPIES if g[i, 0, 0][0] == j)
                b = g[i, 0, 0][1]
                m = sum((1 << t) for t in range(8)
                        if sign(k, g[i, 1 << t, 0][1] ^ b) == -1)
                if (i, m) not in orbit:
                    todo.remove((i, m))
                    orbit.add((i, m))
                    stack.append((i, m))
        keys = [k for i, k in orbit if i == 0]
        check(len(orbit) == 3 * len(keys) and keys, "equal copy counts")
        for k, m in product(keys, repeat=2):
            check(any(((k ^ m) >> (2*j)) & 3 == 0 for j in range(4)),
                  "common coordinate")
            check(sum(char[BETA][x]*char[k][x]*char[m][x] for x in MAIN) == 0,
                  "zero compression")
            pairs += 1
        blocks += 1
    return blocks, pairs


def trace_check(perms):
    # The column supports give four times the averaging operator.
    cols = {p: {((p[0]+1) % 3, p[1], y) for y in AUX} for p in SHEETS}
    for g in perms:
        for p in SHEETS:
            check({g[q] for q in cols[p]} == cols[g[p]], "parallel operator")

    def four_trace(perm):
        return sum(sign(BETA, p[1]) for p in SHEETS
                   if p[0] == 0 and p in cols[perm[p]])

    forward = perms[-1]
    backward = {q: p for p, q in forward.items()}
    check((four_trace(forward), four_trace(backward)) == (0, 4),
          "oriented trace coefficients")


def main():
    perms = [{p: g(p) for p in SHEETS} for g in generators()]
    graph_check(len(perms))
    action_check(perms)
    blocks, pairs = fourier_check(perms)
    trace_check(perms)
    print(f"PASS  {len(SHEETS)} sheets, {len(perms)} permutations, "
          f"{blocks} Fourier orbits, {pairs} ordered pairs, traces 0 and 1")


if __name__ == "__main__":
    main()
