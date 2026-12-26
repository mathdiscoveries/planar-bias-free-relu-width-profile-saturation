"""Exact sector counts of the networks in the paper.

Every count uses rational arithmetic. The proofs in the paper do not use them.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod
import random

from ouropen_emit import Emitter


def relu(vector):
    return [max(Q(0), x) for x in vector]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def apply(matrix, vector):
    return [dot(row, vector) for row in matrix]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def rays(t):
    """The rays on which the first layer breaks, in cyclic order."""
    half = [(Q(1), Q(x)) for x in t]
    return half + [(-a, -b) for a, b in half]


def first(t, s, z):
    return relu([e * (z[1] - x * z[0]) for x, e in zip(t, s)])


def sectors(t, s, matrices, c):
    """Number of maximal arcs on which the network is one linear form."""
    points = rays(t)
    values = [first(t, s, z) for z in points]
    for matrix in matrices:
        new, out = [], []
        for i, (p, x) in enumerate(zip(points, values)):
            j = (i + 1) % len(points)
            q, y = points[j], values[j]
            left, right = apply(matrix, x), apply(matrix, y)
            cuts = {a / (a - b) for a, b in zip(left, right) if a * b < 0}
            for r in [Q(0)] + sorted(cuts):
                new.append(tuple((1 - r) * a + r * b for a, b in zip(p, q)))
                out.append(relu([(1 - r) * a + r * b
                                 for a, b in zip(left, right)]))
        points, values = new, out
    f = [dot(c, h) for h in values]
    count, n = 0, len(points)
    for i in range(n):
        p, a, b = points[i - 1], points[i], points[(i + 1) % n]
        # f is linear across a exactly if this three-term relation holds
        count += (det(p, b) * f[i]
                  != det(a, b) * f[i - 1] + det(p, a) * f[(i + 1) % n])
    return max(count, 1)


def even_gaps(s):
    """Number of even cyclic gaps between marks."""
    n = len(s)
    ext = list(s) + [-s[0]]
    marks = [i for i in range(n) if ext[i] != ext[i + 1]]
    gaps = [(marks[(k + 1) % len(marks)] - marks[k]) % n or n
            for k in range(len(marks))]
    return sum(g % 2 == 0 for g in gaps)


def margin(v, vectors):
    return min(abs(dot(v, h)) / dot([abs(x) for x in v], h) for h in vectors)


def rows(v, pairs):
    """Rows a*v + b*|v| for the given pairs (a, b)."""
    return [[a * x + b * abs(x) for x in v] for a, b in pairs]


def hinge(m):
    knots = [k - 1 if k <= 4 else 2 * k - 5 for k in range(1, m + 1)]
    jumps = [-3, 4, -4, 3] + [2 * (-1) ** k for k in range(5, m + 1)]
    signs = [-1 if k in (3, 4) else 1 for k in range(1, m + 1)]
    return knots, jumps[:m], signs


def wide(m, v, xi, target=None):
    """Center matrix of width m >= 4, its output vector and margin."""
    target = target or [Q((-1) ** k) for k in range(1, m + 1)]
    gain = 2 * m / xi
    knots, jumps, signs = hinge(m)
    pairs = [(abs(d) / abs(u) * e * gain, -abs(d) / abs(u) * e * b)
             for b, d, e, u in zip(knots, jumps, signs, target)]
    return rows(v, pairs), target, Q(1, 4 * m * m)


def last(m, v, xi):
    """Center matrix of a last layer of width m >= 2."""
    gain = 2 * m / xi
    pairs = [(gain, Q(1 - k)) for k in range(1, m)] + [(-gain, Q(m - 1))]
    return rows(v, pairs)


def two(v, xi):
    b = xi / 2
    return rows(v, [(Q(1), b), (Q(-1), b)]), [Q(1), Q(-1)], Q(1)


def three(v, xi):
    b = xi / 5
    return (rows(v, [(Q(-1), Q(0)), (Q(1), b), (Q(3), -3 * b)]),
            [Q(-1), Q(1), Q(-1)], Q(1, 4))


def network(widths, v, xi):
    """Center matrices and readout for the widths after the first."""
    matrices = []
    for k, m in enumerate(widths):
        if m == 1:
            matrices.append([list(v)])
            for a, b in zip(widths[k:], widths[k + 1:]):
                matrices.append([[Q(1)] * a for _ in range(b)])
            break
        if k == len(widths) - 1:
            matrices.append(last(m, v, xi))
        else:
            step = {2: two, 3: three}.get(m)
            matrix, v, xi = step(v, xi) if step else wide(m, v, xi)
            matrices.append(matrix)
    return matrices, [Q(1)] * widths[-1]


def full(widths):
    return 2 * widths[0] * prod(m + 1 for m in widths[1:])


def largest(widths):
    """Largest count for at most one narrow layer."""
    n, rest = widths[0], widths[1:]
    for k, m in enumerate(rest):
        before = prod(x + 1 for x in rest[:k])
        after = prod(x + 1 for x in rest[k + 1:])
        end = k == len(rest) - 1
        if m == 1:
            return 3 * n * before
        if m == 2 and not end:
            return 2 * n * before * (2 + after)
        if m == 3 and not end:
            return 4 * n * before * (1 + after)
    return full(widths)


def marks_of(s):
    ext = list(s) + [-s[0]]
    return [i for i in range(len(s)) if ext[i] != ext[i + 1]]


def alternating_vector(t, s):
    """An alternating vector, built as in the proof (even n, E(s) >= 3)."""
    n = len(t)
    r = rays(t)
    r += r
    gap = [det(r[k], r[k + 1]) for k in range(n)]
    marks = marks_of(s)
    omega = [Q((-1) ** k * s[k]) for k in range(n)]
    g = []
    for j in range(n):
        x = [Q(0), Q(0)]
        if j in marks:
            x = [omega[j] * a / gap[j] for a in r[j + 1]]
        if j and j - 1 in marks:
            x = [a + omega[j] * b / gap[j - 1] for a, b in zip(x, r[j - 1])]
        if j == 0 and n - 1 in marks:
            x = [a + omega[n - 1] * b / gap[n - 1]
                 for a, b in zip(x, r[n - 1])]
        g.append(x)
    ends = [b for i, b in enumerate(marks)
            if ((b - marks[i - 1]) % n or n) % 2 == 0][:3]
    rest = [-sum(g[j][i] for j in range(n) if j not in ends)
            for i in range(2)]
    a, b, c = (g[k] for k in ends)
    d = det(a, c)
    beta = [Q(1)] * n
    size = Q(1)
    while True:
        want = [x - size * y for x, y in zip(rest, b)]
        one, two_ = det(want, c) / d, det(a, want) / d
        if one > 0 and two_ > 0:
            break
        size *= 2
    for k, x in zip(ends, (one, size, two_)):
        beta[k] = x
    beta.append(beta[0])
    p = [[(beta[k] * r[k + 1][i] + beta[k + 1] * r[k][i]) / gap[k]
          for i in range(2)] for k in range(n)]
    before = [-x for x in p[-1]]
    v = []
    for k in range(n):
        jump = ((-1) ** k * det(r[k + 1], p[k])
                + (-1) ** k * det(r[k + 1], before))
        v.append(jump / (2 * gap[k]))
        before = p[k]
    return v


def obstruction(t, s):
    """Weights w >= 0, not all 0, with sum w_k (-1)^k h_1(r_k) = 0."""
    n = len(t)
    r = rays(t)
    w = [Q(0)] * (2 * n)
    if n % 2:
        d = det(r[0], r[2])
        for k, x in ((0, det(r[1], r[2]) / d), (1, Q(1)),
                     (2, det(r[0], r[1]) / d)):
            w[k] += x
            w[k + n] += x
        return w
    marks = marks_of(s)
    m = len(marks)
    start = next(i for i in range(m)
                 if ((marks[i] - marks[i - 1]) % n or n) % 2 == 0)
    ks = [marks[(start + i) % m] + (n if start + i >= m else 0)
          for i in range(m)]
    r += r
    q = ks[0]
    pairs = [(k, det(r[q], r[k + 1]) / det(r[k], r[k + 1])) for k in ks]
    pairs += [(k + 1, det(r[q], r[k]) / det(r[k], r[k + 1])) for k in ks]
    for k, x in pairs:
        w[k % (2 * n)] += x
        w[(k + n) % (2 * n)] += x
    sign = (-1) ** q * s[q % n] * (1 if q < n else -1)
    w[q % (2 * n)] -= sign * (-1) ** q
    w[(q + n) % (2 * n)] += sign * (-1) ** q
    return w


def first_layers(top):
    """Check the criterion for all signs with 3 <= n <= top."""
    good = 0
    for n in range(3, top + 1):
        t = [Q(k) for k in range(n)]
        for s in product((1, -1), repeat=n):
            values = [first(t, s, z) for z in rays(t)]
            if n % 2 == 0 and even_gaps(s) >= 3:
                v = alternating_vector(t, s)
                line = [(-1) ** k * dot(v, h) for k, h in enumerate(values)]
                assert min(line) > 0, (s, line)
                good += 1
            else:
                w = obstruction(t, s)
                assert min(w) >= 0 and max(w) > 0, (s, w)
                # alternation around the circle, starting at the first ray
                assert all(sum((-1) ** k * x * h[i]
                               for k, (x, h) in enumerate(zip(w, values)))
                           == 0 for i in range(n)), (s, w)
    return good


def shake(matrices, c, size, rng):
    """Independent perturbations smaller than the given size."""
    def move(x):
        return x + size * Q(rng.randint(-999, 999), 1000)
    return [[[move(x) for x in row] for row in m] for m in matrices], [
        move(x) for x in c]


SLOPES = [Q(k) for k in range(6)]
SIGNS = [1, 1, -1, -1, 1, 1]
VECTOR = [Q(x) for x in (-32, 46, -19, 22, -28, 20)]


def pair():
    """A network with widths (6,3,3,2) beyond the iterated construction."""
    gain = Q(6 * 93)
    second = rows(VECTOR, [(gain, Q(0)), (gain, Q(-1)), (-gain, Q(2))])
    third = [[Q(x, 100) for x in row] for row in
             ([-66, 102, 84], [-216, 622, 104], [-266, 702, 184])]
    fourth = rows([Q(1), Q(1), Q(-1)], [(Q(1), Q(1, 500)),
                                        (Q(-1), Q(1, 500))])
    return sectors(SLOPES, SIGNS, [second, third, fourth], [Q(1), Q(1)])


if __name__ == '__main__':
    out = Emitter()
    rng = random.Random(7)
    values = [dot(VECTOR, first(SLOPES, SIGNS, z)) for z in rays(SLOPES)]
    out.check('values of the example',
              values == [28, -7, 4, -4, 10, -4, 34, -4, 4, -7, 4, -13])
    out.check('gaps of the example', even_gaps(SIGNS) == 3)
    out.check('alternating signs have one even gap',
              even_gaps([1, -1, 1, -1, 1, -1]) == 1)
    out.check('criterion for all signs up to eight neurons',
              first_layers(8) == 4 + 48)
    xi = margin(VECTOR, [first(SLOPES, SIGNS, z) for z in rays(SLOPES)])

    def count(*rest):
        return sectors(SLOPES, SIGNS, *network(list(rest), VECTOR, xi))

    out.check('one narrow layer and wide layers', all(
        count(*w) == largest((6,) + w) for w in (
            (2,), (3,), (5, 3), (1,), (4, 1, 5), (2, 2), (2, 5, 3),
            (4, 2, 3), (4, 3, 2), (3, 4, 2), (3, 5, 2), (5, 4, 2))))
    wide_center = network([4, 2], VECTOR, xi)
    least = min(abs(x) for x in VECTOR)
    radius = min(least / 16, Q(1, 8))
    out.check('perturbations keep the count', all(
        sectors(SLOPES, SIGNS, *shake(*wide_center, radius, rng)) == 180
        for _ in range(10)))
    tied = Q(1, 4 * 36)
    matrix = wide(6, VECTOR, min(xi, tied), VECTOR)[0]
    out.check('one matrix at two depths', all(
        sectors(SLOPES, SIGNS, [matrix] * k, VECTOR) == 12 * 7 ** k
        for k in (1, 2)))
    out.emit('wide', str(count(4, 2)))
    out.emit('three', str(count(3, 2)))
    out.emit('threebound', str(full((6, 3, 2))))
    for n in (1, 2, 3, 4):
        found = count(n, 4, 2)
        out.check(f'table row {n}', found == largest((6, n, 4, 2)))
        out.emit(f'n{n}', str(found))
        out.emit(f'b{n}', str(full((6, n, 4, 2))))
    out.emit('iterated', str(count(3, 3, 2)))
    out.emit('pair', str(pair()))
    out.emit('pairbound', str(4 * 6 * (1 + 4 * 3)))
    out.save()
