"""Deterministic finite checks for the 0-Extension budget theorems.

Run with OMP_NUM_THREADS=1 python3 -IB -W error verify.py.
All computation uses integers and fractions. The small graphs exercise
identities in the proofs. The asymptotic existence arguments are analytic.
"""

from collections import Counter, deque
from fractions import Fraction as Q
from heapq import heappop, heappush
from itertools import combinations, permutations, product
from math import factorial

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def mean(values):
    values = tuple(values)
    assert values
    return sum(values, Q(0)) / len(values)


def constants():
    d, cap, C, H = 100, 200, 4096, 1000
    K, M = 2 * C + 32768, 4 * H + 10
    a = Q(1, 10_000 * d * K)
    q = 100 * (M + 3) / a
    assert q.denominator == 1
    q = int(q)
    B = a / (1_000_000 * d * q * K)
    # Rational majorants for the exponential and binomial estimates.
    # e^2.03 < 3^3, e^.099 < 3.
    assert pow(3, 3) * 300 * pow(Q(103, 100), 99) * 3 < (1 << 26)
    assert Q(101, 99) < Q(103, 100)
    assert 99 - Q(203, 100) - 26 >= 70
    assert 8 * cap < (1 << (C // 40))
    assert pow(Q(101, 100), 100) > 2
    assert 4 * d + 2 <= H
    assert cap <= 256 and Q(8, 2048) < Q(1, 100)
    assert Q(26, 100) + Q(32, 2048) < Q(3, 10)
    assert 8 * 64 * a < Q(9, 10) and d < (1 << 16)
    assert 1 <= C and 2048 + C + 1 < K
    assert H + 2 + Q(H + 2 * q, q - 1) <= M
    assert Q(H + 2, q - 1) < a / 8
    assert 11 * a * K * d < 1 and 5 * a + 11 * d * a / 2 < 1
    assert 2 + Q(2 * (d + 16), q) <= 4
    assert q * B <= a / d and q * (a - B) > M + 1
    assert (256 * K + 16) * B + a / 4 < a
    assert B / 2 < a < Q(1, 128)
    assert 6 * d + 1 < 48 * d and B / (48 * d) < Q(q, 128)
    assert Q(40, 3) - 5 >= 5
    assert 6 * (16 * 3 * 80 + 90) <= 24_000
    assert q == 16_437_248_000_000_000
    assert (a * q) // 16 >= a * q / 32 and q > 1024
    # Nonuniform child counts. Uniform over all edges would give the
    # wrong scalar bound for the indicator isolating the first layer.
    assert 4 * Q(q, 2 + (q - 2) * d) < Q(1, 2)
    print("PASS  rational constant bounds, q =", q)
    return q


def permutations_check():
    # Force a list of prescriptions by swaps, checking uniformity and
    # preservation of every edge disjoint from the prescribed vertices.
    n = 4
    count = 0
    for length in range(1, n + 1):
        for rows in combinations(range(n), length):
            for cols in permutations(range(n), length):
                law = Counter()
                for original in permutations(range(n)):
                    new = list(original)
                    for x, y in zip(rows, cols):
                        j = new.index(y)
                        new[x], new[j] = new[j], new[x]
                    assert all(new[x] == y for x, y in zip(rows, cols))
                    assert all(
                        new[x] == y
                        for x, y in enumerate(original)
                        if x not in rows and y not in cols
                    )
                    law[tuple(new)] += 1
                    count += 1
                assert len(law) == factorial(n - length)
                assert set(law.values()) == {factorial(n) // factorial(n - length)}
    assert count == 4992
    print("PASS  forced-permutation cases =", count)


def graph_dist(vertices, edges):
    adj = {x: [] for x in vertices}
    for x, y in edges:
        adj[x].append(y)
        adj[y].append(x)
    result = {}
    for x in vertices:
        dist = {x: 0}
        queue = deque([x])
        while queue:
            v = queue.popleft()
            for u in adj[v]:
                if u not in dist:
                    dist[u] = dist[v] + 1
                    queue.append(u)
        assert len(dist) == len(vertices)
        result[x] = dist
    return result


def lift(vertices, edges, q=4):
    # Size-two fibers, with two disjoint matchings on each inner segment.
    fibers = {v: (2 * v, 2 * v + 1) for v in vertices}
    position = {x: (v, v, 0) for v in vertices for x in fibers[v]}
    children = {}
    first = 2 * len(vertices)
    for h, edge in enumerate(edges):
        u, v = edge
        path = [fibers[u]]
        for j in range(1, q):
            path.append((first, first + 1))
            for x in path[-1]:
                position[x] = (u, v, j)
            first += 2
        path.append(fibers[v])
        segments = []
        for j, (left, right) in enumerate(zip(path, path[1:])):
            shifts = (0, 1) if 0 < j < q - 1 else ((h + j) % 2,)
            bundle = tuple(
                (left[k], right[k ^ shift]) for shift in shifts for k in range(2)
            )
            for side in (0, 1):
                assert Counter(e[side] for e in bundle) == Counter(
                    {x: len(shifts) for x in (left, right)[side]}
                )
            segments.append(bundle)
        children[edge] = segments
    fine = [e for path in children.values() for step in path for e in step]
    assert len({frozenset(e) for e in fine}) == len(fine)
    return list(range(first)), fine, fibers, children, position


def projections():
    vertices = list(range(4))
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    old = graph_dist(vertices, edges)
    q = 4
    pts, fine, fibers, paths, pos = lift(vertices, edges, q)
    dist = graph_dist(pts, fine)
    # The global discrete threshold has the same per-edge law as in the proof.
    rounded = [
        {x: (v if j > u else w) for x, (w, v, j) in pos.items()} for u in range(q)
    ]
    for x in pts:
        for y in pts:
            values = [old[draw[x]][draw[y]] for draw in rounded]
            assert sum(values) <= dist[x][y]
            assert dist[x][y] <= q * min(values) + 4 + 2 * q
            assert max(values) * q <= dist[x][y] + 2 * q
    for u in vertices:
        for v in vertices:
            for x, y in product(fibers[u], fibers[v]):
                assert q * old[u][v] <= dist[x][y] <= q * old[u][v] + 4
    for (u, v), path in paths.items():
        # All choices of matchings give couplings of the two uniform laws.
        for index in product(*(range(len(step) // 2) for step in path)):
            reached = list(fibers[u])
            for step, pick in zip(path, index):
                matching = dict(step[2 * pick : 2 * pick + 2])
                reached = [matching[x] for x in reached]
            assert set(reached) == set(fibers[v])
            assert all(dist[x][y] == q for x, y in zip(fibers[u], reached))
    print(
        "PASS  projected distances and lift couplings, ordered pairs =",
        len(pts) * len(pts),
    )


def bundle_checks():
    # K_{3,3} and all subsets, scalar maps, and binary edge markings.
    edges = list(product(range(3), range(3, 6)))
    for x in product(range(3), repeat=6):
        med = sorted(x)[2]
        assert sum(abs(y - med) for y in x) <= sum(abs(x[u] - x[v]) for u, v in edges)
    tested = 0
    for x in product((0, 1), repeat=6):
        if sum(x) > 3:
            continue
        boundary = {i for i, (u, v) in enumerate(edges) if x[u] != x[v]}
        assert len(boundary) >= sum(x)
        for marks in range(1 << len(edges)):
            if not all(marks & (1 << i) for i in boundary):
                continue
            expensive = bin(marks).count("1")
            assert sum(x) <= expensive
            assert sum(x[u] * x[v] for u, v in edges) <= 3 * expensive
            tested += 1
    print("PASS  expansion, median inequality and marked boundaries =", tested)


def scalar_cuts():
    # Exhaust all indicator functions on one two-fiber, four-segment lift.
    vertices, _, fibers, children, _ = lift([0, 1], [(0, 1)])
    path = children[0, 1]
    for bits in product((0, 1), repeat=len(vertices)):
        cuts = [mean(abs(bits[x] - bits[y]) for x, y in seg) for seg in path]
        p = mean(bits[x] for x in fibers[0] + fibers[1])
        variation = 2 * p * (1 - p)
        assert variation <= 4 * sum(cuts)
        assert abs(
            mean(bits[x] for x in fibers[0]) - mean(bits[x] for x in fibers[1])
        ) <= sum(cuts)
    print("PASS  single-step scalar cuts =", 1 << len(vertices))


def w_line(mu, nu):
    # On the integer line the common uniform quantile coupling is optimal.
    # Every threshold must carry the difference of the two prefix masses.
    return sum(abs(sum(mu[:j]) - sum(nu[:j])) for j in range(1, len(mu)))


def mix(laws):
    return tuple(mean(col) for col in zip(*laws))


def spread(mu):
    return min(sum(p * abs(x - z) for x, p in enumerate(mu)) for z in range(len(mu)))


def hierarchy():
    top = [(0, 2), (0, 3), (1, 2), (1, 3)]
    vertices, edges = list(range(4)), top
    steps = []
    for _ in range(3):
        vertices, edges, fibers, children, _ = lift(vertices, edges)
        steps.append((fibers, children))
    # Exact nonbinary distributions, induced by several deterministic maps.
    q = 4
    for mode in range(3):
        labels = [
            ((x * x + 3 * x + 7) // 5 % 4, x % 4, int(x < 12) * 3)[mode]
            for x in vertices
        ]
        laws = {x: tuple(Q(int(labels[x] == j)) for j in range(4)) for x in vertices}
        tests = list(product((0, 1), repeat=4))
        h = [(0, 1, 2, 3)] + tests
        energy = {
            e: tuple(Q(abs(t[labels[e[0]]] - t[labels[e[1]]])) for t in h)
            for e in edges
        }
        scale = 1
        for fibers, children in reversed(steps):
            laws = {x: mix([laws[y] for y in ys]) for x, ys in fibers.items()}
            next_energy = {}
            scale *= q
            for e, path in children.items():
                next_energy[e] = mix([mix([energy[c] for c in seg]) for seg in path])
                u, v = e
                mu, nu = laws[u], laws[v]
                law = mix([mu, nu])
                assert w_line(mu, nu) <= scale * next_energy[e][0]
                assert abs(spread(mu) - spread(nu)) <= w_line(mu, nu)
                assert spread(law) >= (spread(mu) + spread(nu)) / 2
                for j, t in enumerate(h):
                    var = sum(
                        law[x] * law[y] * abs(t[x] - t[y])
                        for x, y in product(range(4), repeat=2)
                    )
                    assert var <= 4 * scale * next_energy[e][j]
            energy = next_energy
        # Top vertex law from the independent corner experiment.
        ancestors = list(range(4))
        for fibers, _ in steps:
            ancestors = [y for x in ancestors for y in fibers[x]]
        assert mix(laws.values()) == tuple(
            mean(int(labels[x] == j) for x in ancestors) for j in range(4)
        )
        # Compute expected bottom cost again, now propagating weights forward.
        weight = {e: Q(1, 4) for e in top}
        for _, children in steps:
            weight = {
                c: weight[e] / (q * len(seg))
                for e, path in children.items()
                for seg in path
                for c in seg
            }
            assert sum(weight.values()) == 1
        assert mean(energy[e][0] for e in top) == sum(
            w * abs(labels[u] - labels[v]) for (u, v), w in weight.items()
        )
    print("PASS  three successive lifts, bottom edges =", len(edges))


def forests():
    # All simple graphs of order four and all nonnegative edge weights
    # from {0,1,2}. Use the exact worst density on each graph.
    edges = list(combinations(range(4), 2))
    sets = [set(S) for k in range(2, 5) for S in combinations(range(4), k)]
    count = 0
    for mask in range(1 << len(edges)):
        graph = [e for i, e in enumerate(edges) if mask & (1 << i)]
        density = max(
            [Q(1)]
            + [Q(sum(x in S and y in S for x, y in graph), len(S) - 1) for S in sets]
        )
        for weights in product(range(3), repeat=len(graph)):
            comp = list(range(4))
            gain = total = added = 0
            for j, (w, (u, v)) in enumerate(
                sorted(zip(weights, graph), reverse=True), 1
            ):
                total += w
                if comp[u] != comp[v]:
                    drop, keep = comp[v], comp[u]
                    comp = [keep if i == drop else i for i in comp]
                    added += 1
                    gain += w
                assert added * density >= j
            assert gain * density >= total
            count += 1
    print("PASS  weighted greedy forest cases =", count)


def partition_tails():
    # Here a*s = 1. A line metric with a tight part, separated inner
    # points and two outliers. Enumerate all empirical laws of size 12.
    points = (Q(0), Q(1, 4), Q(2), Q(5), Q(17), Q(35))
    n = len(points)
    distance = [[abs(x - y) for y in points] for x in points]
    count = 0
    for bars in combinations(range(12 + n - 1), n - 1):
        cuts = (-1,) + bars + (12 + n - 1,)
        mu = tuple(Q(y - x - 1, 12) for x, y in zip(cuts, cuts[1:]))
        costs = [sum(w * b for w, b in zip(mu, row)) for row in distance]
        m = min(costs)
        if not 1 <= m <= 4:
            continue
        h = distance[costs.index(m)]
        bad = [x for x in range(n) if h[x] > 16]
        var = sum(
            mu[x] * mu[y] * abs(h[x] - h[y]) for x, y in product(range(n), repeat=2)
        )
        err = var / 4
        assert sum(mu[x] for x in bad) <= err / 3
        assert sum(mu[x] * h[x] for x in bad) <= 6 * err
        # One allowed partition groups 0 with 1/4, then uses singletons.
        # Integrate the random threshold on [16,32] by its exact breakpoints.
        bounds = sorted(set([Q(16), Q(32)] + [z for z in h if 16 < z < 32]))
        expected_cut = Q(0)
        for low, high in zip(bounds, bounds[1:]):
            names = [max(1, x) if h[x] <= low else -1 for x in range(n)]
            masses = Counter()
            for label, w in zip(names, mu):
                masses[label] += w
            expected_cut += (
                (high - low) / 16 * (1 - sum(x * x for x in masses.values()))
            )
        pair = sum(p * w for p, w in zip(mu, costs))
        assert m <= pair <= Q(1, 4) + 32 * expected_cut + 16 * err
        count += 1
    assert count == 1179
    print("PASS  intermediate-spread laws with threshold and tail bounds =", count)


def stopping():
    # A binary tree with eight leaves, all ternary bottom energies.
    # Stop for expense or an earlier independent flag, with expense priority.
    B = Q(5, 4)
    count = 0
    for leaves in product((0, 1, 3), repeat=8):
        root = mean(leaves)
        for flags in (set(), {3, 4, 10}, {5, 13, 14}):
            active = [(1, leaves)]
            paid = Q(0)
            exposed = Q(0)
            while active:
                v, subtree = active.pop()
                m = len(subtree)
                if mean(subtree) > B:
                    paid += Q(m, 8)
                elif m > 1 and v not in flags:
                    for j in range(2):
                        child = subtree[j * m // 2 : (j + 1) * m // 2]
                        exposed += Q(m, 16) * int(mean(child) > B)
                        active.append((2 * v + j, child))
            assert paid * B <= root
            assert exposed == (0 if root > B else paid)
            count += 1
    print("PASS  first-expense calculations =", count)


def local_rule():
    # Integrate the unnormalized measure du/u exactly after upper
    # bounding image distance by 3u. Include tied eligibility radii.
    choices = list(product(range(2, 6), repeat=2))
    choices = [e for e in choices if abs(e[0] - e[1]) <= 1]
    count = 0
    for pairs in product(choices, repeat=3):
        for x in (0, 1):
            if min(t[x] for t in pairs) > 2:
                break
        else:
            probs = []
            for u in range(2, 6):
                split = 0
                for perm in permutations(range(3)):
                    a, b = (next(i for i in perm if pairs[i][j] <= u) for j in (0, 1))
                    first = next(i for i in perm if min(pairs[i]) <= u)
                    # Only the first in the union of the two eligible sets
                    # pays for a split. A winner at one endpoint can change.
                    exclusive = (pairs[first][0] <= u) != (pairs[first][1] <= u)
                    assert exclusive == (a != b)
                    split += exclusive
                probs.append(Q(split, 6))
            ranks = sorted(pairs, key=min)
            assert sum(probs) <= sum(
                Q(abs(a - b), i + 1) for i, (a, b) in enumerate(ranks)
            )
            count += 1
    # Terminal-side regime. Each mark within 4A of v lies in the
    # intrinsic remainder ball of radius 6A about a nearest mark.
    path = list(range(61))
    edges = [(x, x + 1) for x in path[:-1]] + [(30, 61), (61, 62)]
    full = graph_dist(path + [61, 62], edges)
    rest = graph_dist(path, edges[:-2])
    tests = 0
    for t in path:
        for v in path:
            if full[t][62] <= 18 or full[t][v] > 2:
                continue
            for y in path:
                if full[v][y] <= 4:
                    assert rest[t][y] <= 6
                    tests += 1
    assert (count, tests) == (319, 1128)
    print("PASS  union winner integrals =", count, "and protected distances =", tests)


def union_example():
    """Check the complete split integral on [2,4] for a close pair."""
    points = (Q(0), Q(1, 8))
    marks = (Q(-1), Q(17, 8), Q(25, 8))
    profiles = [tuple(abs(x - t) for t in marks) for x in points]
    cuts = sorted({Q(2), Q(4)} | {d for row in profiles for d in row if 2 < d < 4})
    integral = Q(0)
    support = Q(0)
    for lo, hi in zip(cuts, cuts[1:]):
        winners = Counter()
        for order in permutations(range(3)):
            pair = [next(i for i in order if row[i] <= lo) for row in profiles]
            if pair[0] != pair[1]:
                first = next(i for i in order if any(row[i] <= lo for row in profiles))
                assert sum(row[first] <= lo for row in profiles) == 1
                winners[first] += 1
        if winners:
            support += hi - lo
        integral += (hi - lo) * sum(winners.values()) / 6
    # Integrate split probability in du, after cancelling the radius
    # in the distance majorant against the log-uniform density.
    assert integral == Q(5, 48) and support == Q(1, 4)
    print("PASS  two disjoint split intervals, integrated probability =", integral)


def host_trials():
    """Use pendant input points over a line host. All distances are ticks."""
    A = 8
    marks = tuple(range(0, 601, 16))
    paths = ((201, 230), (222, 249), (394, 394))
    removed = {x for l, r in paths for x in range(l, r + 1)}
    to_paths = {t: min(abs(t - y) for y in removed) for t in marks}
    # A new point connects by a private stem at its integer position.
    # Short pairs use adjacent positions with short, disjoint stems.
    pts = [(x, h) for x in range(1, 600, 3) for h in (1, 2, 3, 5, 8, 11, 14)]
    rows = []
    for x, h in pts:
        ds = {t: h + abs(x - t) for t in marks}
        t0 = min(marks, key=ds.get)
        if not A <= ds[t0] < 2 * A:
            continue
        z = min(ds[t] + to_paths[t] for t in marks)
        rows.append((x, h, ds, t0, z))

    def clipped(v, lo, hi):
        return max(lo, min(hi, v))

    # Each path is geodesic. Greedy spacing along it gives a maximal net.
    net = [tuple(range(l, r + 1, A + 1)) for l, r in paths]
    generators = [
        (y, min(marks, key=lambda t: abs(y - t))) for group in net for y in group
    ]
    assert all(abs(y - t) <= 24 * A for y, t in generators)
    near = far = tested = one_sided = 0
    for x, h, ds, t0, z in rows:
        if z <= 21 * A:
            near += 1
            assert min(ds[t] for _, t in generators) <= 66 * A
            for y, t in generators:
                if ds[t] <= (66 * 2 + 2) * A:
                    assert abs(y - t0) <= (66 * 2 + 28) * A
        if z > 20 * A:
            far += 1
            assert to_paths[t0] > 18 * A
            for t in marks:
                if ds[t] <= 4 * A:
                    assert abs(t - t0) <= 6 * A
                    assert removed.isdisjoint(range(min(t, t0), max(t, t0) + 1))

    # Every open interval between integer breakpoints has constant
    # classifications and success indicators. Use its left endpoint.
    for (x, h, dx, t0, zx), (y, j, dy, _, zy) in combinations(rows, 2):
        b = abs(x - y) + h + j
        if b >= A:
            continue
        assert abs(zx - zy) <= b
        changes = sum((zx <= v) != (zy <= v) for v in range(20 * A, 21 * A))
        assert (
            changes
            == abs(clipped(zx, 20 * A, 21 * A) - clipped(zy, 20 * A, 21 * A))
            <= b
        )
        if min(zx, zy) <= 20 * A:
            continue
        assert dx[t0] < 3 * A and dy[t0] < 3 * A
        for shift in (0, 7, 19, 35):
            part = {
                t: (sum(t > r for _, r in paths), (t + shift) // 48)
                if t not in removed
                else (-1, t)
                for t in marks
            }
            outside = [t for t in marks if part[t] != part[t0]]
            limits = [min(d[t] for t in outside) for d in (dx, dy)]
            assert abs(limits[0] - limits[1]) <= b
            mismatch = 0
            for u in range(3 * A, 4 * A):
                seen = [{part[t] for t in marks if d[t] <= u} for d in (dx, dy)]
                success = [len(names) == 1 for names in seen]
                assert success == [u < r for r in limits]
                if all(success):
                    assert seen[0] == seen[1]
                mismatch += success[0] != success[1]
            lower, upper = [clipped(v, 3 * A, 4 * A) for v in limits]
            assert mismatch == abs(lower - upper) <= b
            tested += 1
            one_sided += int(mismatch > 0)
    assert min(near, far) > 0 and (tested, one_sided) == (192, 96)
    print(
        "PASS  off-host trial pairs and partitions =",
        tested,
        "with positive one-sided probability =",
        one_sided,
    )


def ceilings_and_budgets(q):
    # Auxiliary finite check of the literal block size ceil(4 log_2 M).
    # Integer powers avoid rounding the logarithm before multiplication.
    blocks = 0
    for M in range(1024, 65537, 127):
        size = (pow(M, 4) - 1).bit_length()
        assert (1 << (size - 1)) < pow(M, 4) <= (1 << size)
        assert M * M < pow(3, size) and M // (16 * size) >= 1
        assert Q(1, M // 2) + Q(M * M, 1000 * (M // 2) * (M // 2)) < Q(1, 100)
        blocks += 1
    assert blocks == 508

    def height(L):
        steps, power = 1, 1
        while power < L:
            power *= q
            steps += 1
        return steps

    # Represent the envelope by (binary exponent, odd factor), avoiding
    # materialization of even one fiber at the asymptotic cutoff.
    def envelope(L):
        t = height(L)
        return 1 + (t + 1) * L, pow(1 + 100 * q, t)

    for j in range(1, 11):
        L = pow(q, j)
        assert [height(i) for i in (L - 1, L, L + 1)] == [j + 1, j + 1, j + 2]
        prev, mid, nxt = map(envelope, (L - 1, L, L + 1))
        assert prev[0] < mid[0] < nxt[0] and prev[1] == mid[1] < nxt[1]
        assert nxt[0] + nxt[1].bit_length() <= 3 * mid[0]
    tests = 0
    cap = (None, 0, 1, 2, 3, 100, 101, 102, 201, 202, 203, 10000)
    for k, g, p in product((2, 3, 101, 997, 100000), cap, cap):
        bounds = [k]
        raw = [k]
        for value, divisor in ((g, 101), (p, 2)):
            if value is not None:
                raw.append(value)
                bounds.append(value // divisor)
        b, m = min(bounds), min(raw)
        assert m // 101 <= b <= m and b <= k
        assert g is None or 101 * b <= g
        assert p is None or 2 * b <= p
        tests += 1
    print("PASS  budget combinations =", tests, "and block ceilings =", blocks)


def padding_grid():
    """Test leaf retraction for a finite denominator-six grid of laws."""
    # A three-mark unit path with two new unit leaves at the middle mark.
    old = range(3)
    marks = range(5)
    retract = (0, 1, 2, 1, 1)
    edges = [(1, v) for v in (0, 2, 3, 4)]
    dist = graph_dist(marks, edges)
    assert all(
        dist[retract[x]][retract[y]] <= dist[x][y] for x, y in product(marks, repeat=2)
    )
    assert all(dist[x][y] == abs(x - y) for x, y in product(old, repeat=2))
    # On a unit star each spoke transports exactly its leaf imbalance:
    # match common mass in place, then send excess directly to deficits.
    laws = [x for x in product(range(7), repeat=5) if sum(x) == 6]

    def push(law):
        return tuple(sum(w for i, w in enumerate(law) if retract[i] == j) for j in old)

    def star_cost(mu, nu):
        return sum(abs(a - b) for i, (a, b) in enumerate(zip(mu, nu)) if i != 1)

    projected = [push(law) for law in laws]
    assert all(sum(mu) == 6 for mu in projected)
    for i, j in combinations(range(len(laws)), 2):
        assert star_cost(projected[i], projected[j]) <= star_cost(laws[i], laws[j])
    assert len(laws) == 210
    print("PASS  leaf retraction on denominator-six grid, laws =", len(laws))


class Components:
    """Small disjoint-set structure for flags, graph vertices, or faces."""

    def __init__(self, items):
        self.parent = {x: x for x in items}
        self.count = len(self.parent)

    def find(self, x):
        while x != self.parent[x]:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def join(self, x, y):
        a, b = self.find(x), self.find(y)
        if a == b:
            return False
        self.parent[a] = b
        self.count -= 1
        return True


def ribbon_faces(rotation, twisted, vertices, edges):
    """Trace boundary circles in the signed rotation restricted to a subgraph."""
    # Each incident strip end has two flags, in local cyclic order.
    flags = Components((e, v, j) for e in edges for v in e for j in (0, 1))
    isolated = 0
    for v in vertices:
        cycle = [e for e in rotation[v] if e in edges]
        if not cycle:
            isolated += 1
            continue
        for i, e in enumerate(cycle):
            flags.join((cycle[i - 1], v, 1), (e, v, 0))
    for e in edges:
        x, y = e
        for j in (0, 1):
            flags.join((e, x, j), (e, y, j if e in twisted else 1 - j))
    dual = {e: tuple(flags.find((e, e[0], j)) for j in (0, 1)) for e in edges}
    return flags.count + isolated, dual


def shortest_tree(vertices, edges, root):
    # Small positive lengths, with ties. Store edges as ordered tuples.
    lengths = {e: 1 + (e[0] * 7 + e[1] * 13) % 5 for e in edges}
    adj = {v: [] for v in vertices}
    for x, y in edges:
        adj[x].append(y)
        adj[y].append(x)
    dist = {root: 0}
    parent = {}
    heap = [(0, root)]
    while heap:
        dv, v = heappop(heap)
        if dv != dist[v]:
            continue
        for w in adj[v]:
            a = dv + lengths[tuple(sorted((v, w)))]
            if w not in dist or a < dist[w]:
                parent[w] = v
                dist[w] = a
                heappush(heap, (a, w))
    assert set(dist) == vertices
    assert all(abs(dist[u] - dist[v]) <= lengths[u, v] for u, v in edges)
    assert all(
        dist[u] == dist[v] + lengths[tuple(sorted((u, v)))] for u, v in parent.items()
    )
    return parent


def surface_examples():
    """Enumerate signed rotations of two graphs with a pendant path."""
    total = odd = pruned = nonempty = planar = 0
    for size, base in [
        (4, list(combinations(range(4), 2))),
        (6, list(product(range(3), range(3, 6)))),
    ]:
        edges = set(base + [(0, size), (size, size + 1)])
        vertices = set(range(size + 2))
        parent = shortest_tree(vertices, edges, 0)
        tree = {tuple(sorted((v, p))) for v, p in parent.items()}
        assert len(tree) == len(vertices) - 1
        other = sorted(edges - tree)
        # Fix one incidence at each vertex to remove cyclic shifts.
        # Use untwisted tree strips, and both signs on every other strip.
        choices = []
        for v in sorted(vertices):
            incident = sorted(e for e in edges if v in e)
            choices.append([(incident[0],) + p for p in permutations(incident[1:])])
        for rotation in product(*choices):
            for mask in range(1 << len(other)):
                twisted = {e for j, e in enumerate(other) if (mask >> j) & 1}
                faces, dual = ribbon_faces(rotation, twisted, vertices, edges)
                genus = 2 - len(vertices) + len(edges) - faces
                assert 0 <= genus <= len(edges)
                if size == 6:
                    assert genus > 0
                dual_parts = Components(f for pair in dual.values() for f in pair)
                assert dual_parts.count == faces
                cotree = {e for e in other if dual_parts.join(*dual[e])}
                assert dual_parts.count == 1 and len(cotree) == faces - 1
                extra = edges - tree - cotree
                assert len(extra) == genus
                assert ribbon_faces(rotation, twisted, vertices, tree | extra)[0] == 1
                endpoints = {x for e in extra for x in e}
                assert len(endpoints) <= 2 * genus
                paths = set()
                kept = set(extra)
                for x in endpoints:
                    paths.add(x)
                    while x != 0:
                        p = parent[x]
                        kept.add(tuple(sorted((x, p))))
                        x = p
                        paths.add(x)
                if extra:
                    assert paths.isdisjoint({size, size + 1})
                    assert ribbon_faces(rotation, twisted, paths, kept)[0] == 1
                    pruned += int(len(kept) < len(tree | extra))
                remaining = vertices - paths
                rest = {e for e in edges if paths.isdisjoint(e)}
                circles, _ = ribbon_faces(rotation, twisted, remaining, rest)
                parts = Components(remaining)
                for u, v in rest:
                    parts.join(u, v)
                # Euler characteristic after capping every remaining component.
                assert len(remaining) - len(rest) + circles == 2 * parts.count
                total += 1
                odd += genus % 2
                planar += int(genus == 0)
                nonempty += int(genus > 0 and bool(rest))
    assert min(odd, planar, pruned, nonempty) > 0 and total == 3456
    print(
        "PASS  signed rotations =",
        total,
        "including odd Euler genus =",
        odd,
        "and pruned positive-genus cases =",
        pruned,
    )


def planar_drift():
    """Bound the integrated one-step drift on grids and on a long path."""
    # Unit edges have length ln(2)/lambda. The cutoff in these ticks is
    # in (115,116). Bound ln(2) by the first four terms of the series
    # for 2 atanh(1/3), bounding the omitted terms by a geometric sum.
    lower = sum(Q(2, (2 * j + 1) * pow(3, 2 * j + 1)) for j in range(4))
    upper = lower + Q(2, 9 * pow(3, 9)) * Q(9, 8)
    assert 115 * upper < 80 < 116 * lower

    def decay(t):
        return Q(1, 1 << t)

    def from_sources(sources, allowed, adj):
        ds = {s: 0 for s in sources if s in allowed}
        queue = deque(ds)
        while queue:
            v = queue.popleft()
            for u in adj[v]:
                if u in allowed and u not in ds:
                    ds[u] = ds[v] + 1
                    queue.append(u)
        return ds

    def potential(x, live, regions, adj):
        ds = from_sources([x], live, adj)
        if not ds:
            return Q(40)
        weights = []
        for region in regions:
            steps = [ds[v] + 1 for v in ds if not adj[v].isdisjoint(region)]
            if steps:
                weights.append(decay(min(steps)))
        return sum(weights, Q(0))

    count = long_cases = 0
    for height, width in ((5, 7), (3, 10), (1, 120)):
        vertices = set(product(range(height), range(width)))
        adj = {v: set() for v in vertices}
        for i, j in vertices:
            adj[i, j] = vertices.intersection(
                {(i + 1, j), (i - 1, j), (i, j - 1), (i, j + 1)}
            )
        # Regard the first column and top row as adjacent previous regions.
        # For the path, also start with the entire graph uncarved.
        left = {(i, 0) for i in range(height)}
        top = {(0, j) for j in range(1, width)}
        for old in [[], [left], [top, left]] if height > 1 else [[]]:
            live = vertices.difference(*old)
            for root in [min(live), max(live)]:
                # Route monotonically to the nearest point of contact
                # with each old region. These row/column paths are shortest.
                skeleton = {root}
                if left in old:
                    skeleton.update((root[0], j) for j in range(1, root[1] + 1))
                if top in old:
                    skeleton.update((i, root[1]) for i in range(1, root[0] + 1))
                h = from_sources(skeleton, live, adj)
                assert set(h) == live
                regions = [
                    {v for v, d in h.items() if d <= i}
                    for i in range(min(max(h.values()), 115) + 1)
                ]
                for x in sorted(live):
                    initial = potential(x, live, old, adj)
                    changes = []
                    for reg in regions:
                        after = potential(x, live - reg, old + [reg], adj)
                        changes.append(after - initial)
                    # After clearing Z the integral is affine in exp(-80).
                    # Values at both bounding endpoints suffice.
                    full = sum(
                        (decay(i) - decay(i + 1)) * c
                        for i, c in enumerate(changes[:-1])
                    )
                    for tail in (decay(116), decay(115)):
                        final_mass = decay(len(changes) - 1) - tail
                        assert full + final_mass * changes[-1] >= 5 * decay(h[x])
                    long_cases += int(h[x] > 115)
                    count += 1
    assert long_cases > 0
    print(
        "PASS  integrated planar potential bounds =",
        count,
        "including beyond-cutoff cases =",
        long_cases,
    )


def main():
    q = constants()
    ceilings_and_budgets(q)
    local_rule()
    union_example()
    host_trials()
    surface_examples()
    planar_drift()
    padding_grid()
    permutations_check()
    projections()
    forests()
    bundle_checks()
    scalar_cuts()
    hierarchy()
    partition_tails()
    stopping()
    print("All exact finite checks passed. Asymptotic arguments are analytic.")


if __name__ == "__main__":
    main()
