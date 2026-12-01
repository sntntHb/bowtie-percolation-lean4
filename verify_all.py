#!/usr/bin/env python3
"""Independent pure-stdlib verifier for ORB-PHYS-57 (inhomogeneous bow-tie
bond percolation critical manifold, negative-parameter balancing, torus
duality, asymmetric/row-varying extensions, scrambled counter-arrangements,
and adversarial self-tests).
"""

from fractions import Fraction
import itertools
import math
import random
import sys


def bowtie_B(p, r, s, t, u):
    return (
        1 - u - p*r - p*s - r*s - p*t - r*t - s*t
        + p*r*s + p*r*t + p*s*t + r*s*t + p*r*u + s*t*u - p*r*s*t*u
    )


def checkerboard_C(p, r, s, t):
    return 1 - p*r - p*s - r*s - p*t - r*t - s*t + p*r*s + p*r*t + p*s*t + r*s*t


def tri_crit(a, b, c):
    return a*b*c - a - b - c + 1


# ---------------------------------------------------------------------------
# 1. Exact algebraic identities, monotonicity, supercritical exclusion
# ---------------------------------------------------------------------------
def test_algebra_and_domain():
    n = 0
    rng = random.Random(2026)
    for _ in range(50):
        p = Fraction(rng.randint(0, 10), 10)
        r = Fraction(rng.randint(0, 10), 10)
        s = Fraction(rng.randint(0, 10), 10)
        t = Fraction(rng.randint(0, 10), 10)
        u = Fraction(rng.randint(0, 10), 10)

        B = bowtie_B(p, r, s, t, u)
        # Factorization identity
        B_fac = (1 - p*r)*(1 - s*t)*(1 - u) - (p + r - p*r)*(s + t - s*t)
        assert B == B_fac, (B, B_fac)
        # Checkerboard decomposition
        B_chk = checkerboard_C(p, r, s, t) - u*(1 - p*r)*(1 - s*t)
        assert B == B_chk
        # Cleared-denominator balancing identity
        n1, d1 = 1 - p - r, 1 - p*r
        n2, d2 = 1 - s - t, 1 - s*t
        assert d1*d2*u - (n1*d2 + d1*n2 - n1*n2) == -B
        assert (d1 - n1)*(d2 - n2) - d1*d2*(1 - u) == -B

        # Symmetries
        assert bowtie_B(r, p, s, t, u) == B
        assert bowtie_B(p, r, t, s, u) == B
        assert bowtie_B(s, t, p, r, u) == B
        for perm in itertools.permutations([p, r, s, t]):
            assert checkerboard_C(*perm) == checkerboard_C(p, r, s, t)

        # Boundary reductions
        assert bowtie_B(p, r, s, t, Fraction(0)) == checkerboard_C(p, r, s, t)
        qV = u + r - u*r
        assert bowtie_B(Fraction(1), r, s, t, u) == tri_crit(qV, s, t)
        assert bowtie_B(Fraction(0), r, Fraction(0), t, u) == 1 - u - r*t
        assert bowtie_B(Fraction(0), r, s, t, Fraction(0)) == 1 - r*s - r*t - s*t + r*s*t
        assert bowtie_B(p, r, Fraction(0), Fraction(0), u) == (u - 1)*(p*r - 1)

        # Supercritical exclusion: p+r > 1 and s+t > 1 => B < 0
        if p + r > 1 and s + t > 1:
            assert B < 0
        if p + r >= 1 and s + t >= 1:
            assert B <= 0

        # Non-positive partials on [0,1]^5
        dBdp = -r*(1 - s*t)*(1 - u) - (1 - r)*(s + t - s*t)
        dBdr = -p*(1 - s*t)*(1 - u) - (1 - p)*(s + t - s*t)
        dBds = -t*(1 - p*r)*(1 - u) - (1 - t)*(p + r - p*r)
        dBdt = -s*(1 - p*r)*(1 - u) - (1 - s)*(p + r - p*r)
        dBdu = -(1 - p*r)*(1 - s*t)
        assert dBdp <= 0 and dBdr <= 0 and dBds <= 0 and dBdt <= 0 and dBdu <= 0
        if 0 < p < 1 and 0 < r < 1 and 0 < s < 1 and 0 < t < 1 and 0 < u < 1:
            assert dBdp < 0 and dBdr < 0 and dBds < 0 and dBdt < 0 and dBdu < 0
        n += 1

    # Check all 32 coordinate-zero boundary faces match 2D connectivity <-> min(B) == -1
    for mask in range(32):
        active = {i for i in range(5) if (mask >> i) & 1}
        has_p, has_r, has_s, has_t, has_u = [i in active for i in range(5)]
        has_horiz = (has_p or has_r) and (has_s or has_t)
        has_vert = has_u or (has_p and has_r) or (has_s and has_t) or (has_p + has_r + has_s + has_t >= 3)
        is_2d = has_horiz and has_vert
        min_B = min(
            bowtie_B(*(Fraction(1) if ((i in active) and ((vm >> i) & 1)) else Fraction(0) for i in range(5)))
            for vm in range(32)
        )
        assert (min_B == -1) == is_2d, (active, min_B, is_2d)
        n += 1
    return n


# ---------------------------------------------------------------------------
# 2. Negative-parameter star-triangle and 2-triangle cell partition checks
# ---------------------------------------------------------------------------
def tri_partitions_exact(a, b, c):
    # edges: c=(1,2), b=(1,3), a=(2,3)
    res = {"all": Fraction(0), "12": Fraction(0), "13": Fraction(0), "23": Fraction(0), "none": Fraction(0)}
    for w12 in (0, 1):
        for w13 in (0, 1):
            for w23 in (0, 1):
                wt = (c if w12 else 1 - c) * (b if w13 else 1 - b) * (a if w23 else 1 - a)
                if w12 + w13 + w23 >= 2:
                    key = "all"
                elif w12:
                    key = "12"
                elif w13:
                    key = "13"
                elif w23:
                    key = "23"
                else:
                    key = "none"
                res[key] += wt
    return res


def star_partitions_exact(a_d, b_d, c_d):
    res = {"all": Fraction(0), "12": Fraction(0), "13": Fraction(0), "23": Fraction(0), "none": Fraction(0)}
    for w1 in (0, 1):
        for w2 in (0, 1):
            for w3 in (0, 1):
                wt = (a_d if w1 else 1 - a_d) * (b_d if w2 else 1 - b_d) * (c_d if w3 else 1 - c_d)
                if w1 and w2 and w3:
                    key = "all"
                elif w1 and w2:
                    key = "12"
                elif w1 and w3:
                    key = "13"
                elif w2 and w3:
                    key = "23"
                else:
                    key = "none"
                res[key] += wt
    return res


def test_negative_star_triangle():
    n = 0
    # Test negative u1 values deep in supercritical-triangle regime
    cases = [
        (Fraction(4, 5), Fraction(3, 5)),   # u1 = -10/13
        (Fraction(9, 10), Fraction(4, 5)),  # u1 = -35/14 = -5/2? (-0.7/0.28 = -5/2)
        (Fraction(9, 10), Fraction(9, 10)), # u1 = -80/19
        (Fraction(1, 1), Fraction(1, 2)),   # u1 = -1
    ]
    for pv, rv in cases:
        u1 = (1 - pv - rv) / (1 - pv*rv)
        assert u1 < 0
        assert tri_crit(pv, rv, u1) == 0
        tp = tri_partitions_exact(pv, rv, u1)
        sp = star_partitions_exact(1 - pv, 1 - rv, 1 - u1)
        assert sum(tp.values()) == 1
        assert sum(sp.values()) == 1
        assert tp == sp, (tp, sp)
        n += 1

    # Adversarial check: non-critical negative u1 MUST fail star-triangle equality
    tp_bad = tri_partitions_exact(Fraction(4, 5), Fraction(3, 5), Fraction(-1, 2))
    sp_bad = star_partitions_exact(Fraction(1, 5), Fraction(2, 5), Fraction(3, 2))
    assert tp_bad != sp_bad
    assert tp_bad["12"] == sp_bad["12"]  # pair weights always match
    assert tp_bad["all"] != sp_bad["all"]
    n += 1
    return n


# ---------------------------------------------------------------------------
# 3. Exact finite-torus critical polynomials (1x1, 2x1, 1x2, 2x2)
# ---------------------------------------------------------------------------
def eval_torus_exact_bruteforce(Lx, Ly, cell_fn):
    """Exact Fraction evaluation of P(E2) - P(E0) for Lx*Ly <= 2."""
    def vid(typ, x, y):
        return 2*((x % Lx)*Ly + (y % Ly)) + (0 if typ == 'A' else 1)

    nV = 2 * Lx * Ly
    edges = []
    for x in range(Lx):
        for y in range(Ly):
            edges.extend(cell_fn(x, y, vid, Lx, Ly))
    nE = len(edges)
    ans = Fraction(0)
    for mask in range(1 << nE):
        parent = list(range(nV))
        ox = [0]*nV
        oy = [0]*nV

        def find(a):
            if parent[a] == a:
                return a, 0, 0
            r0, dx0, dy0 = find(parent[a])
            parent[a] = r0
            ox[a] += dx0
            oy[a] += dy0
            return r0, ox[a], oy[a]

        vecs = []
        prod = Fraction(1)
        for idx, (u0, v0, sdx, sdy, prb) in enumerate(edges):
            if (mask >> idx) & 1:
                prod *= prb
                ru, ux, uy = find(u0)
                rv, vx, vy = find(v0)
                if ru != rv:
                    parent[rv] = ru
                    ox[rv] = ux + sdx - vx
                    oy[rv] = uy + sdy - vy
                else:
                    cx = ux + sdx - vx
                    cy = uy + sdy - vy
                    if cx != 0 or cy != 0:
                        vecs.append((cx, cy))
            else:
                prod *= (1 - prb)
        if not vecs:
            ans -= prod
        else:
            v0x, v0y = vecs[0]
            if any(v0x*vy - v0y*vx != 0 for vx, vy in vecs[1:]):
                ans += prod
    return ans


def canon_vec(x, y):
    if x == 0 and y == 0:
        return None
    g = math.gcd(abs(x), abs(y))
    x //= g
    y //= g
    if x < 0 or (x == 0 and y < 0):
        x, y = -x, -y
    return (x, y)


def add_space(space, x, y):
    if space == "FULL":
        return "FULL"
    v = canon_vec(x, y)
    if v is None:
        return space
    if space == ():
        return v
    return space if space == v else "FULL"


def merge_spaces(s1, s2):
    if s1 == "FULL" or s2 == "FULL":
        return "FULL"
    if s1 == ():
        return s2
    if s2 == ():
        return s1
    return s1 if s1 == s2 else "FULL"


def build_col_half_2x2(is_col1):
    edges = []
    dx_wrap = 1 if is_col1 else 0
    b_self = [0, 1] if not is_col1 else [2, 3]
    b_next = [2, 3] if not is_col1 else [0, 1]
    for y in range(2):
        yn = (y + 1) % 2
        dy_y = 1 if y == 1 else 0
        edges.append((4 + y, 4 + yn, 0, dy_y, y*5 + 4))
        edges.append((b_self[y], 4 + y, 0, 0, y*5 + 2))
        edges.append((b_self[y], 4 + yn, 0, dy_y, y*5 + 3))
        edges.append((4 + y, b_next[y], dx_wrap, 0, y*5 + 0))
        edges.append((4 + yn, b_next[y], dx_wrap, -dy_y, y*5 + 1))

    states = {}
    for mask in range(1 << 10):
        parent = list(range(6))
        ox = [0]*6
        oy = [0]*6

        def find(a):
            if parent[a] == a:
                return a, 0, 0
            r0, dx0, dy0 = find(parent[a])
            parent[a] = r0
            ox[a] += dx0
            oy[a] += dy0
            return r0, ox[a], oy[a]

        space = ()
        for idx, (u0, v0, sdx, sdy, _) in enumerate(edges):
            if (mask >> idx) & 1:
                ru, ux, uy = find(u0)
                rv, vx, vy = find(v0)
                if ru != rv:
                    if rv < ru:
                        ru, rv = rv, ru
                        ux, vx = vx, ux
                        uy, vy = vy, uy
                        sdx, sdy = -sdx, -sdy
                    parent[rv] = ru
                    ox[rv] = ux + sdx - vx
                    oy[rv] = uy + sdy - vy
                else:
                    space = add_space(space, ux + sdx - vx, uy + sdy - vy)
        roots, offs = [], []
        for b in range(4):
            rb, bx, by = find(b)
            roots.append(rb)
            offs.append((bx, by))
        comp_rep, canon_part, canon_offs = {}, [], []
        for b in range(4):
            rb = roots[b]
            if rb not in comp_rep:
                comp_rep[rb] = (b, offs[b])
                canon_part.append(b)
                canon_offs.append((0, 0))
            else:
                rep_b, (rx, ry) = comp_rep[rb]
                canon_part.append(rep_b)
                canon_offs.append((offs[b][0] - rx, offs[b][1] - ry))
        key = (tuple(canon_part), tuple(canon_offs), space)
        states.setdefault(key, []).append(mask)
    return edges, states


COL0_HALF = build_col_half_2x2(False)
COL1_HALF = build_col_half_2x2(True)


def eval_P22_exact(c00, c01, c10, c11):
    def sw(edges_states, probs):
        edges, states = edges_states
        w = {}
        for key, masks in states.items():
            tot = Fraction(0)
            for mask in masks:
                prod = Fraction(1)
                for idx, (_, _, _, _, pi) in enumerate(edges):
                    prb = probs[pi]
                    prod *= prb if ((mask >> idx) & 1) else (1 - prb)
                tot += prod
            if tot != 0:
                w[key] = tot
        return w

    w0 = sw(COL0_HALF, list(c00) + list(c01))
    w1 = sw(COL1_HALF, list(c10) + list(c11))
    ans = Fraction(0)
    for (pa, oa, spa), va in w0.items():
        for (pb, ob, spb), vb in w1.items():
            space = merge_spaces(spa, spb)
            if space != "FULL":
                parent = list(range(4))
                ox = [0]*4
                oy = [0]*4

                def find(a):
                    if parent[a] == a:
                        return a, 0, 0
                    r0, dx0, dy0 = find(parent[a])
                    parent[a] = r0
                    ox[a] += dx0
                    oy[a] += dy0
                    return r0, ox[a], oy[a]

                for b in range(4):
                    if pa[b] != b:
                        ru, ux, uy = find(pa[b])
                        rv, vx, vy = find(b)
                        if ru != rv:
                            parent[rv] = ru
                            ox[rv] = ux + oa[b][0] - vx
                            oy[rv] = uy + oa[b][1] - vy
                        else:
                            space = add_space(space, ux + oa[b][0] - vx, uy + oa[b][1] - vy)
                    if pb[b] != b:
                        ru, ux, uy = find(pb[b])
                        rv, vx, vy = find(b)
                        if ru != rv:
                            parent[rv] = ru
                            ox[rv] = ux + ob[b][0] - vx
                            oy[rv] = uy + ob[b][1] - vy
                        else:
                            space = add_space(space, ux + ob[b][0] - vx, uy + ob[b][1] - vy)
            if space == "FULL":
                ans += va * vb
            elif space == ():
                ans -= va * vb
    return ans


def solve_t(p, r, s, u):
    # Linear in t: B(p,r,s,t,u) = A + K*t = 0
    A = bowtie_B(p, r, s, Fraction(0), u)
    B1 = bowtie_B(p, r, s, Fraction(1), u)
    K = B1 - A
    return -A / K


def solve_u(p, r, s, t):
    A = bowtie_B(p, r, s, t, Fraction(0))
    B1 = bowtie_B(p, r, s, t, Fraction(1))
    return -A / (B1 - A)


def test_torus_critical_polynomials():
    n = 0
    def std_cell(pv, rv, sv, tv, uv):
        def fn(x, y, vid, Lx, Ly):
            dy = 1 if y + 1 >= Ly else 0
            dx = 1 if x + 1 >= Lx else 0
            return [
                (vid('A', x, y), vid('A', x, y + 1), 0, dy, uv),
                (vid('B', x, y), vid('A', x, y), 0, 0, sv),
                (vid('B', x, y), vid('A', x, y + 1), 0, dy, tv),
                (vid('A', x, y), vid('B', x + 1, y), dx, 0, pv),
                (vid('A', x, y + 1), vid('B', x + 1, y), dx, -dy, rv),
            ]
        return fn

    # Check P_{1,1} = -B at random points (critical and non-critical)
    rng = random.Random(77)
    for _ in range(15):
        pt = tuple(Fraction(rng.randint(0, 8), 8) for _ in range(5))
        p11 = eval_torus_exact_bruteforce(1, 1, std_cell(*pt))
        assert p11 == -bowtie_B(*pt), (pt, p11, -bowtie_B(*pt))
        n += 1

    # Critical points spanning all regimes:
    # (a) both subcritical, (b) right supercritical (u1 < 0), (c) left supercritical (u2 < 0),
    # (d) checkerboard u=0 with u1 < 0, (e) triangular p=1 with u1 < 0, (f) diluted p=0 with u2 < 0
    crit_pts = [
        (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(1, 2), Fraction(1, 2)),
        (Fraction(4, 5), Fraction(3, 5), Fraction(1, 4), solve_t(Fraction(4,5), Fraction(3,5), Fraction(1,4), Fraction(1,3)), Fraction(1, 3)),
        (Fraction(7, 10), Fraction(7, 10), Fraction(1, 10), solve_t(Fraction(7,10), Fraction(7,10), Fraction(1,10), Fraction(4,5)), Fraction(4, 5)),
        (Fraction(1, 4), Fraction(1, 6), Fraction(4, 5), solve_t(Fraction(1,4), Fraction(1,6), Fraction(4,5), Fraction(1,2)), Fraction(1, 2)),
        (Fraction(73, 90), Fraction(2, 5), Fraction(2, 5), Fraction(2, 5), Fraction(0)),
        (Fraction(1), Fraction(1, 2), Fraction(1, 3), solve_t(Fraction(1), Fraction(1,2), Fraction(1,3), Fraction(1,4)), Fraction(1, 4)),
        (Fraction(0), Fraction(1, 2), Fraction(3, 4), solve_t(Fraction(0), Fraction(1,2), Fraction(3,4), Fraction(1,5)), Fraction(1, 5)),
    ]
    for pt in crit_pts:
        assert all(0 <= x <= 1 for x in pt), pt
        assert bowtie_B(*pt) == 0, pt
        assert eval_torus_exact_bruteforce(1, 1, std_cell(*pt)) == 0
        assert eval_torus_exact_bruteforce(2, 1, std_cell(*pt)) == 0
        assert eval_torus_exact_bruteforce(1, 2, std_cell(*pt)) == 0
        assert eval_P22_exact(pt, pt, pt, pt) == 0
        n += 1

    # Adversarial check: non-critical point gives nonzero P_{1,1} and P_{2,2}
    bad_pt = (Fraction(4, 5), Fraction(3, 5), Fraction(1, 4), Fraction(1, 5), Fraction(1, 3))
    assert bowtie_B(*bad_pt) != 0
    assert eval_torus_exact_bruteforce(1, 1, std_cell(*bad_pt)) != 0
    assert eval_P22_exact(bad_pt, bad_pt, bad_pt, bad_pt) != 0
    n += 1
    return n


# ---------------------------------------------------------------------------
# 4. Part (2)-(3): Row-rotated, row-varying vs scrambled counter-arrangements
# ---------------------------------------------------------------------------
def test_arrangements():
    n = 0
    cA = (Fraction(4, 5), Fraction(3, 5), Fraction(1, 4), solve_t(Fraction(4,5), Fraction(3,5), Fraction(1,4), Fraction(1,3)), Fraction(1, 3))
    cB = (Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), Fraction(1, 5), solve_u(Fraction(1,2), Fraction(1,3), Fraction(1,4), Fraction(1,5)))
    assert bowtie_B(*cA) == 0 and bowtie_B(*cB) == 0

    # (1) 180-deg row-rotated bow-tie (ZSWS Fig. 5) on 1x2 torus
    def rot_cell(x, y, vid, Lx, Ly):
        pv, rv, sv, tv, uv = cA
        dy = 1 if y + 1 >= Ly else 0
        dx = 1 if x + 1 >= Lx else 0
        if y % 2 == 0:
            return [
                (vid('A', x, y), vid('A', x, y + 1), 0, dy, uv),
                (vid('B', x, y), vid('A', x, y), 0, 0, sv),
                (vid('B', x, y), vid('A', x, y + 1), 0, dy, tv),
                (vid('A', x, y), vid('B', x + 1, y), dx, 0, pv),
                (vid('A', x, y + 1), vid('B', x + 1, y), dx, -dy, rv),
            ]
        else:
            return [
                (vid('A', x, y), vid('A', x, y + 1), 0, dy, uv),
                (vid('B', x, y), vid('A', x, y), 0, 0, rv),
                (vid('B', x, y), vid('A', x, y + 1), 0, dy, pv),
                (vid('A', x, y), vid('B', x + 1, y), dx, 0, tv),
                (vid('A', x, y + 1), vid('B', x + 1, y), dx, -dy, sv),
            ]
    assert eval_torus_exact_bruteforce(1, 2, rot_cell) == 0
    n += 1

    # (2) Row-varying (admissible per criterion): cA on row 0, cB on row 1 => P_{2,2} == 0
    assert eval_P22_exact(cA, cB, cA, cB) == 0
    n += 1

    # (3) Column-varying, checkerboard-scrambled, and 4-cell scrambled (inadmissible): P_{2,2} != 0
    cC = (Fraction(1, 7), Fraction(3, 5), Fraction(2, 5), Fraction(1, 9), solve_u(Fraction(1,7), Fraction(3,5), Fraction(2,5), Fraction(1,9)))
    cD = (Fraction(3, 5), Fraction(1, 4), Fraction(1, 6), Fraction(1, 2), solve_u(Fraction(3,5), Fraction(1,4), Fraction(1,6), Fraction(1,2)))
    assert eval_P22_exact(cA, cA, cB, cB) != 0
    assert eval_P22_exact(cA, cB, cB, cA) != 0
    assert eval_P22_exact(cA, cB, cC, cD) != 0
    n += 1
    return n


# ---------------------------------------------------------------------------
# 5. Monte Carlo finite-size scaling check in negative-u1 regime
# ---------------------------------------------------------------------------
def sim_torus_mc(L, pv, rv, sv, tv, uv, trials, seed):
    nV = 2 * L * L
    edges = []
    for x in range(L):
        for y in range(L):
            a0 = 2*(x*L + y)
            b0 = a0 + 1
            yn = (y + 1) % L
            xn = (x + 1) % L
            an = 2*(x*L + yn)
            bn = 2*(xn*L + y) + 1
            dy = 1 if y + 1 >= L else 0
            dx = 1 if x + 1 >= L else 0
            edges.append((a0, an, 0, dy, uv))
            edges.append((b0, a0, 0, 0, sv))
            edges.append((b0, an, 0, dy, tv))
            edges.append((a0, bn, dx, 0, pv))
            edges.append((an, bn, dx, -dy, rv))

    def find(parent, ox, oy, a):
        if parent[a] == a:
            return a, 0, 0
        r0, dx0, dy0 = find(parent, ox, oy, parent[a])
        parent[a] = r0
        ox[a] += dx0
        oy[a] += dy0
        return r0, ox[a], oy[a]

    rng = random.Random(seed)
    c2 = c0 = 0
    for _ in range(trials):
        parent = list(range(nV))
        ox = [0]*nV
        oy = [0]*nV
        vecs = []
        for u0, v0, sdx, sdy, prb in edges:
            if rng.random() < prb:
                ru, ux, uy = find(parent, ox, oy, u0)
                rv2, vx, vy = find(parent, ox, oy, v0)
                if ru != rv2:
                    parent[rv2] = ru
                    ox[rv2] = ux + sdx - vx
                    oy[rv2] = uy + sdy - vy
                else:
                    cx = ux + sdx - vx
                    cy = uy + sdy - vy
                    if cx != 0 or cy != 0:
                        vecs.append((cx, cy))
        if not vecs:
            c0 += 1
        else:
            v0x, v0y = vecs[0]
            if any(v0x*vy - v0y*vx != 0 for vx, vy in vecs[1:]):
                c2 += 1
    return c2 / trials, c0 / trials


def test_monte_carlo_scaling():
    pv, rv, sv, tv_exact, uv = 0.8, 0.6, 0.25, 35 / 233, 1 / 3
    p2_sub, p0_sub = sim_torus_mc(24, pv, rv, sv, tv_exact - 0.06, uv, 300, seed=101)
    p2_crt, p0_crt = sim_torus_mc(24, pv, rv, sv, tv_exact, uv, 400, seed=102)
    p2_sup, p0_sup = sim_torus_mc(24, pv, rv, sv, tv_exact + 0.06, uv, 300, seed=103)
    assert p2_sub - p0_sub < -0.35, (p2_sub, p0_sub)
    assert abs(p2_crt - p0_crt) < 0.08, (p2_crt, p0_crt)
    assert p2_sup - p0_sup > 0.35, (p2_sup, p0_sup)
    return 3


def main():
    c1 = test_algebra_and_domain()
    c2 = test_negative_star_triangle()
    c3 = test_torus_critical_polynomials()
    c4 = test_arrangements()
    c5 = test_monte_carlo_scaling()
    total = c1 + c2 + c3 + c4 + c5
    print(f"ALL {total} VERIFICATION TESTS PASSED (algebra={c1}, star_tri={c2}, torus_exact={c3}, arrangements={c4}, mc_scaling={c5}).")


if __name__ == "__main__":
    main()
