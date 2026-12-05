#!/usr/bin/env python3
"""
Exact zero-float verification suite for:
  "Schur-Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality,
   Free-Fermion Breakdown, Exact Qutrit Closed Forms, and
   Littlewood-Richardson Dimensional Plateaus"

Every representation matrix, characteristic polynomial, Littlewood-Richardson
coefficient, and algebraic eigenvalue comparison is computed in exact
int / fractions.Fraction / sympy.Rational arithmetic with ZERO floats
(verified by a built-in AST audit).
"""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import sympy as sp


# ---------------------------------------------------------------------------
# 1. Exact partitions, contents, and Littlewood-Richardson rule
# ---------------------------------------------------------------------------


def partitions(n: int, max_part: int | None = None) -> list[tuple[int, ...]]:
    if max_part is None:
        max_part = n
    if n == 0:
        return [()]
    out: list[tuple[int, ...]] = []
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions(n - first, first):
            out.append((first,) + rest)
    return out


def conjugate(lam: tuple[int, ...]) -> tuple[int, ...]:
    if not lam:
        return ()
    return tuple(sum(1 for x in lam if x >= j) for j in range(1, lam[0] + 1))


def content_sum(lam: tuple[int, ...]) -> int:
    """Exact transposition-class-sum eigenvalue c(lam) = sum C(lam_i, 2) - sum C(lam'_j, 2)."""
    c = conjugate(lam)
    return sum(x * (x - 1) // 2 for x in lam) - sum(y * (y - 1) // 2 for y in c)


@lru_cache(maxsize=None)
def lr_positive(lam: tuple[int, ...], mu: tuple[int, ...], nu: tuple[int, ...]) -> bool:
    """Exact Littlewood-Richardson positivity test c^lam_{mu, nu} > 0 via skew tableaux."""
    if len(mu) > len(lam) or any(mu[i] > lam[i] for i in range(len(mu))):
        return False
    if sum(lam) != sum(mu) + sum(nu):
        return False
    mu_pad = mu + (0,) * (len(lam) - len(mu))
    boxes = [(r, c) for r in range(len(lam)) for c in range(lam[r] - 1, mu_pad[r] - 1, -1)]
    if not boxes:
        return not nu
    rem = list(nu)
    k = len(nu)
    grid: dict[tuple[int, int], int] = {}
    used = [0] * k

    def bt(idx: int) -> bool:
        if idx == len(boxes):
            return True
        r, c = boxes[idx]
        lo = grid[(r - 1, c)] + 1 if (r - 1, c) in grid else 0
        hi = grid[(r, c + 1)] if (r, c + 1) in grid else k - 1
        for v in range(lo, hi + 1):
            if rem[v] == 0:
                continue
            if v > 0 and used[v] + 1 > used[v - 1]:
                continue
            grid[(r, c)] = v
            rem[v] -= 1
            used[v] += 1
            if bt(idx + 1):
                return True
            used[v] -= 1
            rem[v] += 1
            del grid[(r, c)]
        return False

    return bt(0)


# ---------------------------------------------------------------------------
# 2. Exact Young's seminormal representation over Q (ZERO floats / roots!)
# ---------------------------------------------------------------------------


def standard_young_tableaux(lam: tuple[int, ...]) -> list[tuple[tuple[int, int], ...]]:
    """
    Generate all Standard Young Tableaux of shape lam.
    Each SYT is represented as a tuple of (row, col) coordinates for entries 0, 1, ..., n-1.
    """
    n = sum(lam)
    rows = len(lam)
    out: list[tuple[tuple[int, int], ...]] = []
    filled = [0] * rows
    pos: list[tuple[int, int]] = [(0, 0)] * n

    def bt(val: int) -> None:
        if val == n:
            out.append(tuple(pos))
            return
        for r in range(rows):
            if filled[r] < lam[r] and (r == 0 or filled[r] < filled[r - 1]):
                c = filled[r]
                pos[val] = (r, c)
                filled[r] += 1
                bt(val + 1)
                filled[r] -= 1

    bt(0)
    return out


def adjacent_transposition_matrix(
    syts: list[tuple[tuple[int, int], ...]], k: int
) -> sp.Matrix:
    """
    Exact rational matrix of adjacent transposition s_k = (k, k+1) in Young's
    seminormal representation on SYTs of shape lam.
    """
    idx_map = {t: i for i, t in enumerate(syts)}
    dim = len(syts)
    M = sp.zeros(dim, dim)
    visited = [False] * dim
    for i, t in enumerate(syts):
        if visited[i]:
            continue
        r1, c1 = t[k]
        r2, c2 = t[k + 1]
        if r1 == r2:
            M[i, i] = sp.Integer(1)
            visited[i] = True
        elif c1 == c2:
            M[i, i] = sp.Integer(-1)
            visited[i] = True
        else:
            t_list = list(t)
            t_list[k], t_list[k + 1] = t_list[k + 1], t_list[k]
            j = idx_map[tuple(t_list)]
            # axial distance d = content(k+1) - content(k)
            dist = (c2 - r2) - (c1 - r1)
            rho = sp.Rational(1, dist)
            # Standard 2x2 seminormal block: [[rho, 1 - rho^2], [1, -rho]]
            # Wait: check sign convention! With rho = 1/dist, trace = 0, det = -1, M^2 = I!
            M[i, i] = rho
            M[j, j] = -rho
            M[i, j] = 1 - rho * rho
            M[j, i] = sp.Integer(1)
            visited[i] = True
            visited[j] = True
    return M


def irrep_swap_hamiltonian(
    n: int, lam: tuple[int, ...], edges: list[tuple[int, int]]
) -> sp.Matrix:
    """Exact rational matrix rho_lam(H_swap(G)) = sum_{(u,v) in E} (I - rho_lam((u v))) / 2."""
    syts = standard_young_tableaux(lam)
    dim = len(syts)
    s_mats = [adjacent_transposition_matrix(syts, k) for k in range(n - 1)]

    @lru_cache(maxsize=None)
    def transp(u: int, v: int) -> sp.Matrix:
        if u > v:
            u, v = v, u
        if v == u + 1:
            return s_mats[u]
        # (u, v) = s_{v-1} * (u, v-1) * s_{v-1}
        inner = transp(u, v - 1)
        sv = s_mats[v - 1]
        return sv * inner * sv

    H = sp.zeros(dim, dim)
    eye = sp.eye(dim)
    for u, v in edges:
        H += (eye - transp(u, v)) * sp.Rational(1, 2)
    return H


def exact_max_min_real_roots(mat: sp.Matrix) -> tuple[sp.Expr, sp.Expr]:
    """Exact algebraic largest and smallest real eigenvalues of a rational matrix with real spectrum."""
    x = sp.Symbol("x")
    cp = mat.charpoly(x).as_expr()
    roots = sp.real_roots(cp, x)
    return roots[-1], roots[0]


def qmc_by_d_exact_irrep(
    n: int, edges: list[tuple[int, int]]
) -> dict[int, tuple[sp.Expr, tuple[int, ...]]]:
    """Compute exact algebraic QMC_d(G) across all d = 2..n using Young's seminormal irreps."""
    parts = partitions(n)
    lam_max: dict[tuple[int, ...], sp.Expr] = {}
    lam_min: dict[tuple[int, ...], sp.Expr] = {}
    for lam in parts:
        H = irrep_swap_hamiltonian(n, lam, edges)
        rmax, rmin = exact_max_min_real_roots(H)
        lam_max[lam] = rmax
        lam_min[lam] = rmin

    # Verify Schur-Weyl conjugation duality across EVERY partition lam:
    # lambda_max(rho_{lam'}) == |E| - lambda_min(rho_lam)
    m_edges = sp.Integer(len(edges))
    for lam in parts:
        lam_c = conjugate(lam)
        assert sp.simplify(lam_max[lam_c] - (m_edges - lam_min[lam])) == 0, (
            f"Conjugation duality failed for {lam}"
        )

    out: dict[int, tuple[sp.Expr, tuple[int, ...]]] = {}
    for d in range(2, n + 1):
        cands = [(lam_max[lam], lam) for lam in parts if len(lam) <= d]
        best_val, best_lam = cands[0]
        for val, lam in cands[1:]:
            if val > best_val:
                best_val, best_lam = val, lam
        out[d] = (best_val, best_lam)
    return out


# ---------------------------------------------------------------------------
# 3. Verification routines for Theorems 2.1, 3.1, 4.1, 5.1, 6.1 + AST audit
# ---------------------------------------------------------------------------


def verify_ast_zero_float(filepath: Path) -> None:
    """AST-audit that filepath contains zero float literals or float/math/numpy calls."""
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    banned = {"math", "cmath", "numpy", "scipy", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"Float literal in {filepath}: {node.value}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError(f"float() reference in {filepath}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    raise AssertionError(f"Banned float module import: {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned:
                raise AssertionError(f"Banned float module import: {node.module}")


def laplacian_eigenvalues_exact(n: int, edges: list[tuple[int, int]]) -> list[sp.Expr]:
    L = sp.zeros(n, n)
    for u, v in edges:
        L[u, u] += 1
        L[v, v] += 1
        L[u, v] -= 1
        L[v, u] -= 1
    x = sp.Symbol("x")
    return sp.real_roots(L.charpoly(x).as_expr(), x)


def verify_theorem_2_1_duality_aldous_ff() -> dict[str, object]:
    """Certify Theorem 2.1: conjugation duality, Aldous d=n-1 law, free-fermion lower bound, and star exactness."""
    test_graphs = {
        "K4": (4, [(i, j) for i in range(4) for j in range(i + 1, 4)]),
        "C4": (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        "K1,3": (4, [(0, 1), (0, 2), (0, 3)]),
        "P4": (4, [(0, 1), (1, 2), (2, 3)]),
        "C5": (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),
        "K5": (5, [(i, j) for i in range(5) for j in range(i + 1, 5)]),
        "K1,4": (5, [(0, 1), (0, 2), (0, 3), (0, 4)]),
        "K3,2": (5, [(i, 3 + j) for i in range(3) for j in range(2)]),
        "C6": (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]),
        "K3,3": (6, [(i, 3 + j) for i in range(3) for j in range(3)]),
        "K2,2,2": (6, [(i, j) for i in range(6) for j in range(i + 1, 6) if i // 2 != j // 2]),
        "K3xK2": (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]),
        "K4,2": (6, [(i, 4 + j) for i in range(4) for j in range(2)]),
    }
    checked = 0
    for name, (n, edges) in test_graphs.items():
        qmc = qmc_by_d_exact_irrep(n, edges)
        levals = laplacian_eigenvalues_exact(n, edges)
        m_e = sp.Integer(len(edges))
        # Exact saturation at d=n and strict sub-saturation at d=n-1 (connected graphs)
        assert sp.simplify(qmc[n][0] - m_e) == 0
        assert qmc[n - 1][0] < m_e
        # Exact Aldous d = n - 1 formula: QMC_{n-1}(G) == |E| - lambda_2(L(G))/2
        aldous = m_e - levals[1] * sp.Rational(1, 2)
        assert sp.simplify(qmc[n - 1][0] - aldous) == 0, f"Aldous mismatch on {name}"
        # Universal Free-Fermion lower bound for ALL d = 2..n
        for d in range(2, n + 1):
            k = n - d
            ff = m_e - sum(levals[1 : 1 + k], sp.Integer(0)) * sp.Rational(1, 2)
            assert qmc[d][0] >= ff, f"FF bound failed on {name} d={d}"
            if name.startswith("K1,"):
                # Stars saturate FF_d identically for ALL d!
                assert sp.simplify(qmc[d][0] - ff) == 0
                assert sp.simplify(qmc[d][0] - sp.Rational((n - 1) + d - 1, 2)) == 0
            checked += 1
        # Confirm strict violation of FF_2 on all non-star graphs
        if not name.startswith("K1,"):
            ff2 = m_e - sum(levals[1 : n - 1], sp.Integer(0)) * sp.Rational(1, 2)
            assert qmc[2][0] > ff2
        # Confirm intermediate saturation on unbalanced bipartite K_{4,2} at d=4: QMC_4 = FF_4 = 6
        if name == "K4,2":
            ff4 = m_e - sum(levals[1:3], sp.Integer(0)) * sp.Rational(1, 2)
            assert sp.simplify(qmc[4][0] - 6) == 0
            assert sp.simplify(ff4 - 6) == 0
    return {"graphs_verified": len(test_graphs), "d_checks": checked}


def verify_theorem_3_1_complete_graph() -> dict[str, object]:
    """Certify Theorem 3.1: exact QMC_d(K_n) closed form, balanced optimality, and tight-frame PROD_d(K_n)."""
    checked = 0
    for n in range(2, 11):
        parts = partitions(n)
        for d in range(2, n + 1):
            q, r = divmod(n, d)
            lam_star = (q + 1,) * r + (q,) * (d - r)
            c_star = content_sum(lam_star)
            # Closed-form formula check
            c_formula = (q * d * (q - d) + r * (2 * q - r + 1)) // 2
            assert c_star == c_formula
            # Verify unique minimum content among all l(lam) <= d
            for lam in parts:
                if len(lam) <= d:
                    c_lam = content_sum(lam)
                    assert c_star <= c_lam
                    if lam != lam_star:
                        assert c_star < c_lam
            qmc_exact = Fraction(n * (n - 1) // 2 - c_star, 2)
            prod_exact = Fraction(n * n * (d - 1), 4 * d)
            assert qmc_exact > prod_exact
            if r == 0:
                assert qmc_exact - prod_exact == Fraction(n * (d - 1), 4)
                assert qmc_exact / prod_exact == Fraction(n + d, n)
            checked += 1
    return {"kn_pairs_verified": checked}


def verify_theorem_4_1_qutrit_bipartite() -> dict[str, object]:
    """Certify Theorem 4.1: exact QMC_3(K_{a,b}) = (ab + min(a,2b))/2 for all 1 <= b <= a <= 7."""
    pairs = 0
    for a in range(1, 8):
        pa = [p for p in partitions(a) if len(p) <= 3]
        for b in range(1, a + 1):
            pb = [p for p in partitions(b) if len(p) <= 3]
            pn = [p for p in partitions(a + b) if len(p) <= 3]
            best_gain = -(10**9)
            for lam in pn:
                cl = content_sum(lam)
                for mu in pa:
                    if len(mu) > len(lam):
                        continue
                    for nu in pb:
                        if len(nu) > len(lam):
                            continue
                        val = content_sum(mu) + content_sum(nu) - cl
                        if val > best_gain and lr_positive(lam, mu, nu):
                            best_gain = val
            assert best_gain == min(a, 2 * b), f"Failed at ({a},{b}): {best_gain}"
            # Verify Qutrit Bipartite Collapse Dichotomy: gain_3 == gain_2 (== b) iff a == b
            assert (best_gain == b) == (a == b)
            pairs += 1
    return {"kab_pairs_verified": pairs}


def verify_theorem_5_1_plateaus_and_d5_window() -> dict[str, object]:
    """Certify Theorem 5.1: exact K_{a,a} divisor-rectangle plateaus, K_{a^r} plateaus, and d=5 merging window."""
    # Part A: Complete bipartite K_{a,a} for a = 2..6 across ALL d = 2..2a
    k_aa_plateaus: dict[int, list[int]] = {}
    for a in range(2, 7):
        n = 2 * a
        pa = partitions(a)
        pn = partitions(n)
        gains: dict[int, int] = {}
        for d in range(2, n + 1):
            best = -(10**9)
            for lam in pn:
                if len(lam) > d:
                    continue
                cl = content_sum(lam)
                for mu in pa:
                    if len(mu) > len(lam):
                        continue
                    for nu in pa:
                        if len(nu) > len(lam):
                            continue
                        val = content_sum(mu) + content_sum(nu) - cl
                        if val > best and lr_positive(lam, mu, nu):
                            best = val
            gains[d] = best
        # Verify every divisor k | a (2k < 2a) gives exact plateau d = 2k -> 2k+1 at gain = a*k!
        plateaus = [d for d in range(3, n + 1) if gains[d] == gains[d - 1]]
        k_aa_plateaus[a] = plateaus
        for k in range(1, a):
            if a % k == 0 and 2 * k + 1 <= n:
                assert gains[2 * k] == a * k
                assert gains[2 * k + 1] == a * k
                assert (2 * k + 1) in plateaus
        # Verify d=5 horizontal merging on K_{5,5} strictly beats vertical-stack ceiling 2a=10
        if a == 5:
            assert gains[5] == 11 > 10

    assert k_aa_plateaus == {2: [3], 3: [3], 4: [3, 5], 5: [3], 6: [3, 5, 7]}

    # Part B: Balanced 3-partite K_{2,2,2}, K_{3,3,3} and 4-partite K_{2,2,2,2} plateaus at d = r -> r+1
    # K_{a,a,a}
    for a in (2, 3):
        pa = partitions(a)
        p2a = partitions(2 * a)
        p3a = [p for p in partitions(3 * a) if len(p) <= 5]
        b2a: dict[tuple[int, ...], int] = {}
        for rho in p2a:
            best = -(10**9)
            for m1 in pa:
                for m2 in pa:
                    if lr_positive(rho, m1, m2):
                        best = max(best, content_sum(m1) + content_sum(m2))
            if best > -(10**8):
                b2a[rho] = best
        g_by_d: dict[int, int] = {}
        for d in (3, 4):
            best = -(10**9)
            for lam in p3a:
                if len(lam) > d:
                    continue
                cl = content_sum(lam)
                for rho, br in b2a.items():
                    if len(rho) > len(lam):
                        continue
                    for m3 in pa:
                        if len(m3) > len(lam):
                            continue
                        val = br + content_sum(m3) - cl
                        if val > best and lr_positive(lam, rho, m3):
                            best = val
            g_by_d[d] = best
        assert g_by_d[3] == g_by_d[4] == 3 * a

    # K_{2,2,2,2} (r=4, a=2, d=4 -> d=5 plateau at gain = 12)
    p2 = partitions(2)
    p4 = partitions(4)
    p8 = [p for p in partitions(8) if len(p) <= 5]
    b4: dict[tuple[int, ...], int] = {}
    for rho in p4:
        best = -(10**9)
        for m1 in p2:
            for m2 in p2:
                if lr_positive(rho, m1, m2):
                    best = max(best, content_sum(m1) + content_sum(m2))
        if best > -(10**8):
            b4[rho] = best
    g4_by_d: dict[int, int] = {}
    for d in (4, 5):
        best = -(10**9)
        for lam in p8:
            if len(lam) > d:
                continue
            cl = content_sum(lam)
            for r1, v1 in b4.items():
                if len(r1) > len(lam):
                    continue
                for r2, v2 in b4.items():
                    if len(r2) > len(lam):
                        continue
                    val = v1 + v2 - cl
                    if val > best and lr_positive(lam, r1, r2):
                        best = val
        g4_by_d[d] = best
    assert g4_by_d[4] == g4_by_d[5] == 12

    # Part C: Verify exact two-parameter d=5 horizontal-merging law:
    # (1) Infinite odd-a persistence (t=1): mu = nu = (m,m,1), lam = (m,m,m,m,2) has c^lam_{mu,nu} >= 1
    #     and exact gain 2a + 1 > 2a (strictly beating vertical-stack ceiling 2a for all odd a = 2m+1 >= 5!).
    for m in range(2, 6):
        a = 2 * m + 1
        mu = (m, m, 1)
        lam = (m, m, m, m, 2)
        assert lr_positive(lam, mu, mu), f"LR failed for m={m}"
        assert 2 * content_sum(mu) - content_sum(lam) == 2 * a + 1

    # (2) General two-parameter law 2c(m,m,t) - c(m^4, 2t) = 2a + t(2-t) for valid partitions m >= 2t >= 2
    for m in range(2, 9):
        for t in range(1, m // 2 + 1):
            a = 2 * m + t
            mu = (m, m, t)
            lam = (m, m, m, m, 2 * t)
            g = 2 * content_sum(mu) - content_sum(lam)
            assert g == 2 * a + t * (2 - t)
            if t <= 2 and m <= 4:
                assert lr_positive(lam, mu, mu)

    for x in range(1, 6):
        mu = (2 * x, 2 * x, x)
        lam = (2 * x,) * 5
        g = 2 * content_sum(mu) - content_sum(lam)
        assert g == -x * x + 12 * x
        if x <= 2:
            assert lr_positive(lam, mu, mu)
        if x == 1:
            assert g > 10 * x
        elif x == 2:
            assert g == 10 * x
        else:
            assert g < 10 * x

    return {"k_aa_plateaus": k_aa_plateaus, "k2222_d4_d5_gain": 12, "odd_a_d5_verified": [5, 7, 9, 11]}


def verify_theorem_6_1_galois_shifts_and_c6_plateau() -> dict[str, object]:
    """Certify Theorem 6.1: exact algebraic spectra, Galois-conjugate shifts, and C_6 shifted plateau."""
    # C_5: QMC_2 = (4+sqrt(5))/2, QMC_3 = (6+sqrt(5))/2 (+1!), QMC_4 = (15+sqrt(5))/4, QMC_5 = 5
    c5 = qmc_by_d_exact_irrep(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])
    s5 = sp.sqrt(5)
    assert sp.simplify(c5[2][0] - (4 + s5) / 2) == 0
    assert sp.simplify(c5[3][0] - (6 + s5) / 2) == 0
    assert sp.simplify(c5[4][0] - (15 + s5) / 4) == 0
    assert sp.simplify(c5[5][0] - 5) == 0
    assert sp.simplify(c5[3][0] - c5[2][0] - 1) == 0

    # C_6: QMC_2 = (5+sqrt(13))/2, QMC_3 = QMC_4 = (7+sqrt(13))/2 (+1 jump + exact d=3->4 plateau!),
    #      QMC_5 = 11/2 (Aldous!), QMC_6 = 6
    c6 = qmc_by_d_exact_irrep(6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)])
    s13 = sp.sqrt(13)
    assert sp.simplify(c6[2][0] - (5 + s13) / 2) == 0
    assert sp.simplify(c6[3][0] - (7 + s13) / 2) == 0
    assert sp.simplify(c6[4][0] - (7 + s13) / 2) == 0
    assert sp.simplify(c6[5][0] - sp.Rational(11, 2)) == 0
    assert sp.simplify(c6[6][0] - 6) == 0

    # Balanced double star S_{3,3} (sparse balanced bipartite tree breaking qutrit collapse!):
    # QMC_2 = 2 + sqrt(2), QMC_3 = 3 + sqrt(2) (+1 jump!), QMC_4 = largest root of 2x^3 - 19x^2 + 56x - 50 on (2,2,1,1)
    ds = qmc_by_d_exact_irrep(6, [(0, 1), (0, 2), (0, 3), (3, 4), (3, 5)])
    s2 = sp.sqrt(2)
    assert sp.simplify(ds[2][0] - (2 + s2)) == 0
    assert sp.simplify(ds[3][0] - (3 + s2)) == 0
    assert sp.simplify(ds[3][0] - ds[2][0] - 1) == 0
    x_sym = sp.Symbol("x")
    cubic_roots = sp.real_roots(2 * x_sym**3 - 19 * x_sym**2 + 56 * x_sym - 50, x_sym)
    assert ds[4][1] == (2, 2, 1, 1)
    assert ds[4][0] == cubic_roots[-1]

    # Prism K_3 x K_2: QMC_2 = (7+sqrt(13))/2, QMC_3 = (11+sqrt(13))/2 (+2 jump!), QMC_4 = (13+sqrt(5))/2
    prism = qmc_by_d_exact_irrep(
        6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]
    )
    assert sp.simplify(prism[2][0] - (7 + s13) / 2) == 0
    assert sp.simplify(prism[3][0] - (11 + s13) / 2) == 0
    assert sp.simplify(prism[4][0] - (13 + s5) / 2) == 0
    assert sp.simplify(prism[3][0] - prism[2][0] - 2) == 0

    return {
        "c5_jump": 1,
        "c6_jump_and_plateau": (1, "d=3->4"),
        "double_star_jump": 1,
        "prism_jump": 2,
    }


def run_all() -> dict[str, object]:
    verify_ast_zero_float(Path(__file__))
    return {
        "ast_audit": "ZERO_FLOAT_AST_CLEAN",
        "theorem_2_1": verify_theorem_2_1_duality_aldous_ff(),
        "theorem_3_1": verify_theorem_3_1_complete_graph(),
        "theorem_4_1": verify_theorem_4_1_qutrit_bipartite(),
        "theorem_5_1": verify_theorem_5_1_plateaus_and_d5_window(),
        "theorem_6_1": verify_theorem_6_1_galois_shifts_and_c6_plateau(),
    }


if __name__ == "__main__":
    summary = run_all()
    for k, v in summary.items():
        print(f"[PASS] {k}: {v}")
    print("ALL_SCHUR_WEYL_QMC_THEOREMS_VERIFIED_EXACT_ZERO_FLOAT!")
