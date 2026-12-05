"""Pytest suite for exact zero-float verification of Schur-Weyl SU(d) Quantum Max-Cut."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for candidate in (ROOT, ROOT / "scripts", ROOT / "python"):
    if candidate.is_dir() and str(candidate) not in sys.path:
        sys.path.insert(0, str(candidate))

import verify_schur_weyl_qmc as vq  # noqa: E402


def test_ast_zero_float() -> None:
    vq.verify_ast_zero_float(Path(vq.__file__))


def test_theorem_2_1_duality_aldous_ff() -> None:
    res = vq.verify_theorem_2_1_duality_aldous_ff()
    assert res["graphs_verified"] == 13


def test_theorem_3_1_complete_graph() -> None:
    res = vq.verify_theorem_3_1_complete_graph()
    assert res["kn_pairs_verified"] == 45


def test_theorem_4_1_qutrit_bipartite() -> None:
    res = vq.verify_theorem_4_1_qutrit_bipartite()
    assert res["kab_pairs_verified"] == 28


def test_theorem_5_1_plateaus_and_d5_window() -> None:
    res = vq.verify_theorem_5_1_plateaus_and_d5_window()
    assert res["k2222_d4_d5_gain"] == 12


def test_theorem_6_1_galois_shifts_and_c6_plateau() -> None:
    res = vq.verify_theorem_6_1_galois_shifts_and_c6_plateau()
    assert res["prism_jump"] == 2
