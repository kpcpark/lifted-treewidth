"""Pytest verification suite for LiftedTreewidth (pure-stdlib Zero-Float exact arithmetic)."""

from __future__ import annotations

import ast
from fractions import Fraction
import io
import json
import math
from pathlib import Path
import sys
import tokenize
from typing import Any

import pytest

VERIFY_DIR = Path(__file__).resolve().parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

from verify_lifted_treewidth import (  # noqa: E402
    EXPECTED_MATHLIB_REV,
    EXPECTED_PACKAGE_NAME,
    MASTER_THEOREMS,
    MODULE_MANIFEST,
    OPEN_BOUNDARIES,
    REPO_ROOT,
    STATEMENT_ONLY_IMPORTS,
    build_g_delta,
    build_g_hub,
    build_star_leaf_carry_trace,
    elim_order_to_tree_decomp,
    elim_width,
    eval_constraint,
    exact_tw,
    make_crit_hub_step_instance,
    make_g_kr,
    make_hk,
    make_local_barrier_graph,
    make_star,
    node_eq_residual,
    root_eval,
    run_all_checks,
    run_egl,
    simulate_carry_trace,
    solve_unique_aux,
    validate_and_build_lift,
    verify_minor_clique,
    verify_minor_general,
    verify_tree_decomposition,
)

ALLOWED_ENGINE_IMPORTS = frozenset(
    {
        "__future__",
        "collections",
        "dataclasses",
        "fractions",
        "hashlib",
        "itertools",
        "json",
        "math",
        "pathlib",
        "random",
        "re",
        "time",
        "typing",
    }
)
FORBIDDEN_FLOAT_NAMES = frozenset({"float", "complex", "round"})
FORBIDDEN_FLOAT_MATH_ATTRS = frozenset({"exp", "log", "sin", "cos", "sqrt", "inf", "nan", "pi", "e"})


@pytest.fixture(scope="module")
def audit_report() -> dict[str, Any]:
    """Run all exact Zero-Float mathematical checks and static Lean 4.36.0 manifest audit."""
    return run_all_checks(repo_root=REPO_ROOT)


def _collect_import_roots(py_path: Path) -> set[str]:
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                roots.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            roots.add(node.module.split(".")[0])
    return roots


def _assert_no_float_values(obj: Any, path: str = "$") -> None:
    assert type(obj).__name__ not in ("float", "complex"), (
        f"Float/complex found in JSON report at {path}: {obj!r}"
    )
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_float_values(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            _assert_no_float_values(v, f"{path}[{idx}]")


def test_01_pure_stdlib_zero_float_ast_and_readability() -> None:
    """Verify pure-stdlib isolation, strict Zero-Float AST hygiene, and zero semicolon packing."""
    engine_path = VERIFY_DIR.joinpath("verify_lifted_treewidth.py")
    engine_text = engine_path.read_text(encoding="utf-8")
    for tok in tokenize.generate_tokens(io.StringIO(engine_text).readline):
        if tok.type == tokenize.OP and tok.string == ";":
            raise AssertionError(f"Semicolon packing at verify_lifted_treewidth.py:{tok.start[0]}")

    engine_roots = _collect_import_roots(engine_path)
    assert engine_roots.issubset(ALLOWED_ENGINE_IMPORTS), engine_roots - ALLOWED_ENGINE_IMPORTS

    for py_path in (engine_path, VERIFY_DIR.joinpath("test_verify.py")):
        src = py_path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(py_path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant):
                assert type(node.value).__name__ not in ("float", "complex"), (
                    f"Float/complex literal in {py_path.name}:{node.lineno}: {node.value!r}"
                )
            assert not isinstance(node, ast.Div), (
                f"True-division '/' operator in {py_path.name}:{getattr(node, 'lineno', '?')}"
            )
            if isinstance(node, ast.Name):
                assert node.id not in FORBIDDEN_FLOAT_NAMES, (
                    f"Forbidden float helper {node.id!r} in {py_path.name}:{node.lineno}"
                )
            if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "math":
                assert node.attr not in FORBIDDEN_FLOAT_MATH_ATTRS, (
                    f"Float math.{node.attr} in {py_path.name}:{node.lineno}"
                )


def test_02_manifest_15_modules_and_static_lean_purity(audit_report: dict[str, Any]) -> None:
    """Verify 15-module Lean 4.36.0 manifest, SHA-256 parity, Statement purity, and 5 open boundaries."""
    assert len(MODULE_MANIFEST) == 15
    assert len(STATEMENT_ONLY_IMPORTS) == 8
    assert len(MASTER_THEOREMS) == 6
    assert len(OPEN_BOUNDARIES) == 5

    lean = audit_report["lean_static_audit"]
    assert lean["passed"] is True, lean["violations"]
    assert lean["violations"] == []
    assert lean["module_count"] == 15
    assert lean["mathlib_manifest"]["inputRev"] == "v4.36.0"
    assert lean["mathlib_manifest"]["rev"] == EXPECTED_MATHLIB_REV

    stmt = lean["statement_module_purity"]
    assert stmt["lines"] <= 1000
    assert stmt["bytes"] <= 102400
    assert stmt["import_count"] == 8
    assert stmt["exact_imports"] is True
    assert stmt["mathlib_only_imports"] is True
    assert stmt["has_prop_specs"] is True
    assert stmt["zero_proofs"] is True

    review_guide = REPO_ROOT.joinpath("REVIEW_GUIDE.md").read_text(encoding="utf-8")
    assert stmt["sha256"] in review_guide, "Full Statement.lean SHA-256 missing in REVIEW_GUIDE.md"
    assert EXPECTED_PACKAGE_NAME == "lifted_treewidth"


def test_03_main_thm1_open_problem_1_gkr_qindep_hk(audit_report: dict[str, Any]) -> None:
    """Verify Main Thm 1: G_{k,r}, Q=Kbar_3 path TD width 2k+1, and sharp H_k / H_k^{+1}."""
    t1 = audit_report["checks"]["MainThm1_OpenProblem1_Gkr_QIndep_Hk"]
    assert t1["status"] == "PASS" and t1["passed"] is True
    assert t1["gkr_verified"] == {
        "G(1,0)": [3, 4, 4],
        "G(1,1)": [4, 5, 5],
        "G(2,0)": [4, 6, 6],
        "G(2,1)": [5, 7, 7],
        "G(3,0)": [5, 8, 8],
    }
    assert t1["q_indep_path_td"] == {
        "k=1": [3, 3],
        "k=2": [4, 5],
        "k=3": [5, 7],
        "k=4": [6, 9],
    }
    assert t1["hk_verified"] == {
        "H_2": [2, 3],
        "H_2+1": [3, 4],
        "H_3": [3, 5],
        "H_3+1": [4, 6],
        "H_4": [4, 7],
    }


def test_04_main_thm2_gcl_phase_transition_and_local_barrier(audit_report: dict[str, Any]) -> None:
    """Verify Main Thm 2: GCL bounds, k=1 witnesses, localBarrierGraph=8, and critHubStep=8."""
    t2 = audit_report["checks"]["MainThm2_GCL_PhaseTransition_LocalBarrier"]
    assert t2["status"] == "PASS" and t2["passed"] is True
    assert t2["w0_width"] == 0 and t2["w1_bound_verified"] is True
    assert t2["k1_attainment"] == {"w=1": [1, 2], "w=2": [2, 3], "w=3": [3, 4]}
    assert t2["gcl_stress_cases"] == 156
    assert t2["gcl_stress_regimes"]["w=2,k=2..5"]["max_gcl"] <= 3
    assert t2["gcl_stress_regimes"]["w=3,k=2..4"]["max_gcl"] <= 5
    assert t2["local_barrier_tw"] == 8 and t2["local_barrier_median_bag_lb"] == 9
    assert t2["crit_hub_step"] == {"hub_elim_width": 4, "alg1_min_24_perms": 8, "gcl_width": 8}


def test_05_main_thm3_open_problem_2_stars_and_online_carry_trace(audit_report: dict[str, Any]) -> None:
    """Verify Main Thm 3: star optimal width k+2, Alg.1/GCL min(m+1, 2k), and strict CarryState."""
    t3 = audit_report["checks"]["MainThm3_OpenProblem2_Stars_OnlineCarryTrace"]
    assert t3["status"] == "PASS" and t3["passed"] is True
    stars = t3["stars_verified"]
    assert stars["K_{1,5}_k2"]["w_star"] == 4 and stars["K_{1,5}_k2"]["alg1_min"] == 4
    assert stars["K_{1,7}_k3"]["w_star"] == 5 and stars["K_{1,7}_k3"]["alg1_min"] == 6
    assert stars["K_{1,11}_k3"]["w_star"] == 5 and stars["K_{1,11}_k3"]["alg1_min"] == 6
    assert stars["K_{1,7}_k4"]["w_star"] == 6 and stars["K_{1,7}_k4"]["alg1_min"] == 8
    assert stars["K_{1,9}_k4"]["w_star"] == 6 and stars["K_{1,9}_k4"]["alg1_min"] == 8
    assert stars["K_{1,11}_k5"]["w_star"] == 7 and stars["K_{1,11}_k5"]["alg1_min"] == 10

    gc, cons = make_star(5, 2)
    trees, valid_actions = build_star_leaf_carry_trace(5, 2)
    leaves = {f"l{i}" for i in range(5)}

    bad_self = list(valid_actions)
    bad_self[2] = ("carry", 0, 0, ("var", "l0"))
    with pytest.raises(ValueError, match="Self-carry"):
        simulate_carry_trace(gc, cons, trees, bad_self, leaf_targets=leaves)

    bad_strand = [a for a in valid_actions if a != ("carry", 0, 0, ("var", "l1"))]
    with pytest.raises(ValueError, match="Stranded active sum"):
        simulate_carry_trace(gc, cons, trees, bad_strand, leaf_targets=leaves)

    bad_early_aux = [valid_actions[0], ("emitAux", 0, 0)] + valid_actions[1:]
    with pytest.raises(ValueError, match="emitAux before consumption"):
        simulate_carry_trace(gc, cons, trees, bad_early_aux, leaf_targets=leaves)

    bad_batch = [valid_actions[0], valid_actions[1], ("createNode", 0, 1, [2], [0], ("var", "l1"))]
    with pytest.raises(ValueError, match="openVar"):
        simulate_carry_trace(gc, cons, trees, bad_batch, leaf_targets=leaves)

    bad_nonleaf = list(valid_actions)
    bad_nonleaf[2] = ("carry", 0, 0, ("var", "c"))
    with pytest.raises(ValueError, match="IsOneChildLeafCarry"):
        simulate_carry_trace(gc, cons, trees, bad_nonleaf, leaf_targets=leaves)


def test_06_main_thm4_prop9_bag_tied_sos_sdp_and_nv1_nv5(audit_report: dict[str, Any]) -> None:
    """Verify Main Thm 4: Prop. 9, NV5 bag-tied Eq. (16) SOS, SDP separation, and NV1-NV5."""
    t4 = audit_report["checks"]["MainThm4_Prop9_BagTiedSOS_SDP_NV1_NV5"]
    assert t4["status"] == "PASS" and t4["passed"] is True
    assert t4["prop9_telescoping_checks"] == 50
    assert t4["nv5_sos_identity_checks"] == 25
    assert t4["nv5_feasible_checks"] == 25
    assert t4["nv5_max_bag_size"] == 7
    assert t4["sdp_grid_checks"] == 120
    nvw = t4["nv_witnesses"]
    assert nvw["NV1_G20"] == [4, 6]
    assert nvw["NV2_G30"] == [5, 8]
    assert nvw["NV3_Hk"] == {"H_2": [2, 3], "H_3": [3, 5], "H_2+1": [3, 4]}
    assert nvw["NV4_Stars"] == {"K_{1,11}_k3": [4, 5, 6], "K_{1,7}_k4": [5, 6, 8]}
    assert nvw["NV5_G20_SOS_SDP"] == {"max_bag_size": 7, "hub_psd_block": 21, "lift_psd_block": 36}


def test_07_direct_api_spot_checks_and_zero_float_json_report(audit_report: dict[str, Any]) -> None:
    """Direct API spot checks across exported primitives and Zero-Float JSON serialization check."""
    gc2, c2 = make_g_kr(2, 0, q_clique=True)
    gh2 = build_g_hub(gc2, c2)
    gd2 = build_g_delta(gc2, c2)
    assert exact_tw(gh2)[0] == 4 and exact_tw(gd2)[0] == 6

    trees2 = {j: ({0: ([c2[j][0], c2[j][1]], []), 1: ([c2[j][2]], [0])}, 1) for j in range(2)}
    gl2 = validate_and_build_lift(gc2, c2, trees2)
    ord2 = [("s", 0, 0), ("s", 1, 0), "q1", "c0", "c1", "a0", "a1", "b0", "b1", "q2", "q3"]
    assert elim_width(gl2, ord2) == 6
    td_e, td_b = elim_order_to_tree_decomp(gl2, ord2)
    assert verify_tree_decomposition(gl2, td_e, td_b) == 6
    bmap2 = {v: {v} for v in gd2}
    bmap2["c0"] = {"c0", ("s", 0, 0)}
    bmap2["c1"] = {"c1", ("s", 1, 0)}
    assert verify_minor_general(gd2, gl2, bmap2) == 9

    ghk, chk = make_hk(2, 0)
    assert verify_minor_clique(build_g_hub(ghk, chk), [{"a0"}, {"a1"}, {"b0", "b1", ("hub", 0), ("hub", 1)}]) == 3

    g_lb = make_local_barrier_graph()
    assert elim_width(g_lb, [0, 5, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]) == 8
    gc_cr, c_cr = make_crit_hub_step_instance()
    pi_cr = [0, 1, 2, 3, ("hub", 0), 4, 5, 6, 7, ("hub", 1), ("hub", 2), ("hub", 3), ("hub", 4)]
    assert run_egl(gc_cr, c_cr, pi_cr, "grouped_close_last")[0] == 8

    x_pt = {v: Fraction(idx + 1, 3) for idx, v in enumerate(sorted(gc2.keys()))}
    s_star = solve_unique_aux(c2, trees2, x_pt)
    assert node_eq_residual(trees2, 0, 0, x_pt, s_star) == Fraction(0)
    assert root_eval(trees2, 0, x_pt, s_star) == eval_constraint(c2[0], x_pt)
    assert math.comb(7, 2) == 21 < 36 == math.comb(9, 2)

    assert audit_report["status"] == "PASS"
    assert audit_report["passed"] is True
    assert audit_report["max_abs_error"] == "0"
    assert audit_report["checks_passed"] == 4
    assert audit_report["checks_total"] == 4
    assert isinstance(audit_report["wall_time_ms"], int)
    _assert_no_float_values(audit_report)

    decoded = json.loads(json.dumps(audit_report))
    assert decoded["status"] == "PASS" and decoded["max_abs_error"] == "0"
    _assert_no_float_values(decoded)
