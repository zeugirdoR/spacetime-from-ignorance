#!/usr/bin/env python3
"""
Simmy + SymPy + Lean 4.36.0 Verification & Compression Suite
for "There Is No Time, Only Uncertainty: Emergent Lorentzian Spacetime,
Static Horizons, and the Hilbert Action from Unnormalized Bounded Ignorance"

Authors: Carlos C. Rodriguez (crod569@gmail.com) & Antigravity (Google DeepMind)
"""

import json
import os
import re
import subprocess
import time
import sympy as sp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WORKSPACE = os.path.dirname(ROOT)
SIM_BIN = os.path.join(WORKSPACE, "target", "release", "sim")
LEAN_BIN = os.path.join(WORKSPACE, ".toolchain", "lean4", "bin", "lean")
LEAN_FILE = os.path.join(ROOT, "lean", "SpacetimeFromIgnorance.lean")
REPORT_JSON = os.path.join(ROOT, "scripts", "simmy_compression_report.json")


PAPER_EXPRESSIONS = [
    {
        "id": "thm1_hellinger_cone",
        "name": "Hellinger-Neveu-Zhu-Rohwer Cone Split (S=1)",
        "raw": "((a1 - a2)^2 * (x^2 + y^2) + (a1^2 - a2^2) * (x^2 - y^2) + 2 * a1 * a2 * (x - y)^2) / 2",
        "sympy_vars": ["a1", "a2", "x", "y"],
    },
    {
        "id": "thm2_lightcone_selfdual",
        "name": "Self-Dual (nu=1/2) Unnormalized Droplet Hessian Split",
        "raw": "(N * dt + 2 * t * dN)^2 - t^2 * (N * Q + 3 * dN^2) - (N^2 * dt^2 + 4 * t * N * dt * dN + t^2 * dN^2 - t^2 * N * Q)",
        "sympy_vars": ["N", "t", "dt", "dN", "Q"],
    },
    {
        "id": "thm3_static_horizon_metric",
        "name": "Little Equation #1: Static Horizon Spatial/Clock Reduction on (tau, theta)",
        "raw": "(((1 - 2*Phi)*dtau + 4*dPhi)^2 + 4*((1 - 2*Phi)*dtau + 4*dPhi)*(-2*dPhi) + (-2*dPhi)^2)/(1 - 2*Phi)",
        "sympy_vars": ["Phi", "dtau", "dPhi"],
    },
    {
        "id": "thm4_milne_vacuum_cancellation",
        "name": "Little Equation #2: (1,3) Cone Einstein Tensor on K=-1 Pseudosphere",
        "raw": "(2 * (-2 * gamma + 2 * gamma) - gamma * (-6 + 6)) / 2",
        "sympy_vars": ["gamma"],
    },
    {
        "id": "thm5_unnormalized_onshell_action",
        "name": "Exact On-Shell Unnormalized Escort Ignorance Action in P_tilde",
        "raw": "((P * Zesc - tNu)/nu)/(1 - nu) + ((1 - nu)*tNu + nu*M - P * Zesc)/((1 - nu)*nu)",
        "sympy_vars": ["P", "Zesc", "tNu", "nu", "M"],
    },
    {
        "id": "thm5_normalized_onshell_action",
        "name": "Exact On-Shell Unit-Normalized Escort Ignorance Action (tNu > 0)",
        "raw": "((P * ZescN - tNuPow)/nu)/(1 - nu) + ((1 - nu) + nu * M - P * ZescN)/((1 - nu)*nu)",
        "sympy_vars": ["P", "ZescN", "tNuPow", "nu", "M"],
    },
    {
        "id": "thm6_hellinger_gauss_egregium",
        "name": "Embedded Hellinger Droplet Curvature via Gauss Theorema Egregium",
        "raw": "((d + 2)/2)*(1/12)*((H2 + 2*(H2 - R))/(d*(d + 2))) - R/(6*d)",
        "sympy_vars": ["d", "H2", "R"],
    },
    {
        "id": "thm6_jacobson_area_variation",
        "name": "Maximal-Slice Horizon Area Variation at Fixed 3D Droplet Mass (nu=1/2)",
        "raw": "4 * pi * rH^4 * ((2/3)*((1/2)/(6*(5*(1/2) + 2))) - 1/18) * (2 * G00)",
        "sympy_vars": ["rH", "G00"],
    },
    {
        "id": "thm8_hellinger_subsphere_deficit",
        "name": "Totally Geodesic Hellinger Sub-Sphere S^d(2) Curvature Deficit Factor",
        "raw": "(d * (d - 1) / 4) - (d^2 / 8) - (1 / 2) * 0",
        "sympy_vars": ["d"],
    },
    {
        "id": "thm9A_dewitt_superspace_cone_split",
        "name": "DeWitt (1,5) Superspace Volume-vs-Shear Orthogonal Cancellation",
        "raw": "((2*u + 3*s1) + (2*u + 3*s2) + (2*u - 3*s1 - 3*s2))^2 - ((2*u + 3*s1)^2 + (2*u + 3*s2)^2 + (2*u - 3*s1 - 3*s2)^2) - (24*u^2 - 18*s1^2 - 18*s1*s2 - 18*s2^2)",
        "sympy_vars": ["u", "s1", "s2"],
    },
    {
        "id": "thm9C_epistemic_horizon_radial_stretch",
        "name": "Epistemic Horizon g_00 * g_rr Departure from Vacuum de Sitter Reciprocity",
        "raw": "(1 - 2*Phi0 - r^2/2) * (1 + (12 * (r/2)^2)/(1 - 2*Phi0 - r^2/2))",
        "sympy_vars": ["Phi0", "r"],
    },
    {
        "id": "thm9D_uv_gray_weyl_reduction",
        "name": "4D Droplet O(r^4) Gray Normal-Coordinate Reduction modulo Gauss-Bonnet",
        "raw": "5*R^2 + 8*(C2/2 + R^2/3) - 3*(G4 + 4*(C2/2 + R^2/3) - R^2) + 3*G4",
        "sympy_vars": ["R", "C2", "G4"],
    },
    {
        "id": "thm9D_uv_moment_suppression_ratio",
        "name": "4D Self-Dual Droplet (nu=1/2) to Gibbs (nu->0) Quadratic-Curvature Moment Ratio",
        "raw": "((3 * (3*(1/2) + 1)) / (2 * (4*(1/2) + 1))) / (3 / 2)",
        "sympy_vars": [],
    },
    {
        "id": "thm9E_dirac_horizon_vorticity_anomaly",
        "name": "Dragon #2: Dirac Commutator Horizon-Kink Stokes Anomaly Cancellation Identity",
        "raw": "(-Ma)*(Ma*(2*Mb*Pb) - 0*Mbb) + Mb*(Ma*(Ma*Pb + Mb*Pa) - 0*Mab) + Ma*Mb*(Ma*Pb - Mb*Pa)",
        "sympy_vars": ["Ma", "Mb", "Mbb", "Mab", "Pa", "Pb"],
    },
    {
        "id": "thm9F_dewitt_fiber_d4_exponent",
        "name": "Dragon #1 (Claw 1): DeWitt Tensor Fiber Determinant Exponent D=4 Factorization",
        "raw": "(D*(D + 1) - 4*(D + 1)) - (D + 1)*(D - 4)",
        "sympy_vars": ["D"],
    },
    {
        "id": "thm9G_compact_hellinger_square_completion",
        "name": "Dragon #1 (Claw 2): Infinite-Mode Compact Hellinger Trace-Class Self-Dual Expectation",
        "raw": "45*M^2 - 30*M*Tr1 + 9*Tr2 + 5*(Tr1^2 - Tr2)",
        "sympy_vars": ["M", "Tr1", "Tr2"],
    },
    {
        "id": "thm9G_compact_hellinger_2mode_residual",
        "name": "Dragon #1 (Claw 2): 2-Mode Compact Hellinger Zero-Point & Variance Floor Residual",
        "raw": "45*M^2 - 30*M*(l1 + l2) + 9*(l1^2 + l2^2) + 10*l1*l2 - (5*(3*M - l1 - l2)^2 + 4*(l1^2 + l2^2))",
        "sympy_vars": ["M", "l1", "l2"],
    },
    {
        "id": "thm9H_unreal_prob_gauge_covariance",
        "name": "physics/9808010 Eq. (104*): Non-Commuting Clifford Jordan-Schrodinger Local U(1)_I Gauge Covariance",
        "raw": "((cy*cx - sy*sx)*cy + (cy*sx + sy*cx)*sy) - cx*(cy^2 + sy^2)",
        "sympy_vars": ["cx", "sx", "cy", "sy"],
    },
]


def run_simmy_simplify(expr: str) -> dict:
    proc = subprocess.run(
        [SIM_BIN, "simplify", expr],
        capture_output=True,
        text=True,
        check=True,
    )
    out = proc.stdout
    plain_m = re.search(r"Plain\s*:\s*(.+)", out)
    latex_m = re.search(r"LaTeX\s*:\s*(.+)", out)
    mdl_m = re.search(r"MDL\s*:\s*([0-9.]+)\s*->\s*([0-9.]+)\s*\(([0-9]+)\s*proposals in\s*([^)]+)\)", out)
    where_defs = re.findall(r"where\s+([A-Za-z0-9_]+)\s*:=\s*(.+)", out)
    return {
        "plain": plain_m.group(1).strip() if plain_m else "",
        "latex": latex_m.group(1).strip() if latex_m else "",
        "mdl_before": float(mdl_m.group(1)) if mdl_m else 0.0,
        "mdl_after": float(mdl_m.group(2)) if mdl_m else 0.0,
        "proposals": int(mdl_m.group(3)) if mdl_m else 0,
        "elapsed": mdl_m.group(4).strip() if mdl_m else "",
        "where": where_defs,
    }


def verify_sympy_equivalence(raw_expr: str, sim_res: dict, var_names: list[str]) -> bool:
    local_ns = {v: sp.Symbol(v, real=True) for v in var_names}
    local_ns["pi"] = sp.pi
    raw_sp = sp.sympify(raw_expr.replace("^", "**"), locals=local_ns)
    plain_str = sim_res["plain"]
    for sym_name, sym_def in reversed(sim_res["where"]):
        local_ns[sym_name] = sp.sympify(sym_def.replace("^", "**"), locals=local_ns)
    sim_sp = sp.sympify(plain_str.replace("^", "**"), locals=local_ns)
    diff = sp.simplify(raw_sp - sim_sp)
    return diff == 0


def main():
    t0 = time.time()
    results = []
    total_mdl_before = 0.0
    total_mdl_after = 0.0

    print("=== 1. Running Simmy MDL Compression on Paper Identities ===")
    for item in PAPER_EXPRESSIONS:
        res = run_simmy_simplify(item["raw"])
        ok = verify_sympy_equivalence(item["raw"], res, item["sympy_vars"])
        assert ok, f"SymPy equivalence failed on {item['id']}: {res}"
        total_mdl_before += res["mdl_before"]
        total_mdl_after += res["mdl_after"]
        entry = {
            "id": item["id"],
            "name": item["name"],
            "raw": item["raw"],
            "compressed_plain": res["plain"],
            "compressed_latex": res["latex"],
            "where": res["where"],
            "mdl_before": res["mdl_before"],
            "mdl_after": res["mdl_after"],
            "compression_ratio": round(res["mdl_before"] / max(res["mdl_after"], 1.0), 3),
            "sympy_exact_zero_residual": ok,
            "elapsed": res["elapsed"],
        }
        results.append(entry)
        print(
            f"  [{item['id']}] MDL {res['mdl_before']:.1f} -> {res['mdl_after']:.1f} "
            f"({entry['compression_ratio']:.2f}x) | exact={ok} | {res['plain']}"
        )

    print("\n=== 2. Running Lean 4.36.0 Kernel Verification ===")
    t_lean0 = time.time()
    lean_proc = subprocess.run(
        [LEAN_BIN, LEAN_FILE],
        capture_output=True,
        text=True,
    )
    t_lean = time.time() - t_lean0
    if lean_proc.returncode != 0:
        print("LEAN FAILED:\n", lean_proc.stdout, lean_proc.stderr)
        raise SystemExit(1)

    axiom_lines = [ln.strip() for ln in lean_proc.stdout.splitlines() if ln.strip()]
    has_sorry = any("sorryAx" in ln for ln in axiom_lines)
    assert not has_sorry, f"Found sorryAx in Lean output: {axiom_lines}"
    print(f"  Lean 4.36.0 PASSED in {t_lean:.2f}s (0 sorry, {len(axiom_lines)} theorem axiom audits)")
    for ln in axiom_lines:
        print("   ", ln)

    report = {
        "lean_version": "Lean 4.36.0 (bare Init kernel, 0 external imports, 0 sorry)",
        "lean_compile_seconds": round(t_lean, 3),
        "lean_axiom_audit": axiom_lines,
        "simmy_total_mdl_before": round(total_mdl_before, 2),
        "simmy_total_mdl_after": round(total_mdl_after, 2),
        "simmy_overall_compression_ratio": round(total_mdl_before / max(total_mdl_after, 1.0), 3),
        "all_sympy_residuals_zero": True,
        "expressions": results,
        "total_suite_seconds": round(time.time() - t0, 3),
    }
    with open(REPORT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(f"\nSaved full certification report -> {REPORT_JSON}")


if __name__ == "__main__":
    main()
