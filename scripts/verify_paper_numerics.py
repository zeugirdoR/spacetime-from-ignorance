#!/usr/bin/env python3
"""
Complete Symbolic (SymPy) + Numerical Quadrature Verification of All Equations in:
"There Is No Time, Only Uncertainty: Emergent Lorentzian Spacetime, Static
 Horizons, and the Hilbert Action from Unnormalized Bounded Ignorance"

Authors: Carlos C. Rodriguez (crod569@gmail.com) & Antigravity (Google DeepMind)
"""

import json
import os
import numpy as np
import sympy as sp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_JSON = os.path.join(ROOT, "scripts", "numerical_verification_report.json")
trapz_fn = getattr(np, "trapezoid", np.trapz)


def safe_sinc_rad(x: np.ndarray) -> np.ndarray:
    out = np.ones_like(x, dtype=np.float64)
    nz = x != 0.0
    out[nz] = np.sin(x[nz]) / x[nz]
    return out


def verify_all():
    report = {}

    # 1. Exact Static Horizon Line Element ("Little Equation #1", Theorem 4.1)
    t, P, Phi, dtau, dPhi, bQH = sp.symbols("t P Phi dtau dPhi bQH", real=True)
    N = P * (1 - 2 * Phi)
    dN = -2 * P * dPhi
    d2N = -P * bQH
    dt = t * (dtau - 2 * dN / N)
    hess_half = sp.simplify(N**2 * dt**2 + 4 * t * N * dt * dN + t**2 * dN**2 + t**2 * N * d2N)
    target_horizon = t**2 * N * P * ((1 - 2 * Phi) * dtau**2 - 12 * dPhi**2 / (1 - 2 * Phi) - bQH)
    res_horizon = sp.simplify(hess_half - target_horizon)
    assert res_horizon == 0, f"Static horizon residual = {res_horizon}"
    report["thm4_1_static_horizon_residual"] = str(res_horizon)

    # 2A. Exact (1, 3) Cone Gauss-Codazzi Identity ("Little Equation #2", Theorem 4.2a & k=0 cone)
    tt, r, th, ph, k = sp.symbols("tt r th ph k", real=True)
    coords = [tt, r, th, ph]
    g = sp.diag(1, -tt**2 / (1 - k * r**2), -tt**2 * r**2, -tt**2 * r**2 * sp.sin(th)**2)
    ginv = g.inv()

    def chr(rho, mu, nu):
        return sp.simplify(
            sp.Rational(1, 2)
            * sum(
                ginv[rho, lam]
                * (sp.diff(g[lam, mu], coords[nu]) + sp.diff(g[lam, nu], coords[mu]) - sp.diff(g[mu, nu], coords[lam]))
                for lam in range(4)
            )
        )

    Gamma = [[[chr(rho, mu, nu) for nu in range(4)] for mu in range(4)] for rho in range(4)]
    Ric = sp.Matrix(
        [
            [
                sp.simplify(
                    sum(
                        sp.diff(Gamma[rho][nu][mu], coords[rho])
                        - sp.diff(Gamma[rho][rho][mu], coords[nu])
                        + sum(
                            Gamma[rho][rho][lam] * Gamma[lam][nu][mu]
                            - Gamma[rho][nu][lam] * Gamma[lam][rho][mu]
                            for lam in range(4)
                        )
                        for rho in range(4)
                    )
                )
                for nu in range(4)
            ]
            for mu in range(4)
        ]
    )
    R4 = sp.simplify(sum(ginv[mu, mu] * Ric[mu, mu] for mu in range(4)))
    G_cov = sp.Matrix([[sp.simplify(Ric[mu, nu] - sp.Rational(1, 2) * g[mu, nu] * R4) for nu in range(4)] for mu in range(4)])
    G_mix = sp.simplify(ginv * G_cov)
    G_milne = G_cov.subs(k, -1)
    assert G_milne == sp.zeros(4, 4), f"Milne non-zero: {G_milne}"
    report["thm4_2a_milne_k_minus_1_G_mu_nu"] = "0 (exact 4x4 zero matrix)"
    report["thm4_2b_flat_cone_k0_G_mixed"] = [str(G_mix.subs(k, 0)[i, i]) for i in range(4)]

    # 2B. Exact Unrescaled Droplet Hessian Metric at Observation Peak r = 0 (Theorem 4.2b radiation fluid!)
    tc, x1, x2, x3 = sp.symbols("tc x1 x2 x3", real=True)
    cart = [tc, x1, x2, x3]
    F_drop = sp.Rational(1, 2) * tc**2 * (1 - (x1**2 + x2**2 + x3**2) / 2) ** 2
    g_drop = sp.Matrix([[sp.diff(F_drop, c1, c2) for c2 in cart] for c1 in cart])
    subs_origin = {x1: 0, x2: 0, x3: 0}
    g_ser = sp.Matrix(
        [
            [
                sp.series(sp.series(sp.series(g_drop[i, j], x1, 0, 3).removeO(), x2, 0, 3).removeO(), x3, 0, 3).removeO()
                for j in range(4)
            ]
            for i in range(4)
        ]
    )
    g0 = g_ser.subs(subs_origin)
    g0_inv = g0.inv()
    ginv_ser = g0_inv - g0_inv * (g_ser - g0) * g0_inv

    def chr_origin_jet(rho, mu, nu):
        return sp.expand(
            sp.Rational(1, 2)
            * sum(
                ginv_ser[rho, lam]
                * (sp.diff(g_ser[lam, mu], cart[nu]) + sp.diff(g_ser[lam, nu], cart[mu]) - sp.diff(g_ser[mu, nu], cart[lam]))
                for lam in range(4)
            )
        )

    G_jet = [[[chr_origin_jet(rho, mu, nu) for nu in range(4)] for mu in range(4)] for rho in range(4)]
    G_at0 = [[[G_jet[rho][mu][nu].subs(subs_origin) for nu in range(4)] for mu in range(4)] for rho in range(4)]
    Ric_drop0 = sp.Matrix(
        [
            [
                sp.simplify(
                    sum(
                        sp.diff(G_jet[rho][nu][mu], cart[rho]).subs(subs_origin)
                        - sp.diff(G_jet[rho][rho][mu], cart[nu]).subs(subs_origin)
                        + sum(
                            G_at0[rho][rho][lam] * G_at0[lam][nu][mu]
                            - G_at0[rho][nu][lam] * G_at0[lam][rho][mu]
                            for lam in range(4)
                        )
                        for rho in range(4)
                    )
                )
                for nu in range(4)
            ]
            for mu in range(4)
        ]
    )
    R4_drop0 = sp.simplify(sum(g0_inv[mu, mu] * Ric_drop0[mu, mu] for mu in range(4)))
    Gcov_drop0 = sp.Matrix([[sp.simplify(Ric_drop0[mu, nu] - sp.Rational(1, 2) * g0[mu, nu] * R4_drop0) for nu in range(4)] for mu in range(4)])
    Gmix_drop0 = sp.simplify(g0_inv * Gcov_drop0)
    assert R4_drop0 == 0, f"Expected R^(4)(0)=0, got {R4_drop0}"
    assert [sp.simplify(tc**2 * Gmix_drop0[i, i]) for i in range(4)] == [3, -1, -1, -1]
    report["thm4_2b_unrescaled_hessian_R4_at_0"] = str(R4_drop0)
    report["thm4_2b_unrescaled_hessian_G_mixed_at_0"] = [str(Gmix_drop0[i, i]) for i in range(4)]

    # 3. Numerical Quadrature Check of Intrinsic Droplet Expansion on d-Sphere S^d(a) (Theorem 5.2a)
    sphere_checks = []
    s_u = np.linspace(0.0, 1.0, 400001)
    rH_val = 0.04
    a_val = 1.0
    for d_val in [2, 3, 4]:
        for nu_val in [0.25, 0.5, 0.8]:
            R_sphere = d_val * (d_val - 1) / (a_val**2)
            s_phys = rH_val * s_u
            sinc = safe_sinc_rad(s_phys / a_val)
            jac_curved = (sinc ** (d_val - 1)) * (s_u ** (d_val - 1))
            jac_flat = s_u ** (d_val - 1)
            weight = (1.0 - s_u**2) ** (1.0 / nu_val)
            I_curved = trapz_fn(weight * jac_curved, s_u)
            I_flat = trapz_fn(weight * jac_flat, s_u)
            rel_deficit_num = (I_curved - I_flat) / I_flat
            rel_deficit_thm = -nu_val * (rH_val**2) * R_sphere / (6.0 * (d_val * nu_val + 2.0 * nu_val + 2.0))
            rel_err = abs(rel_deficit_num - rel_deficit_thm) / abs(rel_deficit_thm)
            assert rel_err < 5e-4, f"Sphere check failed d={d_val}, nu={nu_val}: {rel_err}"
            sphere_checks.append(
                {
                    "d": d_val,
                    "nu": nu_val,
                    "thm_deficit": rel_deficit_thm,
                    "quadrature_deficit": float(rel_deficit_num),
                    "relative_O_rH2_error": float(rel_err),
                }
            )
    report["thm5_2a_sphere_quadrature_checks"] = sphere_checks

    # 4A. Embedded Submanifolds: Unit Spheres S^d(1) in R^(d+1) (Theorem 5.2b general chordal formula)
    embedded_checks = []
    for d_val in [1, 2, 3, 4]:
        nu_val = 0.5
        R_sub = d_val * (d_val - 1) / (a_val**2)
        H2_sub = (d_val**2) / (a_val**2)
        s_max = 2.0 * a_val * np.arcsin(rH_val / (2.0 * a_val))
        s_grid = np.linspace(0.0, s_max, 400001)
        chord2 = 4.0 * (a_val**2) * (np.sin(s_grid / (2.0 * a_val)) ** 2)
        w_hel = np.maximum(1.0 - chord2 / (rH_val**2), 0.0) ** (1.0 / nu_val)
        jac_sph = (a_val * np.sin(s_grid / a_val)) ** (d_val - 1) if d_val > 1 else np.ones_like(s_grid)
        I_hel = trapz_fn(w_hel * jac_sph, s_grid)
        r_flat = np.linspace(0.0, rH_val, 400001)
        I_flat_d = trapz_fn(((1.0 - (r_flat / rH_val) ** 2) ** (1.0 / nu_val)) * (r_flat ** (d_val - 1)), r_flat)
        rel_shift_num = (I_hel - I_flat_d) / I_flat_d
        rel_shift_thm = nu_val * (rH_val**2) * (H2_sub - 2.0 * R_sub) / (8.0 * (d_val * nu_val + 2.0 * nu_val + 2.0))
        abs_diff = abs(rel_shift_num - rel_shift_thm)
        assert abs_diff < 1e-6, f"Embedded check failed d={d_val}: num={rel_shift_num}, thm={rel_shift_thm}"
        embedded_checks.append(
            {
                "d": d_val,
                "thm_O_rH2": rel_shift_thm,
                "quadrature": float(rel_shift_num),
                "O_rH4_residual": float(abs_diff),
            }
        )
    report["thm5_2b_embedded_sphere_checks"] = embedded_checks

    # 4B. Non-Umbilic Test (II_tracefree != 0) on the Minimal Clifford Torus S^1(sqrt(2)) x S^1(sqrt(2)) subset S_2 subset R^4!
    # Embedding: Psi(u, v) = (sqrt(2) cos(u/sqrt(2)), sqrt(2) sin(u/sqrt(2)), sqrt(2) cos(v/sqrt(2)), sqrt(2) sin(v/sqrt(2)))
    # Notice ||Psi||^2 = 2 + 2 = 4 (lies on the radius-2 Hellinger sphere S_2!), g = du^2 + dv^2 (intrinsic R = 0),
    # minimal in S_2 (H_S = 0), while trace-free ||II_tracefree||^2 = 1/2 != 0!
    # Theorem 5.2b (Eq. 19) predicts at d=2, nu=1/2:
    #   rel_shift = - (1/2) * r_H^2 / (4 * (1 + 1 + 2)) * (0 - 4/8 - 0) = + r_H^2 / 64!
    grid_n = 1201
    lim = rH_val * 1.05
    ug = np.linspace(-lim, lim, grid_n)
    U, V = np.meshgrid(ug, ug, indexing="ij")
    chord2_torus = 8.0 * (np.sin(U / (2.0 * np.sqrt(2.0))) ** 2 + np.sin(V / (2.0 * np.sqrt(2.0))) ** 2)
    w_torus = np.maximum(1.0 - chord2_torus / (rH_val**2), 0.0) ** 2
    I_torus = trapz_fn(trapz_fn(w_torus, ug, axis=1), ug, axis=0)
    I_flat_2d = np.pi * (rH_val**2) / 3.0  # V_{2, 1/2} * r_H^2 = pi * Gamma(3)/Gamma(4) * r_H^2 = (pi/3) r_H^2
    rel_torus_num = (I_torus - I_flat_2d) / I_flat_2d
    rel_torus_thm = (rH_val**2) / 64.0
    rel_torus_err = abs(rel_torus_num - rel_torus_thm) / rel_torus_thm
    assert rel_torus_err < 2e-4, f"Clifford torus non-umbilic check failed: {rel_torus_err}"
    report["thm5_2b_non_umbilic_clifford_torus_in_S2"] = {
        "R": 0.0,
        "H_S_norm_sq": 0.0,
        "II_tracefree_norm_sq": 0.5,
        "thm_O_rH2": rel_torus_thm,
        "quadrature_2D": float(rel_torus_num),
        "relative_error": float(rel_torus_err),
    }

    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print("ALL SYMBOLIC AND NUMERICAL QUADRATURE CHECKS PASSED!")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    verify_all()
