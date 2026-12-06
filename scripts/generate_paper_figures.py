#!/usr/bin/env python3
"""
Generates publication-grade vector PDF figures for:
"There Is No Time, Only Uncertainty: Emergent Lorentzian Spacetime, Static
 Horizons, and the Hilbert Action from Unnormalized Bounded Ignorance"
"""

import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAPER_DIR = os.path.join(ROOT, "paper")
trapz_fn = getattr(np, "trapezoid", np.trapz)


def safe_sinc_rad(x: np.ndarray) -> np.ndarray:
    out = np.ones_like(x, dtype=np.float64)
    nz = x != 0.0
    out[nz] = np.sin(x[nz]) / x[nz]
    return out


def set_style():
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "figure.dpi": 300,
    })


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1))

    # Panel A: The (t, theta) Unnormalized Inference Cone, Milne Hyperbolas, and Horizon Wall
    th = np.linspace(-1.45, 1.45, 400)
    # Null lightcone rays from origin at nu = 1/2 (c = 1): t_tilde = |theta|
    ax1.fill_between(th, np.abs(th), 1.75, color="#eef4fb", alpha=0.85, label=r"Future Causal Interior ($\Delta s^2 \geq 0, c_{1/2}=1$)")
    ax1.plot(th, np.abs(th), color="#1b4f72", lw=1.8, label=r"Null Lightcone ($d\tilde{t} = \pm d\theta_{\mathrm{Info}}$)")

    # Milne K=-1 pseudosphere slices: t_tilde^2 - x^2 = tau_0^2 => y = sqrt(tau_0^2 + sinh^2...)
    # In flat Milne embedding (T = tau cosh chi, X = tau sinh chi):
    chi = np.linspace(-1.15, 1.15, 300)
    for idx, tau0 in enumerate([0.45, 0.80, 1.15]):
        T_m = tau0 * np.cosh(chi)
        X_m = tau0 * np.sinh(chi)
        mask = T_m <= 1.72
        ax1.plot(
            X_m[mask], T_m[mask], ls="--", lw=1.15, color="#2e86c1",
            label=r"Milne $K=-1$ Vacuum Slices ($G^{(4)}_{\mu\nu}=0$)" if idx == 0 else None,
        )

    # Static causal horizon walls 2 * Phi_obs(theta) = 1 at theta = +- r_H (r_H = 0.85)
    rH = 0.85
    ax1.axvspan(-1.45, -rH, color="#fdedec", alpha=0.75)
    ax1.axvspan(rH, 1.45, color="#fdedec", alpha=0.75, label=r"Amputated Exterior ($2\Phi_{\mathrm{obs}} \geq 1, \eta^* = 0$)")
    ax1.axvline(-rH, color="#b03a2e", lw=1.6, ls="-.")
    ax1.axvline(rH, color="#b03a2e", lw=1.6, ls="-.", label=r"Static Horizon $\partial\Theta_H$ ($1 - 2\Phi_{\mathrm{obs}} = 0$)")

    # Normalized slice t = 1
    ax1.axhline(1.0, color="#566573", lw=1.1, ls=":", label=r"Premature Normalization Slice ($t \equiv 1$, no clock)")
    ax1.set_xlim(-1.42, 1.42)
    ax1.set_ylim(0.0, 1.72)
    ax1.set_xlabel(r"Hypothesis Coordinate $\theta$ (Information-Metric Units)")
    ax1.set_ylabel(r"Unnormalized Plausibility Mass Scale $\tilde{t}$")
    ax1.set_title(r"(a) Unnormalized Cone $(t,\theta)$ & Static Horizon")
    ax1.legend(loc="upper right", framealpha=0.92)
    ax1.grid(True, alpha=0.22)

    # Panel B: Misspecification Horizon Extinction (Escort Droplet vs 2003 Student-t Tail)
    u = np.linspace(-1.8, 1.8, 500)
    beta_nu = 1.0
    # Three misspecification levels E_approx: 0.0 (well-specified), 0.55 (stressed), 1.05 (falsified > 1)
    configs = [
        (0.00, "#1e8449", "-", r"Well-specified ($\beta\nu\mathcal{E}_{\mathrm{approx}} = 0$)"),
        (0.55, "#d68910", "-", r"Misspecified ($\beta\nu\mathcal{E}_{\mathrm{approx}} = 0.55$)"),
        (1.05, "#b03a2e", "-", r"Falsified ($\beta\nu\mathcal{E}_{\mathrm{approx}} = 1.05 \Rightarrow \eta^* \equiv 0$)"),
    ]
    for e_app, col, ls, lbl in configs:
        droplet = np.maximum(1.0 - beta_nu * (e_app + 0.5 * u**2), 0.0) ** 2
        ax2.plot(u, droplet, color=col, lw=1.85, ls=ls, label=lbl)
    # Contrast 2003 linear-budget Student-t tail at E_approx = 1.05 (never extinguishes!)
    tail_falsified = (1.0 + beta_nu * (1.05 + 0.5 * u**2)) ** (-2.0)
    ax2.plot(u, tail_falsified, color="#6c3483", lw=1.5, ls="--", label=r"2003 Linear Tail at $\beta\nu\mathcal{E}_{\mathrm{approx}}=1.05$ ($>0$ everywhere)")

    ax2.set_xlim(-1.8, 1.8)
    ax2.set_ylim(-0.04, 1.08)
    ax2.set_xlabel(r"Geodesic Offset $\theta - \hat{\theta}$ on Model $\mathcal{M}$")
    ax2.set_ylabel(r"Unnormalized Plausibility Profile $\eta^*(\theta)$ ($\nu = 1/2$)")
    ax2.set_title(r"(b) Pythagorean Misspecification & Horizon Extinction")
    ax2.legend(loc="upper right", framealpha=0.92)
    ax2.grid(True, alpha=0.22)

    fig.tight_layout()
    out_path = os.path.join(PAPER_DIR, "fig1_droplet_cone_horizon.pdf")
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out_path}")


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))

    # Panel A: Exact Verification of Intrinsic Hilbert Deficit across nu in (0.08, 1.0) and d in {2, 3, 4}
    nu_curve = np.linspace(0.06, 1.0, 200)
    rH = 0.04
    a = 1.0
    palette = {2: "#1f618d", 3: "#117a65", 4: "#b03a2e"}
    s_u = np.linspace(0.0, 1.0, 150001)
    nu_pts = [0.15, 0.30, 0.50, 0.70, 0.90]

    for d_val in [2, 3, 4]:
        R_sph = d_val * (d_val - 1) / (a**2)
        # Normalized curvature coefficient C(d, nu) = - (t_nu / t_flat - 1) / (R * r_H^2) = nu / (6 * (d*nu + 2*nu + 2))
        c_theory = nu_curve / (6.0 * (d_val * nu_curve + 2.0 * nu_curve + 2.0))
        ax1.plot(nu_curve, c_theory, color=palette[d_val], lw=1.8, label=rf"Theorem 6A ($d={d_val}$): $\frac{{\nu}}{{6({d_val+2}\nu + 2)}}$")

        num_vals = []
        for nv in nu_pts:
            s_phys = rH * s_u
            sinc = safe_sinc_rad(s_phys / a)
            w = (1.0 - s_u**2) ** (1.0 / nv)
            Ic = trapz_fn(w * (sinc ** (d_val - 1)) * (s_u ** (d_val - 1)), s_u)
            If = trapz_fn(w * (s_u ** (d_val - 1)), s_u)
            c_num = -((Ic - If) / If) / (R_sph * (rH**2))
            num_vals.append(c_num)
        ax1.scatter(nu_pts, num_vals, color=palette[d_val], s=28, zorder=5, marker="o")

    ax1.axvline(0.5, color="#566573", ls=":", lw=1.1, label=r"Self-Dual $\nu = 1/2$ ($c_{4,1/2} = 1/60$)")
    ax1.scatter([], [], color="black", s=28, label=r"Exact Quadrature on $S^d$ ($r_H = 0.04$)")
    ax1.set_xlabel(r"Escort / Horizon Hardness Exponent $\nu$")
    ax1.set_ylabel(r"Hilbert Curvature Coefficient $c_{d,\nu}$ in $-\,c_{d,\nu} R(x_0) r_H^2$")
    ax1.set_title(r"(a) Intrinsic Droplet Deficit $\to \int R\sqrt{|g|}\,d^dx$")
    ax1.legend(loc="upper left", framealpha=0.92)
    ax1.grid(True, alpha=0.22)

    # Panel B: Scaling of Embedded Hellinger Submanifold Shift vs r_H on S^1, S^2, S^3, S^4 at nu = 1/2
    rH_grid = np.linspace(0.02, 0.22, 12)
    emb_colors = {1: "#7d3c98", 2: "#2e86c1", 3: "#1e8449", 4: "#b03a2e"}
    for d_val in [1, 2, 3, 4]:
        R_sub = d_val * (d_val - 1)
        H2_sub = d_val**2
        # Theory O(r_H^2) curve: (1/2)*rH^2*(H2 - 2R) / (8*(d/2 + 3))
        rH_fine = np.linspace(0.0, 0.23, 200)
        th_shift = 0.5 * (rH_fine**2) * (H2_sub - 2.0 * R_sub) / (8.0 * (0.5 * d_val + 3.0))
        lbl = rf"$S^{d_val} \subset \mathbb{{R}}^{d_val+1}$ ($\|H\|^2 - 2R = {H2_sub - 2*R_sub:+d}$)"
        ax2.plot(rH_fine, 1e4 * th_shift, color=emb_colors[d_val], lw=1.75, label=lbl)

        q_pts = []
        for rv in rH_grid:
            s_max = 2.0 * np.arcsin(rv / 2.0)
            sg = np.linspace(0.0, s_max, 60001)
            chord2 = 4.0 * (np.sin(sg / 2.0) ** 2)
            wh = np.maximum(1.0 - chord2 / (rv**2), 0.0) ** 2
            js = np.sin(sg) ** (d_val - 1) if d_val > 1 else np.ones_like(sg)
            Ih = trapz_fn(wh * js, sg)
            rf = np.linspace(0.0, rv, 60001)
            If = trapz_fn(((1.0 - (rf / rv) ** 2) ** 2) * (rf ** (d_val - 1)), rf)
            q_pts.append(1e4 * (Ih - If) / If)
        ax2.scatter(rH_grid, q_pts, color=emb_colors[d_val], s=22, zorder=5)

    ax2.axhline(0.0, color="black", lw=0.7, alpha=0.5)
    ax2.set_xlabel(r"Droplet Horizon Radius $r_H = \sqrt{2/(\beta\nu)}$")
    ax2.set_ylabel(r"Relative Shift $(t_{1/2}^{\mathrm{Hel}} / t_{1/2}^{\mathrm{flat}} - 1) \times 10^4$")
    ax2.set_title(r"(b) Embedded Hellinger Submanifolds (Theorem 6B)")
    ax2.legend(loc="lower left", framealpha=0.92)
    ax2.grid(True, alpha=0.22)

    fig.tight_layout()
    out_path = os.path.join(PAPER_DIR, "fig2_curvature_deficit_verification.pdf")
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out_path}")


if __name__ == "__main__":
    set_style()
    make_fig1()
    make_fig2()
