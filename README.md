# There Is No Time, Only Uncertainty (`spacetime-from-ignorance`)

**Emergent Lorentzian Spacetime, Static Causal Horizons, and the Hilbert Action from Unnormalized Bounded Ignorance**

**Authors:** Carlos C. Rodríguez (`crod569@gmail.com`, [omega0.xyz](https://omega0.xyz)) & Antigravity (Google DeepMind)  
**Date:** December 2026

---

## Overview

This repository contains the complete co-authored manuscript, standalone **Lean 4.36.0** bare-kernel proofs (`Init` only, `0` external dependencies, `0` custom axioms, `0` `sorry`), **`Simmy`** Minimum Description Length (MDL) algebraic compressions, symbolic/quadrature verification scripts, and the static **`omega0.xyz`** interactive research portal.

### Core Mathematical Results Certified Here

1. **Hellinger–Neveu–Zhu–Rohwer Cone & Hestenes `STA` Volume Phase (`Theorem 2.1`, Lean `theorem1A` & `theorem1B`)**:
   - Orthogonal cone decomposition of $I_{1/2}$ on unnormalized finite measures $\tilde{\mu} = t\,p_\theta \in \tilde{\mathcal{P}}(\mathcal{X})$, with $ds^2_{\tilde{\mathcal{P}}} = \|d\psi\|_{L_2}^2 = 2\,I_{1/2}(\tilde{\mu} : \tilde{\mu}+d\tilde{\mu}) = dt^2/t + t\,ds^2_{\mathrm{Info}}(\theta)$.
   - Exact $16$-component associative Hestenes Space-Time Algebra $\mathrm{STA} = \mathcal{C}\ell(1, 3)$ proof (`4,096`-triple Clifford cocycle associativity, generator squares & anticommutators) that the unit $4$-volume pseudoscalar $I = \gamma_0\gamma_1\gamma_2\gamma_3$ satisfies $I^2 = -1$, anticommutes with spacetime basis vectors, and commutes with every $8$-parameter even spinor $\psi \in \mathcal{C}\ell^+(1, 3)$.
2. **Universal `(1, d)` Emergent Lightcone & No-Go Boundaries (`Theorem 3.1`, Lean `theorem2A`–`2C`)**:
   - Exact covariant Lorentzian Sylvester signature $(1, d)$ and causal speed $c_\nu = \sqrt{(1-\nu)/\nu}$ ($c_{1/2} = 1$) of $F_\nu(t, \theta) = \nu(t\,N(\theta))^{1/\nu}$ on any locally concave survival basin $K_N(\theta) := -\nabla^2_\theta N(\theta) \succ 0$ for all $0 < \nu < 1$, paired with three sharp Riemannian / premature-normalization no-go theorems.
3. **Static Causal Horizon Deformation — "Little Equation #1" (`Theorem 4.1`, Lean `theorem3A` & `theorem3B`)**:
   - Conditioning on an Empirical Bayes observation $\bar{q}_{\mathrm{obs}} \in \tilde{\mathcal{P}}(\mathcal{X})$ decomposes discrepancy via the three-point Generalized Cosine Law (whose second-order remainder on curved models recovers the Efron–Amari extrinsic statistical curvature), extinguishes falsified models whenever $\beta\nu\mathcal{E}_{\mathrm{approx}} \ge \pi_0^\nu$, and deforms the $\nu = \tfrac{1}{2}$ cone into the $(d+1)$-dimensional static horizon metric:
     $$ds^2 = \bigl(1 - 2\Phi_{\mathrm{obs}}(\theta)\bigr)\,d\tau^2 - \frac{12\,(d\Phi_{\mathrm{obs}})^2}{1 - 2\Phi_{\mathrm{obs}}(\theta)} - \frac{\beta}{2}\,d\theta^\top H_{\mathrm{obs}}(\theta)\,d\theta.$$
4. **`(1, 3)` Cone Gauss–Codazzi Identity & Milne Vacuum — "Little Equation #2" (`Theorem 4.2`, Lean `theorem4`)**:
   - Proves $G^{(4)}_{\tilde{t}\tilde{t}} = \frac{{}^{(3)}\!R(\gamma) + 6}{2\tilde{t}^2}$ and $G^{(4)}_{ij} = {}^{(3)}\!G_{ij}(\gamma) - \gamma_{ij}$, establishing that $K = -1$ hyperbolic pseudospheres $\mathbb{H}^3$ inside the location-scale hypothesis space of `arXiv:physics/9808009` satisfy $G^{(4)}_{\mu\nu} \equiv 0$ identically.
5. **On-Shell Dual-Power Cancellation & The Einstein–Hilbert Action (`Theorems 5.1` & `5.2`, Lean `theorem5A`–`6C`, `theorem7`)**:
   - Minimizing the Unnormalized Droplet Action $\mathcal{A}'(x_0, \eta; g)$ in $\tilde{\mathcal{P}}(\Omega)$ cancels all dual-power terms identically on-shell, leaving $\frac{1}{1-\nu}\bigl(\mathrm{Vol}_g(\Omega) - t_\nu(x_0; g)\bigr)$.
   - Expanding the local surviving Droplet mass $t_\nu(x_0; g)$ at horizon radius $r_H = \sqrt{2/(\beta\nu)}$ yields the **Einstein–Hilbert integrand** $R(x_0)\sqrt{g(x_0)}$ at order $O(r_H^2)$ both intrinsically ($-\frac{1}{60}R\,r_H^2$ at $d = 4, \nu = \tfrac{1}{2}$) and on embedded Hellinger statistical submanifolds via Gauss's *Theorema Egregium* (verified on spheres $S^d$ and the non-umbilic Clifford torus $S^1(\sqrt{2}) \times S^1(\sqrt{2}) \subset \mathcal{S}_2$), alongside Lorentzian geodesic-ball horizon variations and Perelman's fixed-measure regularization.
6. **Conditional `1 + 3` Dimension Pincer (`Theorem 6.1`, Lean `theorem8A`–`8D`, integrating `ometric.pdf` / `arXiv:physics/0010063`)**:
   - **What is NOT claimed**: Bare Theory of Ignorance (TOI) inference does *not* restrict $d$—`Theorem 3.1` holds for every integer $d \ge 1$.
   - **What IS proved**: Requiring an unnormalized $(1, d)$ TOI cone ($D = d + 1$) to simultaneously support (i) attractive embedded Hellinger sub-sphere curvature $R - d^2/8 = d(d-2)/8 > 0$ and propagating Weyl vacuum tides $D(D-3)/2 > 0$ ($d \ge 3$), (ii) analytic integer-exponent Hellinger minimax recovery $\frac{2D}{D+4} \in \mathbb{Z}$ (`ometric.pdf` Eq. 53) or second-order Lovelock/UV criticality ($D \le 4$), and (iii) chiral elliptic $\mathrm{STA}$ volume phase $I_d^2 = -1 \land \{\gamma_\mu, I_d\} = 0$ ($d \equiv 3 \pmod 4$) **uniquely selects $(d, D) = (3, 4)$**.
7. **Quantum-Gravity Frontier, UV Cutoff Suppression, & Dragons #1–#2 (`Section 9`, Lean `theorem9A`–`9G`)**:
   - **DeWitt `(1, 5)` Superspace & Non-Separable Global Time (`theorem9A`–`9C`)**: Orthogonal $+24u^2 - 9\,\mathrm{tr}(S^2)$ split of DeWitt's Superspace quadratic form vs. Riemannian $+12u^2 + 9\,\mathrm{tr}(S^2)$ Gibbs metric; Lorentzian $(1, d)$ Hessian signature for non-separable survival fields $M(z) > 0$; and `Little Equation #1`'s $6\times$ radial horizon pole $g_{\tau\tau}g_{rr} \neq 1$ vs. vacuum de Sitter reciprocity.
   - **4D UV Quadratic-Curvature Suppression & Dirac Horizon-Kink Closure (`theorem9D` & `theorem9E`, Dragon #2)**: Exact $5/6$ self-dual ($\nu = 1/2$) suppression of $O(r_H^4)$ curvature moments ($\frac{20}{3}R^2 - 2|C|^2$ modulo Gauss–Bonnet) relative to Gibbs, and exact Stokes cancellation of all second derivatives $(M_{ab}, \Phi_{ab})$ in the weak Wheeler–DeWitt commutator across the $\nu = 1/2$ linear kink $\partial\Omega_H = \{M = 0\}$, proving anomaly-free Dirac closure on horizon-equipotential states ($dM \wedge d\Phi\big|_{\partial\Omega_H} = 0$) and isolating an exact $O(\hbar^3)$ codimension-$1$ boundary vorticity integral when tangential phase circulates.
   - **Background-Free Superspace Pre-Prior Structure (`theorem9F` & `theorem9G`, Dragon #1)**: Proves that the covariant DeWitt / Information Metric tensor fiber determinant $\det G_{(D)} \propto (\det g)^{(D+1)(D-4)/4}$ is nonsingular and $(\det g)$-independent iff $D = 4$ ($d = 3$); that quotienting the $m_{\mathrm{gauge}} = D = 4$ local ADM/diffeomorphism fiber modes from binary Popperian falsification ($\mathbf{1}_{\{M>0\}}, \beta_{\mathrm{UV}} = 0$) lands on self-dual $\nu_{\mathrm{IR}} = 1/2$, unit causal Information speed $c_{\mathrm{IR}}^2 = 1$, and $N_{\mathrm{TT}} = 2$ graviton polarizations (whereas $m \to \infty$ unbounded $\mathbb{R}^\infty$ modes drive $c_{\mathrm{IR}}^2 \to \infty$); and that coupling $m \to \infty$ compact Hellinger-cube modes $[-1, 1]^\infty$ (Tychonoff product measure, zero fiducial metric) via trace-class spectral weights ($\mathrm{Tr}_1 = \sum \lambda_a < \infty$) preserves exact horizon extinction ($M \le 0$), preserves $\nu_{\mathrm{IR}} = 1/2$ ($c_{1/2} = 1$) for $M \ge \mathrm{Tr}_1$, and yields the exact renormalized expectation $(M - \frac{1}{3}\mathrm{Tr}_1)^2 + \frac{4}{45}\mathrm{Tr}_2$.
   - **Non-Commuting Clifford Schrödinger Unitarity, Gauge Covariance & Bimodule Split (`theorem9H`, integrating `arXiv:physics/9808010`)**: Certifies the positive-definite $8\text{D}$ real Hilbert norm and skew-adjointness $I^\star = -I$ across all $64$ basis pairs of $\mathcal{C}\ell^+(1, 3)$, proves that the infinitesimal Jordan–Schrödinger generator $\frac{1}{2}[H(x,y)\Psi(y) + \Psi(y)H(x,y)]$ of `physics/9808010` Eq. (102) is both unitary and locally $U(1)_I$ gauge-covariant (fixing the $(y,x)$ index swap in printed Eq. 104), and establishes the left-spacetime vs. right-internal bimodule rotational split bridging `physics/9808010` to the Dirac–Hestenes equation.

---

## Open Invitation to Human & Machine Auditors

This work bridges measure theory, information geometry, nonparametric statistics, Clifford algebra, and General Relativity. We explicitly invite independent mathematicians, physicists, statisticians, and AI verification/red-team agents to inspect:
- **Exact Bare-Kernel Proofs**: `lean/SpacetimeFromIgnorance.lean` (`1,840` lines, `26` audited top-level theorems `1A`–`9H`, `Init` only—no Mathlib, no custom axioms, `0 sorry`).
- **Symbolic & Quadrature Checks**: `scripts/verify_paper_numerics.py` and `scripts/run_simmy_lean_suite.py` (`552.0 -> 144.0` MDL across `18` symbolic identities, `3.83x`, `0` SymPy residuals).
- **Anti-Kool-Aid Audit**: See Sections 6 and 8 of `paper/Spacetime_From_Ignorance.pdf` for the exact line separating proven theorems from physical bridge postulates (symplectic quantum phase dynamics, Level-3 metric variation on infinite-dimensional $\mathcal{X}$, Jacobson's entanglement postulates, $\Lambda_{\mathrm{eff}} \sim r_H^{-2}$, and the conditional hypotheses behind `1 + 3`).

---

## Repository Layout

- `paper/Spacetime_From_Ignorance.pdf` & `paper/Spacetime_From_Ignorance.tex` — Co-authored manuscript + vector figures + Historical Epilogue (1902–2026) & archival MaxEnt group photographs (Cambridge 1988, Saratoga Springs 2007).
- `lean/SpacetimeFromIgnorance.lean` — Standalone Lean 4.36.0 bare-kernel formalization (`1,840` lines, `26` audited theorems `1A`–`9H`, `0 sorry`, `0` external imports).
- `scripts/verify_paper_numerics.py` — Complete SymPy tensor/curvature & high-precision quadrature verification suite.
- `scripts/run_simmy_lean_suite.py` & `scripts/simmy_compression_report.json` — `Simmy` MDL algebraic compression (`552.0 -> 144.0` MDL, `3.83x`) + Lean axiom audit.
- `portal/index.html` & `portal/DEPLOY_OMEGA0.md` — Static KaTeX + Interactive Canvas portal for `https://omega0.xyz/`.
- `verify_all.sh` — One-command end-to-end verification script.

---

## Quick Verification

```bash
./verify_all.sh
```
