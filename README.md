# Moser's Convex Worm Problem ($\alpha \le 0.24613402$) — Certified Improved Upper Bound & Lean 4 Geometry Core

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20(0%20sorry%2C%200%20axioms%20on%20geometry)-blue)](MoserWormCore.lean)
[![Exact Rational Verification](https://img.shields.io/badge/Verification-13%2C118%20Exact%20Fraction%20Leaves-brightgreen)](verify_moser_exact.py)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

**Author:** Pranav Bijwe  
**Date:** December 17, 2026

## Result

Building directly on Ethan Keller's Lean-formalized upper-bound framework (*Improved bounds for universal convex covers of unit arcs*, `arXiv:2609.21968`, September 2026; [`ethan-keller/moser-worm-improved-bounds`](https://github.com/ethan-keller/moser-worm-improved-bounds)), we strictly improve the certified upper bound on the minimum area of a convex universal cover for all unit-length planar curves (Moser's 1966 worm problem):

| Source | Universal Convex Cover (Quadrilateral $K$) | Exact Rational Area | Decimal Area | Leaves |
|---|---|---|---:|---:|
| Ethan Keller (`arXiv:2609.21968`, Sep 2026) | $t = [-\frac{631}{58}, -1, \frac{7}{16}, \frac{37}{56}]$, $h = [0, 0, \frac{130783}{250000}, \frac{446199}{1000000}]$ | $\frac{7170601298323360123534337}{29109471743520000000000000}$ | `0.24633223720109565` | 12,663 |
| **This repository (`certificate/`)** | $t = [-\frac{631}{58}, -1, \frac{7}{16}, \frac{37}{56}]$, **$h = [0, 0, \frac{2619}{5000}, \frac{2227}{5000}]$** | **$\frac{164194049071329573701}{667092060789000000000}$** | **`0.24613401766036586`** | **13,118** |

**Improvement:** Strictly **`-0.00019822`** (`1.98 × 10^-4`) smaller area while retaining the **exact same four rational outward normals $t$, exact same 1,463 placement specifications, and exact same `kR = 30, kL = 30` grid** as `arXiv:2609.21968`, so every generic soundness theorem in Keller's Lean 4 repository (`Escape.lean`, `RealSound.lean`, `GeometricSound.lean`, `NormalForm.lean`, `PathOrder.lean`, `ContactOrder.lean`, `FiniteWitness.lean`) applies verbatim.

### Exact Quadrilateral Geometry
The convex quadrilateral $K = \{x \in \mathbb{R}^2 : n_i \cdot x \le h_i\ \forall i \in \{0,1,2,3\}\}$ has exact rational vertices:
- $v_0 = (0, 0)$
- $v_1 = \left(\frac{17751}{23000}, 0\right)$
- $v_2 = \left(\frac{1898029}{4125000}, \frac{5544039}{19250000}\right)$
- $v_3 = \left(-\frac{36717437573}{376675359000}, \frac{264056946673}{502233812000}\right)$

with exact diagonal unit-segment containment $\lVert v_1 - v_3 \rVert^2 = \frac{1239388753999772746714782073}{1200908935922320448784000000} \approx 1.03204224 > 1$.

## Independent Zero-Trust Verification

### 1. Standalone Exact Rational Certificate Verifier (`~60–90 seconds`, Zero Dependencies)
Requires only Python 3 (standard library only, exact `fractions.Fraction` / arbitrary-precision integer arithmetic, zero floating-point comparisons):
```bash
python3 verify_moser_exact.py
```
Independently checks:
- SHA-256 integrity of all 54 certificate files (`header.json`, `tree.json.gz`, and all 52 compressed multiplier shards in `certificate/`).
- Exact unit normals, ray balances, convex quadrilateral vertices, exact rational area $\frac{164194049071329573701}{667092060789000000000} < 0.24613402$, and unit-segment containment $\lVert v_1 - v_3 \rVert^2 > 1$.
- Complete, overlap-free partition of the entire worm parameter box $[0, 30] \times [0, 30]$ (`11,467` placement nodes, `1,214` split nodes, `13,118` leaves, `max_depth = 26`).
- Every single one of the **13,118 / 13,118 leaves** satisfies exact force balance $\sum C = (0, 0)$, positive integer weights, allowed escape rows only, and literal Lean `Checker.lean` normalized bounds $\mathrm{LB} / \mathrm{den} \ge 1$ and $\mathrm{familyMaxNorm}^2(C) / \mathrm{den}^2 \le 1$.

### 2. Lean 4.37.0 Geometry & Rescaling Core (`~1 second`, Zero External Dependencies)
```bash
lean MoserWormCore.lean
```
Compiles cleanly with Lean `v4.37.0` (`exit 0`, zero warnings, zero `sorry`, zero custom axioms), machine-verifying with **zero axioms** (`decide +kernel`) all exact quadrilateral normals, ray balances, vertex halfplane/strictness inequalities, triangulation Farkas certificates, exact rational area $\frac{164194049071329573701}{667092060789000000000}$, and unit-chord containment $\lVert v_1 - v_3 \rVert^2 > \frac{103}{100} > 1$, plus the homogeneity rescaling lemma `Q.leaf_homog_rescale_int`.

## Methodology, AI Disclosure & Acknowledgments

In accordance with arXiv and standard mathematical research transparency conventions (where AI systems are transparently disclosed and credited rather than listed as co-authors, and the human author takes full scholarly responsibility):

- **Human direction & authorship:** Pranav Bijwe conceived the research effort, directed the hybrid multi-agent discovery-and-verification workflow, and assumes full scholarly responsibility for all artifacts in this repository.
- **Parameter optimization & fast tree patching:** **DeepSeek (`deepseek-v4.1-flash`)** (via OpenCode) optimized the support heights $(h_2, h_3) = (2619/5000, 2227/5000)$, built the fast differential leaf-patching pipeline (reusing 11,864 leaves and re-expanding only 799 leaves), and normalized all 13,118 leaf denominators to satisfy literal `LB >= den` and `M2 <= den^2`.
- **Orchestration, zero-trust independent auditing & Lean 4 formalization:** **Google Antigravity (Gemini / Neon)** coordinated the workflow, audited every Lean file in `ethan-keller/moser-worm-improved-bounds` for compatibility, caught and required normalization of the 3,393 unrescaled kept leaves, verified all 13,118 leaves from scratch in exact rational arithmetic, and authored `MoserWormCore.lean`.

**Verification principle:** No claim in this repository rests on LLM trust. Every leaf of the 13,118-leaf proof tree and every geometric hypothesis of the quadrilateral cover is deterministically verified by exact rational arithmetic and Lean 4.37.0.

## Attribution & References
- **E. Keller**, *Improved bounds for universal convex covers of unit arcs*, `arXiv:2609.21968` (September 2026), and [`github.com/ethan-keller/moser-worm-improved-bounds`](https://github.com/ethan-keller/moser-worm-improved-bounds) (source of the proof architecture, rational normals $t$, and 1,463 placement specs in `certificate/header.json`).
- **L. Moser**, *Poorly formulated unsolved problems of combinatorial geometry*, Mimeographed list (1966).
