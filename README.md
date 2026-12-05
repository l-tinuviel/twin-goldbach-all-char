# Asymmetric Divisor Switching, Twin Primes, Binary Goldbach, and Prime Clusters Across All Characteristics over $\mathbb{F}_q[T]$

[![Verify Lean 4 & Python Certificates](https://github.com/l-tinuviel/twin-goldbach-all-char/actions/workflows/verify.yml/badge.svg)](https://github.com/l-tinuviel/twin-goldbach-all-char/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24860218.svg)](https://doi.org/10.5281/zenodo.24860218)

> **Transparency & AI-Assistance Disclosure:** This repository contains an AI-assisted mathematical research draft orchestrated by `l-tinuviel` (outside professional academic mathematics), with mathematical derivations, automated hostile-referee auditing, LaTeX typesetting, Python verification, and Lean 4 formalization generated using large-language-model agents.
>
> **Scope of Machine Verification:** Every theorem in [`lean/TwinGoldbach/`](lean/TwinGoldbach/) (**40 theorems**, Lean 4.36.0, zero external dependencies) is **unconditionally machine-verified** by the Lean 4 kernel with **zero `sorry`**, **zero custom axioms**, and **zero `native_decide`** (verified by `AxiomCheck.lean` and GitHub Actions CI), and all 6 numerical/algebraic suites in [`verify_paper_B.py`](verify_paper_B.py) run cleanly using only the Python 3 standard library. However, these scripts verify the algebraic reductions, monotonicity lifts, exact large-integer-power field thresholds, outward-rounded sieve quadratures, and finite-field Berlekamp/factorization checks — they do **not** formalize the imported étale-cohomology trace-function bounds of Sawin (2021) and Sawin–Shusterman (2022, 2025) or the surrounding analytic arguments in [`main.pdf`](main.pdf), which have undergone automated adversarial referee auditing (with all 24 referee findings addressed) but have **not** yet been line-by-line verified by a human specialist. Independent critique, review, and further formalization are warmly welcomed.

---

## Main Results in [`main.pdf`](main.pdf)

1. **Characteristic-2 Twin Primes, Binary Goldbach, Sophie Germain, and APs (Theorem 1.1):**
   - **Scalar forms ($q = 2^K \ge 2^{13} = 8{,}192$):** full-range twin primes ($0 < \deg h < N$, both parities of $N$), equal-degree binary Goldbach (multiplier $q - 2$), and squarefree progressions up to level $\theta < \theta_{\mathrm{sc}}(K) \uparrow 1/4$ (explicitly $\theta = 0.012$ at $2^{13}$, $0.049$ at $2^{14}$, $0.079$ at $2^{15}$).
   - **General primitive 2-form affine systems ($q \ge 2^{14} = 16{,}384$):** Sophie Germain primes $(P, TP + 1)$, all-degrees binary Goldbach (multiplier $q$), and squarefree progressions up to $\theta < \theta_{\mathrm{af}}(K) \uparrow 1/4$ (explicitly $\theta = 0.010$ at $2^{14}$).
   - **Exact $q = 2^{12}$ obstruction:** certified internal degree-budget conflict ($0.671 > 0.524$), showing $2^{13}$ is the exact minimal power of $2$ for this 3-branch switch.
2. **Unified Odd-Characteristic Threshold ($q > 243\,p^2$ and cubic fields $q = p^3$, Theorem 1.2):**
   - Porting the asymmetric switch to odd characteristic $p \ge 3$ and retaining the binomial entropy bound inside Sawin–Shusterman (Annals 2022) lowers the published threshold $q > 685{,}090\,p^2$ by a factor of $685{,}090/243 = 2{,}819 + 73/243 > 2{,}819$ to **$q > 243\,p^2$** uniformly for both scalar and general 2-form affine systems.
   - Exact minimal passing powers: $3^8, 5^6, 7^5, 11^5$, scalar $13^4$, affine $13^5, 17^4$, and cubic fields **$q = p^3$ for every odd prime $p \ge 79$ (scalar) and $p \ge 173$ (general affine)**, with continuous large-$p$ scalar threshold envelope $4e^2 p^2 \approx 29.556\,p^2$.
3. **Mixed-Dimension Selberg $(P_1, P_1, P_4)$ & Certified Dual $P_3$ Obstruction (Theorem 1.3):**
   - Establishes $(P_1, P_1, P_4)$ triples across all characteristics (explicitly **$q \ge 2^{32}$** in characteristic 2, and $(P_1, P_1, P_5)$ at **$q \ge 2^{19}$** for both scalar and general affine budgets), covering prescribed triples, equal-degree Goldbach with a $P_4$ almost-twin partner, and length-3 almost-Cunningham chains $(P, TP+1, T^2P+T+1 = P_4)$.
   - Certified dual obstruction at ideal levels $(a, b) = (1/4, 1)$: no nonnegative one-mark degree weight can certify $P_3$ (vanishing credit for $v \le 8$, 29-cell outward-rounded dual mass $\ge 1.000176392151 > 1$ for $8 < v \le 81$, analytic bound $> 1$ for $v \ge 81$).
4. **Single-Anchor Prime-Weighted Maynard–Tao Clusters (Theorem 1.4):**
   - Using only 1-prime and 2-prime progression estimates, produces shared-prime multiple shifted Goldbach representations and Sophie Germain anchors accompanied by $m$ prime shifts on every strict two-form field.
5. **Characteristic-2 Affine $k$-Point Chowla in Progressions & Arbitrary Short Intervals (Theorem 1.5):**
   - Establishes exponential cancellation for $k$-point affine Möbius correlations in progressions and arbitrary short intervals $\theta \in (0, 1]$ (with $t = 0$ thresholds $2^{11}, 2^{12}, 2^{13}$ for $k = 3, 4, 5$) and all $2^k$ sign-pattern densities.

---

## Standalone Zero-`sorry` Lean 4 Library (`lean/TwinGoldbach/`, 40 Theorems)

Zero external dependencies (no Mathlib download required; builds in ~3 seconds on Lean `v4.36.0`):

| Module | Theorems | What is Machine-Verified |
|---|---:|---|
| [`SwitchAlgebra.lean`](lean/TwinGoldbach/SwitchAlgebra.lean) | 13 | Exact integer-power monotonicity in $q$ (`apPasses_mono_q`, `betPasses_mono_q`), AP ceiling $4\theta < 1$, window identity, forced-gcd double saving, prime-triple degree obstruction, Betti domination $1 + (2j+1)Z \le (1+3Z)^j$ and $(1+5Z)^j$ for all $j \ge 1$, triangular inversion parity $l(l+1)/2 \equiv \lfloor(l+1)/2\rfloor \pmod 2$, Goldbach multiplier positivity, odd-char feasibility & affine margin equivalence, auxiliary-prime odd-lift parity |
| [`Char2Thresholds.lean`](lean/TwinGoldbach/Char2Thresholds.lean) | 9 | Kernel-`decide` large-integer-power certificates & monotonicity lifts for all $q \ge 2^{13}$ (scalar) and $q \ge 2^{14}$ (affine, plus AP $\theta = 1/100$), exact $2^{12}$ obstruction, $k$-point Chowla thresholds $2^{11}/2^{12}/2^{13}$, Richert ($4^{25} < 3^{32}$) and Greaves ($500/103 < 5 - 0.124820$) arithmetic |
| [`OddCharThresholds.lean`](lean/TwinGoldbach/OddCharThresholds.lean) | 18 | Improvement factor $685{,}090/243 > 2{,}819$, monotonicity precondition $2^4 < 3^3$, passing certificates for $3^8, 5^6, 7^5, 11^5, 13^4, 13^5, 17^4, 79^3$ and $3^a \ge 3^8$ lift, plus exact failure obstructions at $3^7, 5^5, 7^4, 11^4$ (scalar) and $13^4$ (affine) |

---

## Quick Verification

```bash
# 1. Run all 6 exact Python verification suites (standard library only, ~2s)
python3 verify_paper_B.py

# 2. Build all 40 zero-sorry Lean 4 theorems and audit axioms (~3s)
cd lean
lake build
lake env lean AxiomCheck.lean
```

## Repository Contents

- [`main.tex`](main.tex) / [`main.pdf`](main.pdf) — Complete `amsart` manuscript (all 24 automated hostile-referee findings addressed)
- [`verify_paper_B.py`](verify_paper_B.py) — Standalone zero-dependency Python 3 verification suite (6 independent suites)
- [`lean/`](lean/) — Standalone Lean 4.36.0 library (`TwinGoldbach`) + `AxiomCheck.lean`
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml) — Automated CI running Python + Lean 4 + axiom/sorry audit
- [`.zenodo.json`](.zenodo.json) — Zenodo archive metadata
