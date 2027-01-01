# Finite-Memory Autonomous Maxwell's Demons (`K = 1` vs. `K = 2` Phase Transition) and Discrete-Time Markov Clock Thermodynamic Uncertainty Envelope

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry` in `Solution` and proof modules, `0 native_decide`) formalization extending finite-memory action-sufficiency thresholds ([`doi:10.5281/zenodo.25601139`](https://doi.org/10.5281/zenodo.25601139), Chapter 3) to stochastic thermodynamics, in dialogue with Boyd, Mandal, and Crutchfield ([`doi:10.1007/s10955-017-1776-0`](https://doi.org/10.1007/s10955-017-1776-0), 2017), Proesmans and Van den Broeck ([`doi:10.1209/0295-5075/119/20001`](https://doi.org/10.1209/0295-5075/119/20001), 2017), and Timpanaro et al. ([`doi:10.1103/PhysRevLett.123.090604`](https://doi.org/10.1103/PhysRevLett.123.090604), 2019).

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`Thermodynamics.finite_memory_maxwell_demon_second_law_and_k2_phase_transition`** — Under backward-sum Crooks consistency (`∀ v, ∑ u, M u v * exp(w u v) ≤ 1`), proves the finite-horizon universal work ceiling `E[W_n] ≤ n log 2 - H(p) + log K` assuming **independent initial draws of the memory state `μ` and tape `p`** (`μ(i) p(x)` product law); complementing Boyd, Mandal & Crutchfield (2017) on asymptotic correlated-tape work extraction, proves in a finite-horizon non-asymptotic duplicated-pair tape model (`dup m x` of length `2m`, locally `(1/2, 1/2)` uniform bits) that every memoryless (`K = 1`) Crooks-consistent engine satisfies `D.corr m i ≤ 0` for all `m`, whereas an explicit microscopically reversible `K = 2` demon achieves exact expected work `demon.corr m i = m * (log(3/2) / 9)` for every `m` and initial memory state `i` (equal to `0` at `m = 0` and strictly positive for every `m > 0`).
2. **`Thermodynamics.Clock.discrete_time_clock_tur_falsification_and_exact_envelope`** — Proves the universal **one-step** activity-refined entropy-production lower envelope `C.A * F(r) ≤ C.S` (`F(r) = r log((1+r)/(1-r))`) across finite reversible-support stationary Markov chains with **nonzero one-step mean current `C.J ≠ 0`** and parameter **`0 < r < 1`** satisfying `C.A * r^2 * (C.V + C.J^2) ≤ C.J^2` (obtained by conditioning the stationary edge law `q(i, k) = prob(i) P(i, k)` on off-diagonal jumps `i ≠ k` of probability `C.A`, refining the exchange-fluctuation-theorem bound of Timpanaro et al. 2019 by dynamical jump activity); and complements Proesmans & Van den Broeck (2017) on the `3`-state biased cyclic triangle clock by proving both exact one-step attainment `C.S = C.A * F(r)` and exact **all-horizon** time-scaled variance invariance `C.VT T = C.V = 1 - r^2` for every finite horizon `T > 0`, so `(C.VT T / C.J^2) * C.S < δ` (`→ 0` as `r → 1⁻`, violating the continuous-time Barato–Seifert `≥ 2` bound) holds uniformly across all `T > 0`.

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```
