# Finite-Memory Autonomous Maxwell's Demons (`K = 1` vs. `K = 2` Phase Transition) and Discrete-Time Markov Clock Thermodynamic Uncertainty Envelope

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization extending finite-memory action-sufficiency thresholds ([`doi:10.5281/zenodo.25601139`](https://doi.org/10.5281/zenodo.25601139)) to stochastic thermodynamics.

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`Thermodynamics.finite_memory_maxwell_demon_second_law_and_k2_phase_transition`** — Proves the universal finite-memory second-law work ceiling `E[W_n] ≤ n log 2 - H(p) + log K`, proves the `K = 1` zero-work wall `D.corr m i ≤ 0` on locally `(1/2, 1/2)` uniform pair-correlated tapes, and constructs an explicit reversible `K = 2` demon extracting positive linear work `m * log(3/2) / 9 > 0`.
2. **`Thermodynamics.Clock.discrete_time_clock_tur_falsification_and_exact_envelope`** — Proves the universal discrete-time activity-refined fluctuation–dissipation envelope `C.A * F(r) ≤ C.S` (`F(r) = r log((1+r)/(1-r))`) and proves exact attainment + arbitrary `< δ` (`→ 0`) violation of the continuous-time Barato–Seifert TUR bound (`≥ 2`) across **all** finite horizons `T > 0` on the `3`-state cyclic clock.

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```
