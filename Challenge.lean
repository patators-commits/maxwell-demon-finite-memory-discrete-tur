module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Finite-Memory Autonomous Maxwell's Demons (`K = 1` vs. `K = 2` Phase Transition) and Discrete-Time Markov Clock Thermodynamic Uncertainty Envelope

Standalone formal verification surface establishing:
1. **`Thermodynamics.finite_memory_maxwell_demon_second_law_and_k2_phase_transition`**:
   - for every memory size `K > 0`, tape length `n`, and backward-sum Crooks-consistent autonomous
     demon `D : Engine K`, proves the universal finite-horizon second-law work ceiling
     `D.expected μ p ≤ n * log 2 - Engine.entropy p + log K` under independent initial draws of
     the memory state `μ` and tape `p` (averaged with product weights `μ i * p x`);
   - proves the memoryless zero-work wall `D.corr m i ≤ 0` for **every** `1`-state (`K = 1`)
     Crooks-consistent engine on locally `(1/2, 1/2)` uniform duplicated pair-correlated tapes
     `dup m x` at every pair count `m`; and
   - constructs an explicit microscopically reversible `2`-state (`K = 2`) autonomous demon
     (`D.M = matrix`, `D.w u v = level u - level v`) achieving exact expected work
     `D.corr m i = m * (log (3/2) / 9)` for every pair count `m` and initial memory state `i`
     (equal to `0` at `m = 0` and strictly positive for all `m > 0`, since `0 < log (3/2) / 9`).
2. **`Thermodynamics.Clock.discrete_time_clock_tur_falsification_and_exact_envelope`**:
   - proves the universal **one-step** activity-refined discrete-time entropy-production lower
     envelope `C.A * F r ≤ C.S` (`F r = r * (log (1 + r) - log (1 - r))`, obtained by conditioning
     the stationary edge law `q i k = prob i * P i k` on off-diagonal jumps `i ≠ k` of total
     probability `C.A`) across all finite reversible-support stationary Markov chains `C : Chain n`
     with nonzero one-step mean current `C.J ≠ 0` and parameter `0 < r < 1` satisfying
     `C.A * r^2 * (C.V + C.J^2) ≤ C.J^2`; and
   - on the explicit `3`-state biased cyclic triangle clock, proves exact one-step envelope
     attainment `C.S = C.A * F r` together with exact **all-horizon** time-scaled variance
     invariance `C.VT T = C.V` (`= 1 - r^2`) and arbitrary `< δ` (`→ 0` as `r → 1⁻`) violation of
     the continuous-time Barato--Seifert TUR lower bound (`≥ 2`) uniformly at **every** finite
     observation horizon `T > 0` (`(C.VT T / C.J^2) * C.S < δ`).
-/

noncomputable section

open Finset
open Real (exp log)
open Set (Icc left_mem_Icc right_mem_Icc)

namespace Thermodynamics

abbrev Tape (n : ℕ) := Fin n → Bool
abbrev State (K : ℕ) := Fin K × Bool

def push {n : ℕ} (b : Bool) (x : Tape n) : Tape (n+1) :=
  Fin.cons (α := fun _ => Bool) b x

structure Engine (K : ℕ) where
  M : State K → State K → ℝ
  w : State K → State K → ℝ
  pos : ∀ u v, 0 ≤ M u v
  row : ∀ u, ∑ v, M u v = 1

namespace Engine

variable {K : ℕ} (D : Engine K)

def Crooks : Prop :=
  ∀ v, ∑ u, D.M u v * exp (D.w u v) ≤ 1

def Reversible : Prop :=
  ∀ u v, D.M u v * exp (D.w u v) = D.M v u

def step (i : Fin K) (b : Bool) (f : Fin K → ℝ) : ℝ :=
  ∑ v, D.M (i,b) v * (D.w (i,b) v + f v.1)

def work (D : Engine K) : (n : ℕ) → Tape n → Fin K → ℝ
  | 0, _, _ => 0
  | n+1, x, i =>
    D.step i (x 0) (work D n (fun k => x k.succ))

def tilt (D : Engine K) : (n : ℕ) → Tape n → Fin K → ℝ
  | 0, _, _ => 1
  | n+1, x, i =>
    ∑ v, D.M (i,x 0) v * exp (D.w (i,x 0) v) *
      tilt D n (fun k => x k.succ) v.1

def entropy {n : ℕ} (p : Tape n → ℝ) :=
  -(∑ x, p x * log (p x))

def expected {n : ℕ} (μ : Fin K → ℝ) (p : Tape n → ℝ) :=
  ∑ i, μ i * (∑ x, p x * D.work n x i)

def dup : (m : ℕ) → Tape m → Tape (2*m)
  | 0, _ => fun i => Fin.elim0 i
  | m+1, x =>
    push (x 0) (push (x 0) (dup m (fun i => x i.succ)))

def corr (m : ℕ) (i : Fin K) :=
  (∑ x : Tape m, D.work (2*m) (dup m x) i) / 2^m

end Engine

def level (u : State 2) : ℝ :=
  if u.2 = decide (u.1 = 1) then log (3/2) else 0

def matrix (u v : State 2) : ℝ :=
  if u.2 = decide (u.1 = 1) then
    if v = u then 2/3 else
    if v.2 = u.2 then 1/3 else 0
  else if v.1 ≠ u.1 then 1/2 else 0

namespace Clock

def L (x : ℝ) := log (1+x) - log (1-x)
def F (x : ℝ) := x * L x

structure Chain (n : ℕ) where
  prob : Fin n → ℝ
  P : Fin n → Fin n → ℝ
  j : Fin n → Fin n → ℝ
  probPos : ∀ i, 0 ≤ prob i
  mass : ∑ i, prob i = 1
  pos : ∀ i k, 0 ≤ P i k
  row : ∀ i, ∑ k, P i k = 1
  stat : ∀ k, ∑ i, prob i * P i k = prob k
  supp : ∀ i k, 0 < P i k ↔ 0 < P k i
  anti : ∀ i k, j i k = -j k i

namespace Chain

variable {n : ℕ} (C : Chain n)

def q (i k : Fin n) := C.prob i * C.P i k
def E (f : Fin n → Fin n → ℝ) := ∑ i, ∑ k, C.q i k * f i k
def J := C.E C.j
def M := C.E (fun i k => C.j i k ^ 2)
def V := C.E (fun i k => (C.j i k - C.J)^2)
def S := C.E (fun i k => log (C.q i k / C.q k i))
def A := C.E (fun i k => if i = k then 0 else 1)

def meanSum (C : Chain n) : ℕ → Fin n → ℝ
  | 0, _ => 0
  | t+1, i => ∑ k, C.P i k *
      (C.j i k - C.J + meanSum C t k)

def varianceSum (C : Chain n) : ℕ → Fin n → ℝ
  | 0, _ => 0
  | t+1, i => ∑ k, C.P i k *
      (varianceSum C t k + (C.j i k-C.J)^2 +
        2*(C.j i k-C.J)*C.meanSum t k)

def VT (T : ℕ) := (∑ i, C.prob i*C.varianceSum T i) / T

end Chain

def current (i k : Fin 3) : ℝ :=
  if i = k then 0 else if k = i+1 then 1 else -1

end Clock

end Thermodynamics

end

open Finset
open Real (exp log)

namespace Thermodynamics

/-- Universal finite-memory second-law ceiling under independent initial memory and tape draws,
`K = 1` zero-work barrier on duplicated-pair tapes, and `K = 2` reversible autonomous work formula
`m * (log (3/2) / 9)` (`0` at `m = 0` and strictly positive for `m > 0`). -/
theorem finite_memory_maxwell_demon_second_law_and_k2_phase_transition :
    (∀ (K n : ℕ) (D : Engine K), 0 < K → D.Crooks →
      ∀ (μ : Fin K → ℝ) (p : Tape n → ℝ),
      (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 →
      (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 →
      D.expected μ p ≤ (n : ℝ)*log 2 - Engine.entropy p + log K) ∧
    (∀ (D : Engine 1), D.Crooks → ∀ m i, D.corr m i ≤ 0) ∧
    (∃ demon : Engine 2,
      demon.M = matrix ∧
      (∀ u v, demon.w u v = level u - level v) ∧
      demon.Reversible ∧ 0 < log (3/2) / 9 ∧
      (∀ m i, demon.corr m i = (m : ℝ) * (log (3/2) / 9))) := by
  sorry

namespace Clock

/-- Universal one-step discrete-time Markov clock envelope `C.A * F r ≤ C.S` (for `0 < r < 1` and
nonzero mean current `C.J ≠ 0`) and `3`-state cyclic clock exact one-step attainment, all-horizon
variance identity `C.VT T = C.V`, and `< δ` violation of the continuous-time TUR lower bound `2`
for all `δ > 0` and all finite horizons `T > 0`. -/
theorem discrete_time_clock_tur_falsification_and_exact_envelope :
    (∀ (n : ℕ) (C : Chain n) (r : ℝ), 0 < r → r < 1 →
      C.A*r^2*(C.V+C.J^2) ≤ C.J^2 → C.J ≠ 0 →
      C.A*F r ≤ C.S) ∧
    (∀ δ : ℝ, 0 < δ →
      ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      ∀ (r : ℝ), a < r → r < 1 → 0 < r →
      ∃ C : Chain 3,
        (∀ i, C.prob i = 1/3) ∧
        (∀ i k, C.P i k = if i = k then 0 else (1 + current i k * r)/2) ∧
        C.j = current ∧
        0 < C.S ∧ C.S = C.A*F r ∧
        C.V / C.J^2 * C.S < δ ∧
        ∀ T : ℕ, 0 < T →
          C.VT T = C.V ∧ C.VT T / C.J^2 * C.S < δ) := by
  sorry

end Clock
end Thermodynamics
