module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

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
