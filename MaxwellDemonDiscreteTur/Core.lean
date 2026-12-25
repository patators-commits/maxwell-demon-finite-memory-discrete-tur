module

public import MaxwellDemonDiscreteTur.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset
open Real (exp log)
open Set (Icc left_mem_Icc right_mem_Icc)

noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

namespace Thermodynamics

def splitTape (n : ℕ) : Bool × Tape n ≃ Tape (n+1) where
  toFun p := push p.1 p.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv := by
    rintro ⟨b,x⟩
    simp [push]
  right_inv := by
    intro x
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [push]

lemma tapeSum {n : ℕ} (f : Tape (n+1) → ℝ) :
    ∑ x, f x = ∑ b, ∑ x : Tape n, f (push b x) := by
  exact (Equiv.sum_comp (splitTape n) f).symm.trans
    (Fintype.sum_prod_type (fun p : Bool × Tape n =>
      f (push p.1 p.2)))

namespace Engine
variable {K : ℕ} (D : Engine K)

lemma compatible (h : D.Reversible) : D.Crooks := by
  intro v
  calc
    _ = ∑ u, D.M v u := sum_congr rfl fun u _ => h u v
    _ ≤ 1 := (D.row v).le

lemma workPush {n : ℕ} (b : Bool) (x : Tape n) (i : Fin K) :
    D.work (n+1) (push b x) i = D.step i b (D.work n x) := by
  simp [work, push]

lemma tiltPos (n : ℕ) (x : Tape n) (i : Fin K) :
    0 ≤ D.tilt n x i := by
  induction n generalizing i with
  | zero => simp [tilt]
  | succ n ih =>
    rw [tilt]
    exact sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (D.pos _ _) (Real.exp_pos _).le) (ih _ _)

lemma tangentWork (n : ℕ) (x : Tape n) (i : Fin K) (c : ℝ) :
    1 + D.work n x i + c ≤ exp c * D.tilt n x i := by
  induction n generalizing i c with
  | zero =>
    simpa [work, tilt, add_comm] using Real.add_one_le_exp c
  | succ n ih =>
    let y : Tape n := fun k => x k.succ
    let u : State K := (i,x 0)
    calc
      _ = ∑ v, D.M u v *
          (1 + D.work n y v.1 + (c + D.w u v)) := by
        rw [work, step]
        change 1 + (∑ v, D.M u v *
          (D.w u v + D.work n y v.1)) + c = _
        calc
          _ = (∑ v, D.M u v) +
              (∑ v, D.M u v * (D.w u v + D.work n y v.1)) +
              (∑ v, D.M u v) * c := by rw [D.row]; ring
          _ = _ := by
            rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
            exact sum_congr rfl fun v _ => by ring
      _ ≤ ∑ v, D.M u v *
          (exp (c + D.w u v) * D.tilt n y v.1) :=
        sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (ih y v.1 _) (D.pos _ _)
      _ = _ := by
        rw [tilt, mul_sum]
        exact sum_congr rfl fun v _ => by
          simp only [u, y, Real.exp_add]
          ring

lemma partition (h : D.Crooks) (n : ℕ) :
    (∑ i, ∑ x : Tape n, D.tilt n x i) ≤ (K : ℝ) * 2^n := by
  induction n with
  | zero => simp [tilt, Tape, Fintype.card_fun]
  | succ n ih =>
    let a := fun (u v : State K) => D.M u v * exp (D.w u v)
    calc
      _ = ∑ u : State K, ∑ v : State K,
            a u v * (∑ x : Tape n, D.tilt n x v.1) := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro i _
        rw [tapeSum]
        apply sum_congr rfl
        intro b _
        simp only [tilt, push, Fin.cons_zero, Fin.cons_succ, mul_sum, a]
        rw [sum_comm]
      _ = ∑ v : State K, (∑ u, a u v) *
            (∑ x : Tape n, D.tilt n x v.1) := by
        rw [sum_comm]
        simp only [sum_mul]
      _ ≤ ∑ v : State K, ∑ x : Tape n, D.tilt n x v.1 := by
        apply sum_le_sum
        intro v _
        exact mul_le_of_le_one_left
          (sum_nonneg fun x _ => D.tiltPos _ _ _) (h v)
      _ = 2 * (∑ i, ∑ x : Tape n, D.tilt n x i) := by
        rw [Fintype.sum_prod_type, mul_sum]
        apply sum_congr rfl
        intro i _
        simp [Fintype.sum_bool, two_mul]
      _ ≤ _ := by
        rw [pow_succ]
        linarith

lemma ceiling (hK : 0 < K) (h : D.Crooks)
    {n : ℕ} (μ : Fin K → ℝ) (p : Tape n → ℝ)
    (hm : ∀ i, 0 ≤ μ i) (hm1 : ∑ i, μ i = 1)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    D.expected μ p ≤ (n : ℝ)*log 2 - entropy p + log K := by
  let d : ℝ := (K : ℝ) * 2^n
  have hd : 0 < d := by unfold d; positivity
  have hdlog : log d = log K + (n : ℝ)*log 2 := by
    unfold d
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have bound (i : Fin K) :
      ∑ x, p x * D.work n x i ≤
        (n : ℝ)*log 2 - entropy p + log K := by
    have part : (∑ x, D.tilt n x i) ≤ d := by
      apply le_trans _ (D.partition h n)
      exact single_le_sum
        (f := fun j => ∑ x, D.tilt n x j)
        (fun j _ => sum_nonneg fun x _ => D.tiltPos n x j)
        (mem_univ i)
    have cell (x : Tape n) :
        p x * D.work n x i ≤ D.tilt n x i / d - p x +
          p x * log (p x) + p x * log d := by
      rcases (hp x).eq_or_lt with hz | hz
      · rw [← hz]
        simpa using div_nonneg (D.tiltPos n x i) hd.le
      · have e := D.tangentWork n x i (-log (p x * d))
        rw [Real.exp_neg, Real.exp_log (mul_pos hz hd),
            Real.log_mul hz.ne' hd.ne'] at e
        have z := mul_le_mul_of_nonneg_left e hz.le
        have eq : p x * ((p x * d)⁻¹ * D.tilt n x i) =
            D.tilt n x i / d := by field_simp
        rw [eq] at z
        linarith
    have z := sum_le_sum (s := univ) (fun x _ => cell x)
    rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib,
        ← sum_div, ← sum_mul, hp1, hdlog] at z
    have w := (div_le_one hd).2 part
    unfold entropy
    linarith
  unfold expected
  calc
    _ ≤ ∑ i, μ i * ((n : ℝ)*log 2 - entropy p + log K) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (hm i)
    _ = _ := by rw [← sum_mul, hm1, one_mul]

lemma stepAverage {α : Type} [Fintype α]
    (i : Fin K) (b : Bool) (f : α → Fin K → ℝ)
    (d : ℝ) (hd : 0 < d) (hc : (Fintype.card α : ℝ) = d) :
    (∑ x, D.step i b (f x)) / d =
      D.step i b (fun j => (∑ x, f x j) / d) := by
  unfold step
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro v _
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hc]
  field_simp
  <;> ring

lemma pairRec (m : ℕ) (i : Fin K) :
    D.corr (m+1) i =
      (D.step i false (fun j => D.step j false (D.corr m)) +
       D.step i true (fun j => D.step j true (D.corr m))) / 2 := by
  have hc : (Fintype.card (Tape m) : ℝ) = 2^m := by
    simp [Tape, Fintype.card_fun]
  have e (b : Bool) :
      (∑ x : Tape m, D.work (2*(m+1))
        (dup (m+1) (push b x)) i) / 2^m =
      D.step i b (fun j => D.step j b (D.corr m)) := by
    have ep (x : Tape m) :
        dup (m+1) (push b x) = push b (push b (dup m x)) := by
      simp [dup, push]
    simp only [ep]
    change (∑ x : Tape m, D.work (2*m+2)
      (push b (push b (dup m x))) i) / 2^m = _
    have hw1 (x : Tape m) : D.work (2*m+1) (push b (dup m x)) =
        fun j => D.step j b (D.work (2*m) (dup m x)) :=
      funext (D.workPush b (dup m x))
    simp only [workPush, hw1]
    rw [D.stepAverage i b
      (fun x : Tape m => fun j =>
        D.step j b (D.work (2*m) (dup m x))) (2^m) (by positivity) hc]
    apply congrArg (D.step i b)
    funext j
    exact D.stepAverage j b
      (fun x : Tape m => D.work (2*m) (dup m x))
      (2^m) (by positivity) hc
  change (∑ x : Tape (m+1), D.work (2*(m+1))
    (dup (m+1) x) i) / 2^(m+1) = _
  rw [tapeSum, Fintype.sum_bool, ← e false, ← e true, pow_succ]
  ring

lemma corrZero (i : Fin K) : D.corr 0 i = 0 := by
  simp [corr, work]

lemma stepConst (i : Fin K) (b : Bool) (c : ℝ) :
    D.step i b (fun _ => c) = D.step i b (fun _ => 0) + c := by
  simp only [step, add_zero, mul_add, sum_add_distrib,
    ← sum_mul, D.row, one_mul]

lemma wall (A : Engine 1) (h : A.Crooks) (m : ℕ) (i : Fin 1) :
    A.corr m i ≤ 0 := by
  let g := fun b => A.step 0 b (fun _ => 0)
  have hsum : g false + g true ≤ 0 := by
    have one (u : State 1) :
        1 + (∑ v, A.M u v * A.w u v) ≤
          ∑ v, A.M u v * exp (A.w u v) := by
      calc
        _ = ∑ v, A.M u v * (A.w u v + 1) := by
          simp only [mul_add, mul_one, sum_add_distrib, A.row]
          ring
        _ ≤ _ := sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (A.pos _ _)
    have z := sum_le_sum (s := univ) (fun u _ => one u)
    have y := sum_le_sum (s := univ) (fun v _ => h v)
    rw [sum_comm] at y
    have z' := z.trans y
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one,
      Fintype.sum_bool] at z'
    simp only [g, step, add_zero, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fintype.sum_bool]
    linarith
  induction m with
  | zero => rw [A.corrZero]
  | succ m ih =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hc : A.corr m = fun _ => A.corr m 0 := by
      funext j
      rw [show j = 0 from Subsingleton.elim _ _]
    rw [A.pairRec, hc]
    have e (b : Bool) :
        (fun j => A.step j b (fun _ => A.corr m 0)) =
        fun _ : Fin 1 => g b + A.corr m 0 := by
      funext j
      rw [show j = 0 from Subsingleton.elim _ _, A.stepConst]
    rw [e false, e true,
      A.stepConst 0 false (g false + A.corr m 0),
      A.stepConst 0 true (g true + A.corr m 0)]
    change (g false + (g false + A.corr m 0) +
      (g true + (g true + A.corr m 0))) / 2 ≤ 0
    linarith

end Engine

def demon : Engine 2 where
  M := matrix
  w u v := level u - level v
  pos := by
    intro u v
    unfold matrix
    split_ifs <;> norm_num
  row := by
    rintro ⟨i,b⟩
    fin_cases i <;> cases b <;>
      norm_num [matrix, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fintype.sum_bool]

lemma demonRev : demon.Reversible := by
  rintro ⟨i,b⟩ ⟨j,c⟩
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    norm_num [demon, matrix, level, Real.exp_sub, Real.exp_neg,
      Real.exp_log (by norm_num : (0:ℝ) < 3/2)]

lemma demonGain (m : ℕ) (i : Fin 2) :
    demon.corr m i = (m : ℝ) * (log (3/2) / 9) := by
  induction m generalizing i with
  | zero => simp [Engine.corrZero]
  | succ m ih =>
    rw [demon.pairRec, funext ih]
    fin_cases i <;>
      norm_num [Engine.step, demon, matrix, level,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool] <;>
      ring

def bad : Engine 1 where
  M _ v := if v.2 then 7/8 else 1/8
  w u v := (if v.2 then log 7 else 0) - (if u.2 then log 7 else 0)
  pos := by
    intro u v
    split <;> norm_num
  row := by
    intro u
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool]

lemma originalSignCounterexample :
    (∀ u v, bad.M u v * exp (-bad.w u v) = bad.M v u) ∧
    (∀ m, bad.corr m 0 = (m : ℝ) * (3 * log 7 / 4)) ∧
    0 < bad.corr 1 0 := by
  have h (m : ℕ) : bad.corr m 0 = (m : ℝ) * (3 * log 7 / 4) := by
    induction m with
    | zero => simp [Engine.corrZero]
    | succ m ih =>
      rw [bad.pairRec]
      simp only [Engine.step, Fintype.sum_prod_type, Fin.sum_univ_one,
        Fintype.sum_bool, ih]
      norm_num [bad]
      ring
  refine ⟨?_, h, ?_⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩
    cases b <;> cases c <;>
      norm_num [bad, neg_sub, Real.exp_sub, Real.exp_neg,
        Real.exp_log (by norm_num : (0:ℝ) < 7)]
  · rw [h]
    have z := Real.log_pos (by norm_num : (1:ℝ) < 7)
    positivity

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
  refine ⟨fun K n D hk h μ p => D.ceiling hk h μ p,
    fun A h m i => Engine.wall A h m i,
    ⟨demon, rfl, fun _ _ => rfl, demonRev, ?_, demonGain⟩⟩
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

namespace Clock

def slope (x : ℝ) := L x / (2*x) + 1/(1-x^2)

lemma rise (f g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc a b, 0 ≤ g x) : f a ≤ f b := by
  have m : MonotoneOn f (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(h x (interior_subset hx)).deriv]
        exact hg x (interior_subset hx))
  exact m (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

lemma dL {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    HasDerivAt L (2/(1-x^2)) x := by
  have a : 0 < 1+x := by linarith
  have b : 0 < 1-x := by linarith
  have c : 0 < 1-x^2 := by nlinarith
  unfold L
  convert (((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id' x)).log a.ne').sub
    (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).log b.ne') using 1
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
  field_simp
  ring

lemma logUpper {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    L x ≤ 2*x/(1-x^2) := by
  let f := fun y : ℝ => 2*y/(1-y^2) - L y
  have h : f 0 ≤ f x := by
    apply rise f (fun y => 4*y^2/(1-y^2)^2) hx
    · intro y hy
      have u : y < 1 := lt_of_le_of_lt hy.2 hu
      have p : 0 < 1-y^2 := by nlinarith [hy.1]
      unfold f
      convert ((((hasDerivAt_id' y).const_mul 2).div
        ((hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_id' y).pow 2))
        p.ne').sub (dL hy.1 u)) using 1
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
      field_simp
      ring
    · intro y _
      positivity
  simpa [f, L, sub_nonneg] using h

lemma slopeMono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    slope a ≤ slope b := by
  apply rise slope
    (fun x => (2*x/(1-x^2)-L x)/(2*x^2) + 2*x/(1-x^2)^2) hab
  · intro x hx
    have p := lt_of_lt_of_le ha hx.1
    have u := lt_of_le_of_lt hx.2 hb
    have q : 0 < 1-x^2 := by nlinarith
    unfold slope
    convert (((dL p.le u).div ((hasDerivAt_id' x).const_mul 2)
      (by positivity)).add
      ((hasDerivAt_const x (1:ℝ)).div
        ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow 2))
        q.ne')) using 1
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    field_simp
    ring
  · intro x hx
    have p := lt_of_lt_of_le ha hx.1
    have u := lt_of_le_of_lt hx.2 hb
    exact add_nonneg
      (div_nonneg (sub_nonneg.mpr (logUpper p.le u)) (by positivity))
      (by positivity)

lemma supporting {r x : ℝ} (hr : 0 < r) (hu : r < 1)
    (hx : 0 ≤ x) (hv : x < 1) :
    F r + slope r * (x^2-r^2) ≤ F x := by
  let f := fun y : ℝ => F y - slope r * y^2
  let g := fun y : ℝ => 2*y*(slope y-slope r)
  have df (y : ℝ) (p : 0 ≤ y) (q : y < 1) :
      HasDerivAt f (g y) y := by
    unfold f F
    convert (((hasDerivAt_id' y).mul (dL p q)).sub
      (((hasDerivAt_id' y).pow 2).const_mul (slope r))) using 1
    rcases p.eq_or_lt with z | z
    · subst y
      simp [g, slope, L]
    · have h : 0 < 1-y^2 := by nlinarith
      have hy0 : y ≠ 0 := ne_of_gt z
      unfold g slope
      field_simp
      ring
  have h : f r ≤ f x := by
    rcases le_total r x with a | a
    · apply rise f g a
      · intro y hy
        exact df y (hr.le.trans hy.1) (lt_of_le_of_lt hy.2 hv)
      · intro y hy
        exact mul_nonneg (mul_nonneg (by norm_num) (hr.le.trans hy.1))
          (sub_nonneg.mpr (slopeMono hr hy.1 (lt_of_le_of_lt hy.2 hv)))
    · have e : -f x ≤ -f r := by
        apply rise (fun y => -f y) (fun y => -g y) a
        · intro y hy
          exact (df y (hx.trans hy.1) (lt_of_le_of_lt hy.2 hu)).neg
        · intro y hy
          have p := hx.trans hy.1
          rcases p.eq_or_lt with z | z
          · subst y
            simp [g]
          · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
              (by positivity) (sub_nonpos.mpr (slopeMono z hy.2 hu)))
      linarith
  unfold f at h
  linarith

namespace Chain
variable {n : ℕ} (C : Chain n)

def s (i k : Fin n) := (C.q i k - C.q k i)/(C.q i k + C.q k i)
def t := C.E (fun i k => C.s i k ^ 2)

lemma qp (i k : Fin n) : 0 ≤ C.q i k :=
  mul_nonneg (C.probPos i) (C.pos i k)

lemma reverse {i k : Fin n} (h : 0 < C.q i k) : 0 < C.q k i := by
  have p : 0 < C.P i k := by
    by_contra! e
    exact (not_lt_of_ge
      (mul_nonpos_of_nonneg_of_nonpos (C.probPos i) e)) h
  have m : C.q i k ≤ C.prob k := by
    rw [← C.stat k]
    exact single_le_sum (f := fun j => C.prob j * C.P j k)
      (fun j _ => C.qp j k) (Finset.mem_univ i)
  exact mul_pos (h.trans_le m) ((C.supp i k).mp p)

lemma emono {f g : Fin n → Fin n → ℝ}
    (h : ∀ i k, 0 < C.q i k → f i k ≤ g i k) :
    C.E f ≤ C.E g := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro k _
  rcases (C.qp i k).eq_or_lt with z | z
  · rw [← z, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (h i k z) z.le

lemma eadd (f g : Fin n → Fin n → ℝ) :
    C.E (fun i k => f i k + g i k) = C.E f + C.E g := by
  simp only [E, mul_add, sum_add_distrib]

lemma esub (f g : Fin n → Fin n → ℝ) :
    C.E (fun i k => f i k - g i k) = C.E f - C.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

lemma esc (a : ℝ) (f : Fin n → Fin n → ℝ) :
    C.E (fun i k => a * f i k) = a * C.E f := by
  unfold E
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

lemma ec (a : ℝ) : C.E (fun _ _ => a) = a := by
  unfold E q
  calc
    _ = ∑ i, C.prob i * a := by
      apply sum_congr rfl
      intro i _
      rw [← sum_mul, ← mul_sum, C.row, mul_one]
    _ = a := by rw [← sum_mul, C.mass, one_mul]

lemma orth (f : Fin n → Fin n → ℝ)
    (hf : ∀ i k, f i k = -f k i) :
    C.E (fun i k => C.s i k * f i k) = C.E f := by
  let z := fun i k => C.q i k * (C.s i k * f i k - f i k)
  have odd (i k : Fin n) : z i k = -z k i := by
    unfold z s
    rw [hf i k, add_comm (C.q k i) (C.q i k)]
    by_cases h : C.q i k + C.q k i = 0
    · have a : C.q i k = 0 := by linarith [C.qp i k, C.qp k i]
      have b : C.q k i = 0 := by linarith
      simp [a,b]
    · field_simp
      <;> ring
  have e : (∑ i, ∑ k, z i k) = -(∑ i, ∑ k, z i k) := by
    conv_rhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => odd i k
  have h : C.E (fun i k => C.s i k * f i k - f i k) = 0 := by
    change (∑ i, ∑ k, z i k) = 0
    linarith
  rw [C.esub] at h
  exact sub_eq_zero.mp h

lemma second : C.V + C.J^2 = C.M := by
  have e : C.V = C.E (fun i k =>
      C.j i k ^ 2 - (2*C.J)*C.j i k + C.J^2) := by
    unfold V
    congr 1
    funext i k
    ring
  rw [e, C.eadd, C.esub, C.esc, C.ec]
  change C.M - 2*C.J*C.J + C.J^2 + C.J^2 = C.M
  ring

lemma precision : C.J^2 ≤ C.M * C.t := by
  have hn : 0 ≤ C.M := by
    unfold M E
    exact sum_nonneg fun i _ => sum_nonneg fun k _ =>
      mul_nonneg (C.qp i k) (sq_nonneg _)
  have cs (a b : ℝ) :
      0 ≤ a^2*C.M - (2*a*b)*C.J + b^2*C.t := by
    have z : C.E (fun _ _ => 0) ≤ C.E (fun i k =>
        a^2*C.j i k^2 - (2*a*b)*(C.s i k*C.j i k) +
          b^2*C.s i k^2) := by
      apply C.emono
      intro i k _
      nlinarith [sq_nonneg (a*C.j i k-b*C.s i k)]
    rw [C.ec, C.eadd, C.esub, C.esc, C.esc, C.esc,
      C.orth C.j C.anti] at z
    exact z
  rcases hn.eq_or_lt with z | z
  · have e := cs (C.t+1) C.J
    have ht : 0 ≤ C.t := by
      unfold t E
      exact sum_nonneg fun i _ => sum_nonneg fun k _ =>
        mul_nonneg (C.qp i k) (sq_nonneg _)
    rw [← z] at e ⊢
    nlinarith [mul_nonneg ht (sq_nonneg C.J)]
  · have h := cs C.J C.M
    apply le_of_mul_le_mul_left _ z
    nlinarith

lemma envelope (r : ℝ) (hr : 0 < r) (hu : r < 1)
    (h : C.A * r^2 * (C.V + C.J^2) ≤ C.J^2)
    (hj : C.J ≠ 0) :
    C.A * F r ≤ C.S := by
  have hm : 0 < C.M := by
    rw [← C.second]
    have hv : 0 ≤ C.V := by
      unfold V E
      exact sum_nonneg fun i _ => sum_nonneg fun k _ =>
        mul_nonneg (C.qp i k) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos hv (sq_pos_of_ne_zero hj)
  rw [C.second] at h
  have ht : C.A * r^2 ≤ C.t := by
    apply le_of_mul_le_mul_right _ hm
    rw [mul_comm C.t]
    exact h.trans C.precision
  have hl : 0 ≤ L r := by
    unfold L
    exact sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  have hs : 0 ≤ slope r := by
    have q : 0 < 1-r^2 := by nlinarith
    unfold slope
    positivity
  let a := fun i k : Fin n => if i = k then (0:ℝ) else 1
  let l := fun i k => log (C.q i k / C.q k i)
  have odd (i k : Fin n) : l i k = -l k i := by
    unfold l
    rw [← Real.log_inv, inv_div]
  have cell : C.E (fun i k =>
      (F r - slope r*r^2)*a i k + slope r*C.s i k^2) ≤
      C.E (fun i k => C.s i k*l i k) := by
    apply C.emono
    intro i k p
    have q := C.reverse p
    by_cases e : i = k
    · subst k
      simp [a,s]
    have d : 0 < C.q i k + C.q k i := by linarith
    have lo : -1 < C.s i k := by
      unfold s
      rw [lt_div_iff₀ d]
      linarith
    have hi : C.s i k < 1 := by
      unfold s
      rw [div_lt_iff₀ d]
      linarith
    have eq : L (C.s i k) = l i k := by
      unfold L l
      have hp : 0 < 1 + C.s i k := by linarith
      have hm : 0 < 1 - C.s i k := by linarith
      rw [← Real.log_div hp.ne' hm.ne']
      apply congrArg Real.log
      apply (div_eq_div_iff hm.ne' q.ne').2
      unfold s
      field_simp
      <;> ring
    have z := supporting hr hu (abs_nonneg (C.s i k))
      (abs_lt.mpr ⟨lo,hi⟩)
    have even : F |C.s i k| = C.s i k*l i k := by
      rcases le_total 0 (C.s i k) with h0 | h0
      · rw [abs_of_nonneg h0, F, eq]
      · rw [abs_of_nonpos h0, F, ← eq]
        unfold L
        rw [show 1 + -C.s i k = 1-C.s i k by ring,
            show 1 - -C.s i k = 1+C.s i k by ring]
        ring
    rw [even, sq_abs] at z
    simp only [a, if_neg e, mul_one]
    linarith
  rw [C.eadd, C.esc, C.esc, C.orth l odd] at cell
  change (F r - slope r*r^2)*C.A + slope r*C.t ≤ C.S at cell
  nlinarith [mul_le_mul_of_nonneg_left ht hs]

end Chain

def triangle (r : ℝ) (hr : 0 < r) (hu : r < 1) : Chain 3 where
  prob _ := 1/3
  P i k := if i = k then 0 else (1+current i k*r)/2
  j := current
  probPos := by intro i; norm_num
  mass := by norm_num [Fin.sum_univ_succ]
  pos := by
    intro i k
    fin_cases i <;> fin_cases k <;>
      norm_num [current] <;> linarith
  row := by
    intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ,current] <;> ring
  stat := by
    intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ,current] <;> ring
  supp := by
    intro i k
    fin_cases i <;> fin_cases k <;>
      norm_num [current] <;> constructor <;> intro h <;> linarith
  anti := by
    intro i k
    fin_cases i <;> fin_cases k <;> norm_num [current]

lemma triangleExact (r : ℝ) (hr : 0 < r) (hu : r < 1) :
    let C := triangle r hr hu
    C.J = r ∧ C.V = 1-r^2 ∧ C.A = 1 ∧ C.S = F r ∧
    ∀ T : ℕ, 0 < T → C.VT T = 1-r^2 := by
  let C := triangle r hr hu
  have hj : C.J = r := by
    norm_num [C, Chain.J, Chain.E, Chain.q, triangle,
      Fin.sum_univ_succ, current]
    <;> ring
  have hv : C.V = 1-r^2 := by
    unfold Chain.V
    rw [hj]
    norm_num [C, Chain.E, Chain.q, triangle, Fin.sum_univ_succ,current]
    <;> ring
  have ha : C.A = 1 := by
    norm_num [C, Chain.A, Chain.E, Chain.q, triangle,
      Fin.sum_univ_succ,current]
    <;> ring
  have hp : 0 < 1+r := by linarith
  have hm : 0 < 1-r := by linarith
  have el (i k : Fin 3) :
      log (C.q i k / C.q k i) = C.j i k * L r := by
    have e₁ :
        log ((1/3*((1+r)/2))/(1/3*((1 + -1*r)/2))) = L r := by
      have hden : 0 < (1:ℝ)/3*((1 + -1*r)/2) := by linarith
      rw [show (1/3*((1+r)/2))/(1/3*((1 + -1*r)/2)) =
          (1+r)/(1-r) from
          (div_eq_div_iff hden.ne' hm.ne').2 (by ring)]
      exact Real.log_div hp.ne' hm.ne'
    have e₂ :
        log ((1/3*((1 + -1*r)/2))/(1/3*((1+r)/2))) = -L r := by
      rw [← inv_div, Real.log_inv, e₁]
    fin_cases i <;> fin_cases k <;>
      norm_num [C, Chain.q, triangle, current] at e₁ e₂ ⊢ <;>
      first | exact e₁ | exact e₂ | assumption
  have hs : C.S = F r := by
    unfold Chain.S
    simp_rw [el]
    unfold Chain.E
    simp only [← mul_assoc, ← sum_mul]
    change C.J * L r = _
    rw [hj]
    rfl
  have recsum (T : ℕ) (i : Fin 3) :
      C.meanSum T i = 0 ∧ C.varianceSum T i = (T:ℝ)*(1-r^2) := by
    induction T generalizing i with
    | zero => simp [Chain.meanSum, Chain.varianceSum]
    | succ T ih =>
      have e (k : Fin 3) := (ih k).1
      have v (k : Fin 3) := (ih k).2
      rw [Chain.meanSum, Chain.varianceSum]
      simp only [e,v,hj]
      fin_cases i <;>
        norm_num [C,triangle,current,Fin.sum_univ_succ] <;>
        constructor <;> ring
  refine ⟨hj,hv,ha,hs,?_⟩
  intro T hT
  have e (i : Fin 3) := (recsum T i).2
  change C.VT T = _
  unfold Chain.VT
  simp only [e, ← sum_mul, C.mass, one_mul]
  have p : (T:ℝ) ≠ 0 := by positivity
  field_simp

lemma smallProduct (δ : ℝ) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ r : ℝ, a < r → r < 1 →
      (1-r^2) / r^2 * F r < δ := by
  let c := δ/32
  have hc : 0 < c := by unfold c; positivity
  let a := max (1/2:ℝ) (1-δ*c/16)
  have ha : 0 < a :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)
  have hu : a < 1 := by
    apply max_lt (by norm_num)
    linarith [mul_pos hδ hc]
  refine ⟨a,ha,hu,?_⟩
  intro r ar ru
  have rp := ha.trans ar
  have rb : 1/2 < r := lt_of_le_of_lt (le_max_left _ _) ar
  have rd : 1-δ*c/16 < r := lt_of_le_of_lt (le_max_right _ _) ar
  have p : 0 < 1+r := by linarith
  have m : 0 < 1-r := by linarith
  have t : 0 < (1+r)/(1-r) := div_pos p m
  have e := Real.log_le_sub_one_of_pos (mul_pos hc t)
  have f := Real.log_le_sub_one_of_pos (inv_pos.mpr hc)
  rw [Real.log_mul hc.ne' t.ne', Real.log_div p.ne' m.ne'] at e
  rw [Real.log_inv] at f
  have l : L r ≤ c*((1+r)/(1-r)) + c⁻¹ := by
    unfold L
    linarith
  have l' : (1-r)*L r ≤ c*(1+r)+(1-r)/c := by
    calc
      _ ≤ (1-r)*(c*((1+r)/(1-r))+c⁻¹) :=
        mul_le_mul_of_nonneg_left l m.le
      _ = _ := by field_simp
  have d : (1-r)/c < δ/16 := by
    rw [div_lt_iff₀ hc]
    linarith
  have b : (1-r)*L r < δ/8 := by
    have w : c*(1+r) < δ/16 := by
      have z := mul_lt_mul_of_pos_left (show 1+r < 2 by linarith) hc
      unfold c at *
      linarith
    linarith
  have lp : 0 ≤ L r :=
    sub_nonneg.mpr (Real.log_le_log m (by linarith))
  calc
    _ = ((1+r)/r)*((1-r)*L r) := by
      unfold F
      field_simp
      <;> ring
    _ ≤ 4*((1-r)*L r) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg m.le lp)
      rw [div_le_iff₀ rp]
      linarith
    _ < δ := by linarith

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
  refine ⟨fun n C r => C.envelope r, ?_⟩
  intro δ hd
  obtain ⟨a, ha, hu, H⟩ := smallProduct δ hd
  refine ⟨a, ha, hu, ?_⟩
  intro r ar ru rp
  let C := triangle r rp ru
  obtain ⟨j, v, ac, s, w⟩ := triangleExact r rp ru
  have l : 0 < L r := by
    unfold L
    exact sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))
  have z := H r ar ru
  refine ⟨C, fun _ => rfl, fun _ _ => rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [s]
    exact mul_pos rp l
  · rw [s, ac, one_mul]
  · rw [v, j, s]
    exact z
  · intro T hT
    rw [w T hT, v, j, s]
    exact ⟨rfl, z⟩

end Clock
end Thermodynamics

end
