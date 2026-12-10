import Submission.PaddedExp

/-! # Gated two-reveal Laplace bound for a weighted bipartite graph

The estimate is finite, with independent Bernoulli masks on both sides. No sign condition is
imposed on the tilt, edge weights, or centered exponent. -/

namespace Erdos66.GatedLaplace

open Finset Real

variable {L R V : Type*} [Fintype L] [Fintype R] [Fintype V] [DecidableEq L] [DecidableEq R] [DecidableEq V]

/-- Product of Bernoulli one-key masses. -/
noncomputable def mass (p : V → ℝ) (a : V → Bool) : ℝ := ∏ i, if a i then p i else 1 - p i

omit [DecidableEq V] in
theorem mass_nonneg (p : V → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) (a : V → Bool) : 0 ≤ mass p a :=
  prod_nonneg (fun i _ => by split <;> linarith [(hp i).1, (hp i).2])

/-- Finite Bernoulli Laplace transform factorization. -/
theorem linear_exact (p f : V → ℝ) :
    ∑ a : V → Bool, mass p a * exp (∑ i, if a i then f i else 0) =
      ∏ i, (1 + p i * (exp (f i)-1)) := by
  classical
  let F (i : V) (b : Bool) := (if b then p i else 1-p i) * exp (if b then f i else 0)
  calc
    _ = ∑ a : V→Bool, ∏ i, F i (a i) := by
      apply sum_congr rfl; intro a _
      rw [mass, Real.exp_sum, ← prod_mul_distrib]
    _ = ∏ i, ∑ b : Bool, F i b := (Fintype.prod_sum F).symm
    _ = _ := by
      apply prod_congr rfl; intro i _; simp [F]; ring

/-- Dominating the transform factor-by-factor by the exponential of its linear term. -/
theorem linear_le (p f : V → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    (∑ a : V → Bool, mass p a * exp (∑ i, if a i then f i else 0)) ≤
      exp (∑ i, p i * (exp (f i)-1)) := by
  rw [linear_exact, Real.exp_sum]
  apply prod_le_prod
  · intro i _
    have h := mul_nonneg (hp i).1 (Real.exp_nonneg (f i))
    linarith [(hp i).2]
  · intro i _; linarith [Real.add_one_le_exp (p i * (exp (f i)-1))]

/-- Weight on the active edges. -/
noncomputable def score (w : L → R → ℝ) (a : L→Bool) (b : R→Bool) : ℝ :=
  ∑ j, if b j then ∑ i, if a i then w i j else 0 else 0

/-- Cost of revealing a single left mask after the right averaging and the padded Jensen bound. -/
noncomputable def reveal (q : R → ℝ) (w : L → R → ℝ) (m : ℕ) (t : ℝ) (i : L) : ℝ :=
  ∑ j, q j * (exp ((m:ℝ)*t*w i j) - 1) / m

omit [DecidableEq L] in
/-- Integrating the rights first on a fixed left mask with capped active degrees. -/
theorem right_le (q : R → ℝ) (w : L → R → ℝ) (m : ℕ) (t : ℝ)
    (hq : ∀ j, q j ∈ Set.Icc 0 1) (hm : 0 < m) (a : L → Bool)
    (ha : ∀ j, (univ.filter (fun i => a i = true ∧ w i j ≠ 0)).card ≤ m) :
    (∑ b : R → Bool, mass q b * exp (t * score w a b)) ≤
      exp (∑ i, if a i then reveal q w m t i else 0) := by
  classical
  let f j i : ℝ := if a i then w i j else 0
  let g j := t * ∑ i, f j i
  have eqS (b) : t * score w a b = ∑ j, if b j then g j else 0 := by
    unfold score
    rw [mul_sum]; apply sum_congr rfl; intro j _; by_cases hb : b j = true <;> simp [hb,g,f]
  simp_rw [eqS]
  refine (linear_le q g hq).trans <| Real.exp_le_exp.mpr ?_
  have hrow (j) : exp (g j)-1 ≤ (∑ i, (exp ((m:ℝ)*t*f j i)-1)) / m := by
    have hc : (univ.filter (fun i => f j i ≠ 0)).card ≤ m := by
      refine le_trans (card_le_card ?_) (ha j)
      intro i hi
      have hh := (mem_filter.mp hi).2
      by_cases h : a i = true <;> simp [f,h] at hh ⊢; assumption
    have := PaddedExp.exp_sum_le_padded (f j) t hm hc
    dsimp only [g]; linarith
  calc
    _ ≤ ∑ j, q j * ((∑ i, (exp ((m:ℝ)*t*f j i)-1)) / m) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrow j) (hq j).1
    _ = ∑ i, ∑ j, q j * (exp ((m:ℝ)*t*f j i)-1) / m := by
      simp only [← mul_div_assoc, mul_sum, sum_div]; exact sum_comm
    _ = _ := by
      apply sum_congr rfl; intro i _; by_cases h : a i = true <;> simp [f,h,reveal]

/-- Signed gated MGF inequality. The gate may depend on the right mask as well; on its good
pairs only the *left*-active neighbors at each right key need be bounded. -/
theorem gated_le (p : L → ℝ) (q : R → ℝ) (w : L → R → ℝ) (G : (L→Bool) → (R→Bool) → Prop)
    [∀ a b, Decidable (G a b)] (m : ℕ) (t : ℝ) (hm : 0 < m)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ j, q j ∈ Set.Icc 0 1)
    (hG : ∀ a b, G a b → ∀ j, (univ.filter (fun i => a i = true ∧ w i j ≠ 0)).card ≤ m) :
    (∑ a : L→Bool, ∑ b : R→Bool, if G a b then mass p a * mass q b * exp (t * score w a b) else 0) ≤
      exp (∑ i, p i * (exp (reveal q w m t i)-1)) := by
  classical
  refine (le_trans ?_ (linear_le p (reveal q w m t) hp))
  apply sum_le_sum; intro a _
  by_cases h : ∃ b, G a b
  · obtain ⟨b,hb⟩ := h
    have hpos := mass_nonneg p hp a
    calc
      _ ≤ ∑ b', mass p a * (mass q b' * exp (t * score w a b')) := by
        apply sum_le_sum; intro b' _; split_ifs
        · rw [mul_assoc]
        · exact mul_nonneg hpos <| mul_nonneg (mass_nonneg q hq b') (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (right_le q w m t hq hm a (hG a b hb)) hpos
  · push Not at h; simp only [h, if_false, sum_const_zero]
    exact mul_nonneg (mass_nonneg p hp a) (Real.exp_nonneg _)

/-- Centering at any deterministic value only shifts the final exponential. -/
theorem gated_centered_le (p : L → ℝ) (q : R → ℝ) (w : L → R → ℝ) (G : (L→Bool) → (R→Bool) → Prop)
    [∀ a b, Decidable (G a b)] (m : ℕ) (t M : ℝ) (hm : 0 < m)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ j, q j ∈ Set.Icc 0 1)
    (hG : ∀ a b, G a b → ∀ j, (univ.filter (fun i => a i = true ∧ w i j ≠ 0)).card ≤ m) :
    (∑ a : L→Bool, ∑ b : R→Bool, if G a b then mass p a * mass q b * exp (t * (score w a b - M)) else 0) ≤
      exp ((∑ i, p i * (exp (reveal q w m t i)-1)) - t*M) := by
  rw [Real.exp_sub]
  have h := div_le_div_of_nonneg_right (gated_le p q w G m t hm hp hq hG) (Real.exp_nonneg (t*M))
  refine le_trans (le_of_eq ?_) h
  simp only [sum_div, mul_sub, Real.exp_sub, ← mul_div_assoc]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; split_ifs <;> simp

end Erdos66.GatedLaplace
