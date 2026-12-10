import Mathlib

/-! # Weighted baseline choice on the short rows of quantized words -/

open Finset Real
open scoped BigOperators

namespace Erdos138.Baseline

/-- Elementary finite Rademacher moment bound, summed over the whole space of bit tables. -/
private theorem sum_exp_table {A : Type*} [Fintype A] [DecidableEq A] (p : A → ℝ) (c : Bool) :
    ∑ b : A → Bool, Real.exp (∑ a, if b a = c then -p a else p a) ≤
      (Fintype.card (A → Bool) : ℝ) * Real.exp (∑ a, p a ^ 2 / 2) := by
  classical
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (fun (i : A) (x : Bool) =>
    Real.exp (if x = c then -p i else p i))]
  have h (a : A) : ∑ x : Bool, Real.exp (if x = c then -p a else p a) ≤
      2 * Real.exp (p a ^ 2 / 2) := by
    rw [Fintype.sum_bool]
    have h₁ := Real.cosh_le_exp_half_sq (p a)
    rw [Real.cosh_eq] at h₁
    cases c <;> simp <;> linarith
  calc
    _ ≤ ∏ a : A, (2 * Real.exp (p a ^ 2 / 2)) := by
      apply Finset.prod_le_prod
      · intro i hi; exact Finset.sum_nonneg fun j hj ↦ (Real.exp_pos _).le
      · intro i hi; exact h i
    _ = _ := by simp [Finset.prod_mul_distrib]

/-- A weight row is typically almost bisected, simultaneously on a small collection of rows.
The downstream short-cell weights are the number of positions with a given cell label (zero
on non-short cells). The conclusion counts positions, not just labels. -/
theorem choose_weights {A T : Type*} [Fintype A] (templates : Finset T) (w : T → A → ℕ)
    (k J : ℕ) (hJ : 0 < J)
    (hw : ∀ t ∈ templates, ∀ a, w t a ≤ J)
    (hsum : ∀ t ∈ templates, ∑ a, w t a ≤ k)
    (hEnt : 2 * (templates.card : ℝ) < Real.exp ((k : ℝ) / (50 * (J : ℝ)))) :
    ∃ b : A → Bool, ∀ t ∈ templates, 2 * k ≤ 5 * (∑ a, w t a) → ∀ c : Bool,
      k ≤ 10 * (∑ a, if b a = c then w t a else 0) := by
  classical
  let Z := (Fintype.card (A → Bool) : ℝ)
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hJR : (0:ℝ) < J := by exact_mod_cast hJ
  let E := Real.exp ((k : ℝ) / (50 * (J : ℝ)))
  let p (t : T) (a : A) := (w t a : ℝ) / (5 * (J : ℝ))
  let F (t : T) (c : Bool) (b : A → Bool) :=
    Real.exp (∑ a, if b a = c then -p t a else p t a)
  have hF (t : T) (ht : t ∈ templates) (c : Bool) : ∑ b : A → Bool, F t c b ≤ Z * E := by
    refine (sum_exp_table (p t) c).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hZ.le)
    calc
      ∑ a, (p t a)^2 / 2 ≤ ∑ a, (w t a : ℝ) / (50 * J) := by
        apply Finset.sum_le_sum; intro a ha
        have hw' : (w t a : ℝ) ≤ J := by exact_mod_cast hw t ht a
        dsimp [p]
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (w t a) : 0 ≤ (w t a : ℝ))]
      _ ≤ _ := by
        rw [← Finset.sum_div]
        gcongr
        exact_mod_cast hsum t ht
  let G (b : A → Bool) := ∑ t ∈ templates, ∑ c : Bool, F t c b
  have hG : ∑ b, G b ≤ Z * (2 * (templates.card : ℝ) * E) := by
    dsimp only [G]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ t ∈ templates, ∑ c : Bool, Z * E := by
        apply Finset.sum_le_sum; intro t ht; rw [Finset.sum_comm]; exact Finset.sum_le_sum (fun c hc => hF t ht c)
      _ = _ := by simp; ring
  have hex : ∃ b, G b ≤ 2 * (templates.card : ℝ) * E := by
    by_contra! h
    have hl := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun b (_ : b ∈ univ) => h b)
    have hcontra : Z * (2 * (templates.card : ℝ) * E) < ∑ b, G b := by simpa [Z] using hl
    exact (not_lt_of_ge hG) hcontra
  obtain ⟨b,hb⟩ := hex
  refine ⟨b, ?_⟩
  intro t ht hm c
  have hF_le : F t c b ≤ G b := by
    refine (Finset.single_le_sum (s := univ) (f := fun c' : Bool ↦ F t c' b)
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ c)).trans ?_
    exact Finset.single_le_sum (f := fun t' ↦ ∑ c' : Bool, F t' c' b)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)) ht
  have hexp : F t c b < Real.exp ((k : ℝ) / (25 * J)) := by
    refine hF_le.trans_lt <| hb.trans_lt ?_
    calc
      2 * (templates.card : ℝ) * E < E * E := mul_lt_mul_of_pos_right hEnt (Real.exp_pos _)
      _ = _ := by dsimp [E]; rw [←Real.exp_add]; congr 1; ring
  have hf := Real.exp_lt_exp.mp hexp
  have hsub : ∑ a, (if b a = c then -p t a else p t a) =
      (((∑ a, w t a : ℕ) : ℝ) - 2 * ((∑ a, if b a = c then w t a else 0 : ℕ) : ℝ)) / (5 * J) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro a ha
    by_cases he : b a = c <;> simp [he,p]
    ring
  rw [hsub] at hf
  have h₀ : (((∑ a, w t a : ℕ) : ℝ) - 2 * ((∑ a, if b a = c then w t a else 0 : ℕ) : ℝ)) * 5 < k := by
    field_simp at hf; linarith
  have hm' : 2 * (k : ℝ) ≤ 5 * ((∑ a, w t a : ℕ) : ℝ) := by exact_mod_cast hm
  have : (k : ℝ) ≤ 10 * ((∑ a, if b a = c then w t a else 0 : ℕ) : ℝ) := by linarith
  exact_mod_cast this

/-- Word version: `positions t` are the designated short indices of template `t`. -/
theorem choose_words {A T : Type*} [Fintype A] [DecidableEq A]
    (templates : Finset T) (k J : ℕ) (word : T → Fin k → A) (positions : T → Finset (Fin k))
    (hJ : 0 < J) (hshort : ∀ t ∈ templates, ∀ a,
      ((positions t).filter fun i ↦ word t i = a).card ≤ J)
    (hEnt : 2 * (templates.card : ℝ) < Real.exp ((k : ℝ) / (50 * (J : ℝ)))) :
    ∃ b : A → Bool, ∀ t ∈ templates, 2 * k ≤ 5 * (positions t).card → ∀ c : Bool,
      k ≤ 10 * ((positions t).filter fun i ↦ b (word t i) = c).card := by
  classical
  let w (t : T) (a : A) := ((positions t).filter fun i ↦ word t i = a).card
  have htot (t : T) : ∑ a, w t a = (positions t).card := by
    simpa [w] using Finset.sum_card_fiberwise_eq_card_filter (positions t) univ (word t)
  obtain ⟨b,hb⟩ := choose_weights templates w k J hJ hshort (fun t _ ↦ by
    rw [htot]; simpa using (positions t).card_le_univ) hEnt
  refine ⟨b,?_⟩
  intro t ht hm c
  have htotc : ∑ a, (if b a = c then w t a else 0) =
      ((positions t).filter fun i ↦ b (word t i) = c).card := by
    rw [← Finset.sum_filter]
    simpa [w] using Finset.sum_card_fiberwise_eq_card_filter (positions t)
      (univ.filter fun a ↦ b a = c) (word t)
  simpa [htotc] using hb t ht (htot t ▸ hm) c

end Erdos138.Baseline
#print axioms Erdos138.Baseline.choose_words
