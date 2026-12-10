import Submission.Statements

/-! Independent sampling on a finite set, with a generating function on each restriction. -/

namespace EG.ReserveSampling
open Finset

variable {α ι : Type*}

private def weight (E : Finset α) (p : ℝ) (J : Finset α) : ℝ :=
  p ^ J.card * (1-p) ^ (E.card - J.card)

private theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (E J : Finset α) :
    0 ≤ weight E p J := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr h1) _)

/-- Probability of a predicate when each member of `E` is selected with probability `p`. -/
noncomputable def mass (E : Finset α) (p : ℝ) (B : Finset α → Prop) : ℝ := by
  classical exact ∑ J ∈ E.powerset, if B J then weight E p J else 0

theorem mass_impossible {E : Finset α} {p : ℝ} {B : Finset α → Prop}
    (h : ∀ J ⊆ E, ¬ B J) : mass E p B = 0 := by
  classical
  exact sum_eq_zero fun J hJ => if_neg (h J (mem_powerset.mp hJ))

theorem exists_not_of_mass_lt_one {E : Finset α} {p : ℝ} {B : Finset α → Prop}
    (h : mass E p B < 1) : ∃ J ⊆ E, ¬ B J := by
  classical
  by_contra! hn
  have heq : mass E p B = ∑ J ∈ E.powerset, weight E p J :=
    sum_congr rfl fun J hJ => if_pos (hn J (mem_powerset.mp hJ))
  simp only [weight, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow] at heq
  linarith

theorem mass_or_le {E : Finset α} {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (B C : Finset α → Prop) : mass E p (fun J => B J ∨ C J) ≤ mass E p B + mass E p C := by
  classical
  simp only [mass, ← sum_add_distrib]
  apply sum_le_sum
  intro J _
  have hw := weight_nonneg hp h1 E J
  by_cases hb : B J <;> by_cases hc : C J <;> simp [hb, hc, hw]

theorem mass_exists_le {E : Finset α} {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (I : Finset ι) (B : ι → Finset α → Prop) :
    mass E p (fun J => ∃ i ∈ I, B i J) ≤ ∑ i ∈ I, mass E p (B i) := by
  classical
  simp only [mass]
  rw [sum_comm (s := I)]
  apply sum_le_sum
  intro J _
  have nn (i : ι) (_ : i ∈ I) : 0 ≤ (if B i J then weight E p J else 0) :=
    ite_nonneg (weight_nonneg hp h1 E J) le_rfl
  split_ifs with h
  · obtain ⟨i, hi, hiJ⟩ := h
    simpa only [if_pos hiJ] using single_le_sum nn hi
  · exact sum_nonneg nn

variable [DecidableEq α]

/-- The product generating function on `D ⊆ E` (all the other coordinates integrate to 1). -/
private theorem gen {E D : Finset α} (hD : D ⊆ E) (p t : ℝ) :
    ∑ J ∈ E.powerset, weight E p J * t ^ (J ∩ D).card = (p*t + (1-p)) ^ D.card := by
  classical
  let f (i : α) := if i ∈ D then t else 1
  calc
    _ = ∑ J ∈ E.powerset, (∏ i ∈ J, p * f i) * ∏ _i ∈ E \ J, (1-p) := by
      refine sum_congr rfl fun J hJ => ?_
      simp only [f, prod_mul_distrib, prod_ite_mem, prod_const, weight,
        card_sdiff_of_subset (mem_powerset.mp hJ)]
      ring
    _ = ∏ i ∈ E, (p * f i + (1-p)) := (prod_add ..).symm
    _ = ∏ i ∈ E, (if i ∈ D then p*t+(1-p) else 1) := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ D <;> simp [f, hi]
    _ = _ := by rw [prod_ite_mem, inter_eq_right.mpr hD, prod_const]

/-- Exponential Markov bound. Positive and negative tilts give the two tails. -/
theorem mass_exp_le {E D : Finset α} {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (hD : D ⊆ E)
    (B : Finset α → Prop) (θ s : ℝ)
    (hs : ∀ J ⊆ E, B J → s ≤ θ * ((J ∩ D).card : ℝ)) :
    mass E p B ≤ Real.exp (p*D.card*(Real.exp θ - 1) - s) := by
  classical
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mass, sum_mul]
  calc
    _ ≤ ∑ J ∈ E.powerset, weight E p J * Real.exp θ ^ (J ∩ D).card := by
      refine sum_le_sum fun J hJ => ?_
      split_ifs with hb
      · apply mul_le_mul_of_nonneg_left _ (weight_nonneg hp h1 ..)
        rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_comm]
        exact hs J (mem_powerset.mp hJ) hb
      · rw [zero_mul]
        exact mul_nonneg (weight_nonneg hp h1 ..) (pow_nonneg (Real.exp_nonneg _) _)
    _ = _ := gen hD p (Real.exp θ)
    _ ≤ Real.exp (p * (Real.exp θ - 1)) ^ D.card := by
      apply pow_le_pow_left₀ (add_nonneg (mul_nonneg hp (Real.exp_nonneg _)) (sub_nonneg.mpr h1))
      linarith only [Real.add_one_le_exp (p*(Real.exp θ - 1))]
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- The usual `(e m / z)^z` upper tail, with `m` any positive upper bound on the mean. -/
theorem upper_tail {E D : Finset α} {p m z : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (hD : D ⊆ E)
    (hm : p*D.card ≤ m) (hm0 : 0 < m) (hmz : m ≤ z) (B : Finset α → Prop)
    (hb : ∀ J ⊆ E, B J → z ≤ ((J ∩ D).card : ℝ)) :
    mass E p B ≤ (Real.exp 1 * m / z)^z := by
  have hz := hm0.trans_le hmz
  have hratio : 1 ≤ z / m := (one_le_div hm0).mpr hmz
  let θ := Real.log (z/m)
  have hθ : 0 ≤ θ := Real.log_nonneg hratio
  have heθ : Real.exp θ = z/m := Real.exp_log (div_pos hz hm0)
  apply (mass_exp_le hp h1 hD B θ (θ*z) (fun J hJ h => mul_le_mul_of_nonneg_left (hb J hJ h) hθ)).trans
  rw [heθ, Real.rpow_def_of_pos (div_pos (mul_pos (Real.exp_pos _) hm0) hz), Real.exp_le_exp,
    Real.log_div (mul_pos (Real.exp_pos _) hm0).ne' hz.ne',
    Real.log_mul (Real.exp_pos _).ne' hm0.ne', Real.log_exp]
  have hmean := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hratio)
  have heq : m*(z/m - 1) = z-m := by field_simp
  dsimp [θ]
  rw [Real.log_div hz.ne' hm0.ne']
  linarith only [hmean, heq, hm0]

/-- Half-mean lower tail via the tilt `-1`. -/
theorem lower_tail {E D : Finset α} {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (hD : D ⊆ E)
    (B : Finset α → Prop) (hb : ∀ J ⊆ E, B J → ((J ∩ D).card : ℝ) ≤ p*D.card/2) :
    mass E p B ≤ Real.exp (-(p*D.card)/8) := by
  apply (mass_exp_le hp h1 hD B (-1) (-(p*D.card)/2) (fun J hJ h => by linarith only [hb J hJ h])).trans
  apply Real.exp_le_exp.mpr
  have he : Real.exp (-1) ≤ 3/8 := Real.exp_neg_one_lt_d9.le.trans (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hp (Nat.cast_nonneg (α := ℝ) D.card))]

end EG.ReserveSampling
