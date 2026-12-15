import FormalConjecturesUtil

/-!
# Sampling subject to a cap

We use the weights of a product measure conditioned on an upper bound on block sizes.
The sums below are unnormalized. An exponential moment bound survives conditioning,
and controls the loss in inclusion probability at each point.
-/

open Finset Real

namespace Erdos1159.Selection

variable {α ι : Type} [DecidableEq α] (B : ι → Finset α) (C : ℕ)

/-- Feasible samples under the upper restriction. -/
def Capped (S : Finset α) : Prop := ∀ i, #(S ∩ B i) ≤ C

open scoped Classical in
noncomputable def weight (x : ℝ) (S : Finset α) : ℝ :=
  if Capped B C S then x ^ #S else 0

noncomputable def mass (x : ℝ) (E : Finset α) : ℝ :=
  ∑ S ∈ E.powerset, weight B C x S

variable {B C} {x p : ℝ}

lemma weight_nonneg (hx : 0 ≤ x) (S : Finset α) : 0 ≤ weight B C x S := by
  unfold weight
  split <;> positivity

lemma mass_pos (hx : 0 ≤ x) (E : Finset α) : 0 < mass B C x E := by
  apply sum_pos' (fun S _ => weight_nonneg hx S)
  refine ⟨∅, by simp, ?_⟩
  simp [weight, Capped]

lemma weight_insert_le (hx : 0 ≤ x) {S : Finset α} {a : α} (ha : a ∉ S) :
    weight B C x (insert a S) ≤ x * weight B C x S := by
  by_cases hc : Capped B C (insert a S)
  · have hc' : Capped B C S := fun i =>
      (card_le_card (inter_subset_inter (subset_insert a S) (Subset.refl (B i)))).trans (hc i)
    simp only [weight, if_pos hc, if_pos hc', card_insert_of_notMem ha, pow_succ', le_refl]
  · rw [show weight B C x (insert a S) = 0 from if_neg hc]
    exact mul_nonneg hx (weight_nonneg hx _)

private lemma upper_step (hp : p < 1) (hpx : (1-p)*x = p)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hvu : v ≤ x*u) :
    u + exp 1 * v ≤ exp ((exp 1 - 1) * p) * (u + v) := by
  have h₁ : v ≤ p * (u + v) := by
    have h := mul_le_mul_of_nonneg_left hvu (sub_nonneg.mpr hp.le)
    rw [← mul_assoc, hpx] at h
    linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (one_le_exp zero_le_one))
  have h₃ := mul_le_mul_of_nonneg_right (add_one_le_exp ((exp 1 - 1) * p)) (add_nonneg hu hv)
  linarith

/-- Unnormalized exponential moment on an arbitrary set of points, even if points
outside `E` are forbidden in advance. -/
theorem moment (hx : 0 ≤ x) (hp : 0 ≤ p) (hp' : p < 1) (hpx : (1-p)*x = p)
    (E R : Finset α) :
    (∑ S ∈ E.powerset, weight B C x S * exp (#(S ∩ R) : ℝ)) ≤
      exp ((exp 1 - 1) * p * #R) * mass B C x E := by
  induction R using Finset.induction_on with
  | empty => simp [mass]
  | @insert a R ha ih =>
    let t := (exp 1 - 1) * p
    let g (S : Finset α) := weight B C x S * exp (#(S ∩ R) : ℝ)
    have hg (S : Finset α) : 0 ≤ g S := mul_nonneg (weight_nonneg hx S) (exp_pos _).le
    refine le_trans (b := exp t * ∑ S ∈ E.powerset, g S) ?_ ?_
    · by_cases he : a ∈ E
      · rw [← insert_erase he, sum_powerset_insert (notMem_erase _ _),
          sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib, ← sum_add_distrib, mul_sum]
        refine sum_le_sum fun S hS => ?_
        have h : a ∉ S := fun h => notMem_erase _ _ (mem_powerset.mp hS h)
        have hs : insert a S ∩ insert a R = insert a (S ∩ R) := by ext; simp; tauto
        rw [inter_insert_of_notMem h, hs, card_insert_of_notMem (show a ∉ S ∩ R by simp [h]),
          Nat.cast_add, Nat.cast_one, exp_add]
        have u := upper_step hp' hpx (weight_nonneg (B := B) (C := C) hx S)
          (weight_nonneg hx (insert a S)) (weight_insert_le hx h)
        have v := mul_le_mul_of_nonneg_right u (exp_pos (#(S ∩ R) : ℝ)).le
        unfold g t
        rw [insert_inter_of_notMem ha]
        linarith
      · rw [mul_sum]
        refine sum_le_sum fun S hS => ?_
        have h : a ∉ S := fun h => he (mem_powerset.mp hS h)
        rw [inter_insert_of_notMem h]
        exact le_mul_of_one_le_left (hg S)
          (one_le_exp (mul_nonneg (sub_nonneg.mpr (one_le_exp zero_le_one)) hp))
    · rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm,
        exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (exp_pos _).le

/-- The penalty used both for the exponential moment and for repair. -/
noncomputable def cost (B : ι → Finset α) (C : ℕ) (S : Finset α) (i : ι) : ℝ :=
  exp ((#(S ∩ B i) : ℝ) - C)

lemma cost_mean (hx : 0 ≤ x) (hp : 0 ≤ p) (hp' : p < 1) (hpx : (1-p)*x = p)
    (E : Finset α) (i : ι) :
    (∑ S ∈ E.powerset, weight B C x S * cost B C S i) ≤
      exp ((exp 1 - 1) * p * #(B i) - C) * mass B C x E := by
  simp only [cost, exp_sub, ← mul_div_assoc, ← sum_div]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (moment hx hp hp' hpx E (B i)) (exp_pos _).le

variable [Fintype ι]

/-- An insertion can fail only when it touches a saturated block. -/
private lemma weight_insert_ge (hx : 0 ≤ x) {S : Finset α} {a : α} (ha : a ∉ S) :
    x * (weight B C x S - ∑ i with a ∈ B i, weight B C x S * cost B C S i) ≤
      weight B C x (insert a S) := by
  have hsum : 0 ≤ ∑ i with a ∈ B i, weight B C x S * cost B C S i :=
    sum_nonneg fun _ _ => mul_nonneg (weight_nonneg hx _) (exp_pos _).le
  by_cases hs : Capped B C S
  · by_cases ht : Capped B C (insert a S)
    · refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ hsum) hx) ?_
      simp [weight, hs, ht, card_insert_of_notMem ha, pow_succ']
    · unfold Capped at ht
      push Not at ht
      obtain ⟨i, hi⟩ := ht
      have hi' : a ∈ B i := by
        by_contra h
        rw [insert_inter_of_notMem h] at hi
        exact (hs i).not_gt hi
      rw [insert_inter_of_mem hi', card_insert_of_notMem (show a ∉ S ∩ B i by simp [ha])] at hi
      have hcost : 1 ≤ cost B C S i := by
        apply one_le_exp
        exact sub_nonneg.mpr (by exact_mod_cast Nat.le_of_lt_succ hi)
      have hbad : weight B C x S ≤ ∑ j with a ∈ B j, weight B C x S * cost B C S j :=
        le_trans (le_mul_of_one_le_right (weight_nonneg hx _) hcost)
          (single_le_sum (f := fun j => weight B C x S * cost B C S j)
            (fun _ _ => mul_nonneg (weight_nonneg hx _) (exp_pos _).le) (by simp [hi']))
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr hbad))
        (weight_nonneg hx _)
  · have h0 : weight B C x S = 0 := if_neg hs
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr (h0.le.trans hsum)))
      (weight_nonneg hx _)

/-- Parameters for the weighted choice. `x` is the activity, `p` the unconditioned
inclusion probability, and `D` an upper bound on saturation near one point. -/
structure Control (B : ι → Finset α) (C r : ℕ) (x p D : ℝ) : Prop where
  sizes : ∀ i, #(B i) = r
  degrees : ∀ a, #{i | a ∈ B i} ≤ r
  hx : 0 ≤ x
  hp : 0 ≤ p
  hp' : p < 1
  hpx : (1-p)*x = p
  high : r * exp ((exp 1 - 1) * p * r - C) ≤ D
  small : D ≤ 1 / 64

variable {r : ℕ} {D : ℝ}

private lemma one_step {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : p < 1)
    (hpx : (1-p)*x = p) (hD : 0 ≤ p * D) (h : x * (u - D*u) ≤ v) :
    u ≤ exp (-(p * (1-D))) * (u + v) := by
  have h' := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp.le)
  rw [← mul_assoc, hpx] at h'
  exact le_trans (by nlinarith [mul_nonneg hD hv] : u ≤ (1-p*(1-D))*(u+v))
    (mul_le_mul_of_nonneg_right (one_sub_le_exp_neg _) (add_nonneg hu hv))

lemma Control.mass_insert (H : Control B C r x p D) {E : Finset α} {a : α} (ha : a ∉ E) :
    mass B C x E ≤ exp (-(p * (1-D))) * mass B C x (insert a E) := by
  let Z := mass B C x E
  let W := ∑ S ∈ E.powerset, weight B C x (insert a S)
  have hz : 0 ≤ Z := (mass_pos H.hx E).le
  have hw : 0 ≤ W := sum_nonneg fun _ _ => weight_nonneg H.hx _
  have htotal : (∑ S ∈ E.powerset, ∑ i with a ∈ B i, weight B C x S * cost B C S i) ≤ D * Z := by
    let b := exp ((exp 1 - 1) * p * r - C)
    have hb : 0 ≤ b := (exp_pos _).le
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ univ.filter (fun i => a ∈ B i), b * Z := by
        refine sum_le_sum fun i _ => ?_
        simpa only [H.sizes] using cost_mean (B := B) (C := C) H.hx H.hp H.hp' H.hpx E i
      _ ≤ D * Z := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ H.high) hz
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast H.degrees a) hb
  have hstep : x * (Z - D*Z) ≤ W := by
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left htotal _) H.hx) ?_
    unfold Z mass W
    rw [← sum_sub_distrib, mul_sum]
    exact sum_le_sum fun S hS => weight_insert_ge H.hx (fun hh => ha (mem_powerset.mp hS hh))
  have hzw : mass B C x (insert a E) = Z + W := sum_powerset_insert ha _
  rw [hzw]
  have hD : 0 ≤ D := le_trans (by positivity) H.high
  exact one_step hz hw H.hp' H.hpx (mul_nonneg H.hp hD) hstep

/-- Probability of missing a prescribed subset, times the total mass. -/
theorem Control.missed (H : Control B C r x p D) [Fintype α] (R : Finset α) :
    (∑ S ∈ (univ : Finset α).powerset,
        weight B C x S * (if #(S ∩ R) = 0 then 1 else 0)) ≤
      exp (-(p * (1-D)) * #R) * mass B C x univ := by
  have bound (E U : Finset α) (dis : Disjoint E U) :
      mass B C x E ≤ exp (-(p * (1-D)) * #U) * mass B C x (E ∪ U) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a U ha ih =>
      have h : a ∉ E := fun hh => disjoint_left.mp dis hh (by simp)
      specialize ih (dis.mono_right (subset_insert a U))
      have h' := H.mass_insert (E := E ∪ U) (a := a) (by simp [ha, h])
      rw [union_insert, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
        exp_add, mul_assoc]
      exact le_trans ih (mul_le_mul_of_nonneg_left h' (exp_pos _).le)
  have eq : univ.powerset.filter (fun S => #(S ∩ R) = 0) = (univ \ R).powerset := by
    ext S
    simp [subset_sdiff, disjoint_iff_inter_eq_empty]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, eq]
  have h := bound (univ \ R) R sdiff_disjoint
  rwa [sdiff_union_of_subset (subset_univ R)] at h

end Erdos1159.Selection
