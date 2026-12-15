import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A measure on set families

Give each size of subset of `U` the same probability, and each subset of a given
size the same probability. This is the law of a uniformly chosen prefix of a
uniformly ordered `U`. We use two properties:

* for an increasing event, the probabilities of being pivotal sum to at most one;
* failure probabilities are subadditive for disjoint occurrence.

For the latter, the key observation is that the set of differences of comparable
members of *any* family has measure at least that of the family.
-/

namespace Erdos548.Prefix

open Finset

variable {α : Type*} [DecidableEq α]

private def weight (U S : Finset α) : ℚ :=
  (S.card.factorial : ℚ) * (U \ S).card.factorial / (U.card + 1).factorial

/-- Average of a function on a random prefix. -/
def avg (U : Finset α) (f : Finset α → ℚ) : ℚ :=
  ∑ S ∈ U.powerset, weight U S * f S

lemma avg_mono {U : Finset α} {f g : Finset α → ℚ}
    (h : ∀ S ⊆ U, f S ≤ g S) : avg U f ≤ avg U g := by
  unfold avg
  exact sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h S (mem_powerset.mp hS))
    (by unfold weight; positivity)

lemma avg_compl (U : Finset α) (f : Finset α → ℚ) :
    avg U (fun S => f (U \ S)) = avg U f := by
  unfold avg
  refine sum_bij' (fun S _ => U \ S) (fun S _ => U \ S)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro S hS
  simp only [weight, Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS)]
  rw [mul_comm ((U \ S).card.factorial : ℚ)]

private lemma weight_full (U : Finset α) :
    ((U.card : ℚ) + 1) * weight U U = 1 := by
  simp only [weight, Finset.sdiff_self, card_empty, Nat.factorial_zero, Nat.factorial_succ,
    Nat.cast_one, Nat.cast_mul, Nat.cast_add]
  have hf : (U.card.factorial : ℚ) ≠ 0 := by positivity
  field_simp

private lemma weight_erase (U S : Finset α) {i : α} (hi : i ∈ U \ S) :
    ((U \ S).card : ℚ) * weight (U.erase i) S = ((U.card : ℚ) + 1) * weight U S := by
  have hiU := (mem_sdiff.mp hi).1
  have hU : (U.erase i).card + 1 = U.card := card_erase_add_one hiU
  have hS : ((U.erase i) \ S).card + 1 = (U \ S).card := by
    rw [erase_sdiff_comm, card_erase_add_one hi]
  unfold weight
  rw [hU, Nat.factorial_succ, ← hS, Nat.factorial_succ]
  push_cast
  have hf : (U.card.factorial : ℚ) ≠ 0 := by positivity
  field_simp

private lemma sum_weight_erase {U S : Finset α} (h : S ⊆ U) :
    ∑ i ∈ U \ S, weight (U.erase i) S =
      ((U.card : ℚ) + 1) * weight U S - if S = U then 1 else 0 := by
  by_cases he : S = U
  · subst S
    simp [weight_full]
  rw [if_neg he, sub_zero]
  have hp : 0 < (U \ S).card := by
    rw [card_sdiff_of_subset h]
    exact Nat.sub_pos_of_lt (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, he⟩))
  apply mul_left_cancel₀ (show ((U \ S).card : ℚ) ≠ 0 from by positivity)
  rw [mul_sum]
  exact (sum_congr rfl fun i hi => weight_erase U S hi).trans (by simp)

/-- The mass on all proper subsets can be computed by deleting one element. -/
lemma sum_erase_avg (U : Finset α) (f : Finset α → ℚ) :
    ∑ i ∈ U, avg (U.erase i) f = ((U.card : ℚ) + 1) * avg U f - f U := by
  calc
    ∑ i ∈ U, avg (U.erase i) f =
        ∑ i ∈ U, ∑ S ∈ U.powerset, if i ∉ S then weight (U.erase i) S * f S else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter]
      have hh : {S ∈ U.powerset | i ∉ S} = (U.erase i).powerset := by
        ext S
        simp only [mem_filter, mem_powerset, subset_erase]
      rw [hh, avg]
    _ = ∑ S ∈ U.powerset, (((U.card : ℚ) + 1) * (weight U S * f S) -
          if S = U then f S else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun S hS => ?_
      rw [← sum_filter, show {i ∈ U | i ∉ S} = U \ S from by ext; simp,
        ← sum_mul, sum_weight_erase (mem_powerset.mp hS)]
      split <;> ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_ite_eq', if_pos (mem_powerset_self U), avg]

lemma sum_insert_avg (U : Finset α) (f : Finset α → ℚ) :
    ∑ i ∈ U, avg (U.erase i) (fun S => f (insert i S)) =
      ((U.card : ℚ) + 1) * avg U f - f ∅ := by
  have h := sum_erase_avg U (fun S => f (U \ S))
  rw [avg_compl, Finset.sdiff_self] at h
  refine Eq.trans (sum_congr rfl fun i hi => ?_) h
  rw [← avg_compl (U.erase i) (fun S => f (U \ S))]
  unfold avg
  refine sum_congr rfl fun S hS => ?_
  have hs := mem_powerset.mp hS
  have he : U \ (U.erase i \ S) = insert i S := by
    rw [Finset.sdiff_sdiff_eq_sdiff_union (hs.trans (erase_subset _ _)), sdiff_erase_self hi]
    simp
  simp only [he]

lemma avg_one (U : Finset α) : avg U (fun _ => 1) = 1 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have h := sum_erase_avg U (fun _ => 1)
    have he : (∑ i ∈ U, avg (U.erase i) (fun _ => 1)) = ∑ _i ∈ U, (1 : ℚ) :=
      sum_congr rfl fun i hi => ih _ (erase_ssubset hi)
    rw [he, sum_const, nsmul_eq_mul, mul_one] at h
    apply mul_left_cancel₀ (show (U.card : ℚ) + 1 ≠ 0 from by positivity)
    linarith

open scoped Classical in
private noncomputable def hit (A : Finset α → Prop) (S : Finset α) : ℚ :=
  if A S then 1 else 0

omit [DecidableEq α] in
private lemma hit_nonneg (A : Finset α → Prop) (S : Finset α) : 0 ≤ hit A S := by
  unfold hit
  split <;> simp

omit [DecidableEq α] in
private lemma hit_mono {A B : Finset α → Prop} {S T : Finset α} (h : A S → B T) :
    hit A S ≤ hit B T := by
  unfold hit
  split_ifs <;> first | simp | tauto

/-- Probability that a random prefix does not satisfy the given predicate. -/
noncomputable def miss (U : Finset α) (A : Finset α → Prop) : ℚ :=
  1 - avg U (hit A)

variable {U D : Finset α} {A B C : Finset α → Prop}

lemma miss_anti (h : ∀ S ⊆ U, A S → B S) : miss U B ≤ miss U A :=
  sub_le_sub_left (avg_mono fun S hS => hit_mono (h S hS)) _

lemma miss_zero (h : ∀ S ⊆ U, A S) : miss U A = 0 := by
  have he : avg U (hit A) = avg U (fun _ => 1) := by
    refine sum_congr rfl fun S hS => ?_
    simp only [hit, if_pos (h S (mem_powerset.mp hS))]
  rw [miss, he, avg_one, sub_self]

lemma miss_false (U : Finset α) : miss U (fun _ => False) = 1 := by
  simp [miss, avg, hit]

/-- Total change in the probability of an increasing event when one element is
forced in instead of forced out, summed over the choices of element. -/
lemma pivotal (hD : D ⊆ U) (hA : Monotone A) :
    ∑ i ∈ D, (miss (U.erase i) A - miss (U.erase i) (fun S => A (insert i S))) ≤ 1 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg hD fun i _ _ => ?_) ?_
  · exact sub_nonneg.mpr (miss_anti fun S _ => hA (subset_insert i S))
  · have h : ∀ i, miss (U.erase i) A - miss (U.erase i) (fun S => A (insert i S)) =
        avg (U.erase i) (fun S => hit A (insert i S)) - avg (U.erase i) (hit A) := by
      intro i
      unfold miss hit
      ring
    simp_rw [h]
    rw [sum_sub_distrib, sum_insert_avg, sum_erase_avg]
    have h1 : hit A U ≤ 1 := by unfold hit; split <;> simp
    linarith [hit_nonneg A ∅]

/-- If a family `B` contains all differences of two comparable members of `A`,
then its prefix measure is at least that of `A`. -/
private lemma le_of_differences (U : Finset α)
    (h : ∀ S T, S ⊆ T → T ⊆ U → A S → A T → B (T \ S)) :
    avg U (hit A) ≤ avg U (hit B) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hu : A U
    · rw [← avg_compl U (hit B)]
      exact avg_mono fun S hs => hit_mono fun ha => h S U hs (Subset.refl _) ha hu
    · have hs : ∑ i ∈ U, avg (U.erase i) (hit A) ≤
          ∑ i ∈ U, avg (U.erase i) (hit B) :=
        sum_le_sum fun i hi => ih _ (erase_ssubset hi) fun S T hst ht =>
          h S T hst (ht.trans (erase_subset _ _))
      rw [sum_erase_avg, sum_erase_avg, show hit A U = 0 from if_neg hu, sub_zero] at hs
      exact le_of_mul_le_mul_left (hs.trans (sub_le_self _ (hit_nonneg _ _))) (by positivity)

/-- Subadditivity of the failure probability for disjoint occurrence. -/
lemma miss_disjoint (h : ∀ S T, S ⊆ U → T ⊆ U → Disjoint S T → A S → B T → C (S ∪ T)) :
    miss U C ≤ miss U A + miss U B := by
  let F := fun S => A S ∧ B (U \ S)
  have hF : avg U (hit F) ≤ avg U (hit C) := by
    rw [← avg_compl U (hit C)]
    refine le_of_differences (B := fun S => C (U \ S)) U ?_
    intro S T hst ht hfs hft
    have hs := hst.trans ht
    change C (U \ (T \ S))
    rw [Finset.sdiff_sdiff_eq_sdiff_union hs, union_comm]
    exact h S (U \ T) hs sdiff_subset
      (disjoint_left.mpr fun _ hi hi' => (mem_sdiff.mp hi').2 (hst hi)) hfs.1 hft.2
  have hI : avg U (fun S => hit A S + hit B (U \ S) - 1) ≤ avg U (hit F) := by
    refine avg_mono fun S _ => ?_
    by_cases ha : A S <;> by_cases hb : B (U \ S) <;> simp [hit, F, ha, hb]
  have hl : avg U (fun S => hit A S + hit B (U \ S) - 1) =
      avg U (hit A) + avg U (hit B) - 1 := by
    conv_rhs => rw [← avg_compl U (hit B), ← avg_one U]
    unfold avg
    simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_one]
  rw [hl] at hI
  unfold miss
  linarith

end Erdos548.Prefix
