import Submission.Erdos548StarMajorization

/-! A positive reciprocal-degree surplus forces every prefix rank condition
needed for a star-of-stars embedding.  This finite numerical lemma does not
assume or prove the unrestricted Erdős--Sós conjecture. -/
open Finset Erdos548StarMajorization
open scoped Classical BigOperators
namespace Erdos548StarRank
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

/-- If at least p positive degrees have positive total reciprocal surplus,
then for each j<p, more than j of them exceed the j-th tail sum of any
nonincreasing list of p nonnegative branch sizes. -/
theorem positive_surplus_forces_rank {A : Type} [DecidableEq A]
    (S : Finset A) (d : A → ℕ) (p : ℕ) (r : ℕ → ℕ)
    (hsize : p ≤ S.card) (hd : ∀ a ∈ S, 0 < d a)
    (hsorted : ∀ i t, i ≤ t → t < p → r t ≤ r i)
    (hpos : 0 < ∑ a ∈ S, (1 - (branchPrefix r p : ℚ)/(d a : ℚ))) :
    ∀ j < p, j < (S.filter fun a => branchTail r p j < d a).card := by
  classical
  intro j hj
  by_contra hn
  let t : ℕ := branchTail r p j
  let R : ℕ := branchPrefix r p
  let H : Finset A := S.filter fun a => t < d a
  let L : Finset A := S.filter fun a => ¬ t < d a
  have hH : H.card ≤ j := by
    change ¬ j < H.card at hn
    omega
  have hcard : H.card+L.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun a => t < d a)
  have hL : p-j ≤ L.card := by omega
  have hLpos : L.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,haL⟩ := hLpos
  have haS : a ∈ S := (Finset.mem_filter.mp haL).1
  have hat : d a ≤ t := Nat.le_of_not_gt (Finset.mem_filter.mp haL).2
  have htpos : 0 < t := by have hh := hd a haS; omega
  let weight : A → ℚ := fun x => 1-(R : ℚ)/(d x : ℚ)
  have hterm : ∀ x ∈ S, (t : ℚ)*weight x ≤
      if t < d x then (t : ℚ) else (t : ℚ)-(R : ℚ) := by
    intro x hx
    have hdpos : (0 : ℚ) < (d x : ℚ) := by exact_mod_cast (hd x hx)
    have hRnon : (0 : ℚ) ≤ (R : ℚ) := by positivity
    have htnon : (0 : ℚ) ≤ (t : ℚ) := by positivity
    by_cases hh : t < d x
    · rw [if_pos hh]
      have hn : 0 ≤ (t : ℚ)*((R : ℚ)/(d x : ℚ)) :=
        mul_nonneg htnon (div_nonneg hRnon (le_of_lt hdpos))
      dsimp [weight]
      nlinarith
    · rw [if_neg hh]
      have hdt : d x ≤ t := Nat.le_of_not_gt hh
      have hdtq : (d x : ℚ) ≤ (t : ℚ) := by exact_mod_cast hdt
      have hratio : (1 : ℚ) ≤ (t : ℚ)/(d x : ℚ) := (le_div_iff₀ hdpos).mpr (by simpa using hdtq)
      have hprod : (R : ℚ) ≤ (R : ℚ)*((t : ℚ)/(d x : ℚ)) := by
        have hh' := mul_nonneg hRnon (sub_nonneg.mpr hratio)
        nlinarith
      have hid : (t : ℚ)*((R : ℚ)/(d x : ℚ)) =
          (R : ℚ)*((t : ℚ)/(d x : ℚ)) := by ring
      dsimp [weight]
      nlinarith
  have htot := Finset.sum_le_sum (s := S) hterm
  rw [← Finset.mul_sum,Finset.sum_ite] at htot
  simp only [Finset.sum_const,nsmul_eq_mul] at htot
  change (t : ℚ)*(∑ a ∈ S, weight a) ≤
    (H.card : ℚ)*(t : ℚ) + (L.card : ℚ)*((t : ℚ)-(R : ℚ)) at htot
  have hmaj := sorted_prefix_tail_majorization r p j hj hsorted
  have hmajQ : (j : ℚ)*(t : ℚ) ≤ ((p-j : ℕ) : ℚ)*(branchPrefix r j : ℚ) := by
    exact_mod_cast hmaj
  have hdecomp := prefix_add_tail r p j (by omega)
  have hdecompQ : (branchPrefix r j : ℚ)+(t : ℚ) = (R : ℚ) := by
    exact_mod_cast hdecomp
  have hHq : (H.card : ℚ) ≤ (j : ℚ) := by exact_mod_cast hH
  have hLq : ((p-j : ℕ) : ℚ) ≤ (L.card : ℚ) := by exact_mod_cast hL
  have hHmul := mul_le_mul_of_nonneg_right hHq (show (0 : ℚ) ≤ (t : ℚ) by positivity)
  have hLmul := mul_le_mul_of_nonneg_right hLq (show (0 : ℚ) ≤ (branchPrefix r j : ℚ) by positivity)
  have htq : (0 : ℚ) < (t : ℚ) := by exact_mod_cast htpos
  have hpos' : 0 < ∑ a ∈ S, weight a := by simpa [weight,R] using hpos
  have hprodpos := mul_pos htq hpos'
  nlinarith

#print axioms positive_surplus_forces_rank
end Erdos548StarRank
