import Submission.NearPower138

/-!
# Equal short gaps in increasing sequences

A pigeonhole lemma for constructing many disjoint pairs with the same gap.
-/

open Finset
open scoped BigOperators

namespace TailGaps

def gap (p : ℕ → ℕ) (i : ℕ) : ℕ := p (2*i+1) - p (2*i)

lemma sum_gaps_le (p : ℕ → ℕ) (hp : Monotone p) (U : ℕ) :
    (∑ i ∈ Finset.range U, gap p i) ≤ p (2*U) := by
  induction U with
  | zero => simp
  | succ U ih =>
      rw [Finset.sum_range_succ]
      have hp0 : p (2*U) ≤ p (2*U+1) := hp (by omega)
      have hp1 : p (2*U+1) ≤ p (2*(U+1)) := hp (by omega)
      simp only [gap] at ih ⊢
      omega

/-- In a sufficiently long increasing sequence bounded by X, many disjoint
    consecutive pairs have one and the same small gap. -/
theorem many_equal_gaps (p : ℕ → ℕ) (hp : StrictMono p)
    (L U X D M : ℕ) (hD : 0 < D) (hU : L ≤ U)
    (hbound : p (2*U) ≤ X) (hsize : X / D + D * M ≤ U - L) :
    ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ ∃ I : Finset ℕ,
      I ⊆ Finset.Ico L U ∧ M ≤ I.card ∧ ∀ i ∈ I, gap p i = d := by
  classical
  let F := (Finset.Ico L U).filter (fun i => gap p i ≤ D)
  let G := (Finset.Ico L U).filter (fun i => D < gap p i)
  have hpart : F.card + G.card = U - L := by
    dsimp [F, G]
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Ico L U)
      (fun i => gap p i ≤ D)
    simpa only [not_le, Nat.card_Ico] using h
  have hgapbound : D * G.card ≤ X := by
    calc
      D * G.card = ∑ i ∈ G, D := by simp [mul_comm]
      _ ≤ ∑ i ∈ G, gap p i := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        omega
      _ ≤ ∑ i ∈ Finset.range U, gap p i := by
        apply Finset.sum_le_sum_of_subset
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).1
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi').2
      _ ≤ p (2*U) := sum_gaps_le p hp.monotone U
      _ ≤ X := hbound
  have hbad : G.card ≤ X / D := (Nat.le_div_iff_mul_le hD).mpr (by simpa [mul_comm] using hgapbound)
  have hgood : D * M ≤ F.card := by omega
  let T := Finset.Icc 1 D
  have hT : T.Nonempty := ⟨1, by simp [T]; omega⟩
  have hmap : ∀ i ∈ F, gap p i ∈ T := by
    intro i hi
    have hsmall := (Finset.mem_filter.mp hi).2
    have hi' : p (2*i) < p (2*i+1) := hp (by omega)
    simp only [T, Finset.mem_Icc]
    constructor
    · unfold gap; omega
    · exact hsmall
  have hcardT : T.card = D := by simp [T]
  obtain ⟨d, hdT, hdfiber⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := F) (t := T) (f := gap p) hmap hT (by simpa [hcardT, mul_comm] using hgood)
  have hd := Finset.mem_Icc.mp hdT
  refine ⟨d, by omega, hd.2, F.filter (fun i => gap p i = d), ?_, hdfiber, ?_⟩
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2

#print axioms sum_gaps_le
#print axioms many_equal_gaps
end TailGaps
