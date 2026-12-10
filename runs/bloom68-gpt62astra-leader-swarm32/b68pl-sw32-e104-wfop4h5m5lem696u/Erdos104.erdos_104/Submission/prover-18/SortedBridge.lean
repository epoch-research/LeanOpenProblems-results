import Submission.SortedFront
import Submission.SortedCore

/-! Universal output interface for a sorted valuation region. One fixed-median quota is
relative to the actually used role count, the other is for ordinary additively tagged marks. -/

open Finset Erdos104.GaugeLayer
namespace Erdos104.SortedBridge
universe u v w t

/-- Uniform exclusion on the actually occupied rosters of a fixed-radius mask. -/
def FixedQuota (K s N : ℕ) : Prop :=
  ∀ {L : Type u} {Γ : Type v} {I : Type w} {E : Type t} [Field L] [CharZero L] [IsAlgClosed L]
    [LinearOrderedCommGroupWithZero Γ] [Fintype I] [Fintype E]
    (v : Valuation L Γ) (_ : IsLocalRing.ResidueField v.valuationSubring ≃+* ℂ)
    (D : Diagram L I E), D.Ordinary → Function.Injective D.Z → Function.Injective D.W → D.PairCap K →
    (∃ f, ∀ e, D.ProperColor f e) → (∀ e, D.Sorted v e 0 1 2) → SortedCore.fixQuota D v s N

/-- Additive-tag quota for ordinary realizations. Neither a residue map nor valuation
on the coordinate field is needed to apply this bound. -/
def TaggedQuota (s U : ℕ) : Prop :=
  ∀ {L : Type u} {Γ : Type v} {I : Type w} {E : Type t} [Field L]
    [LinearOrderedCommGroupWithZero Γ] [Fintype I] [Fintype E] (D : Diagram L I E), D.Ordinary →
    (∃ f, ∀ e, D.ProperColor f e) → U ≤ Fintype.card I → SortedCore.addQuota D (Additive Γˣ) s (Fintype.card I)

/-- Uniform numerical consequence of a sorted chart extraction. The extra unit on each
parameter avoids any positivity restriction on the required global law. -/
theorem finite (K d m W : ℕ)
    (fix : ∀s, ∃ N, FixedQuota.{u,v,w,t} K s N)
    (tag : ∀s, ∃ U, TaggedQuota.{u,v,w,t} s U)
    (count : ∀ {L : Type u} {Γ : Type v} {I : Type w} {E : Type t} [Field L] [IsAlgClosed L]
      [LinearOrderedCommGroupWithZero Γ] [Fintype I] [Fintype E] (D : Diagram L I E) (v : Valuation L Γ)
      (N U : ℕ), D.PairCap (K+1) → Function.Injective D.Z → (∀e,D.Sorted v e 0 1 2) →
      SortedCore.start (K+1) m N U W ≤ Fintype.card I → SortedCore.fixQuota D v (SortedCore.fixedPrecision (K+1) m) N →
      (U ≤ Fintype.card I → SortedCore.addQuota D (Additive Γˣ) (SortedCore.addPrecision (K+1) m N) (Fintype.card I)) →
      (d+1)*Fintype.card E ≤ (Fintype.card I)^2) :
    ∃ T, Diagram.FiniteSortedQuota.{u,v,w,t} K d T := by
  obtain ⟨N,hN⟩ := fix (SortedCore.fixedPrecision (K+1) m)
  obtain ⟨U,hU⟩ := tag (SortedCore.addPrecision (K+1) m N)
  refine ⟨SortedCore.start (K+1) m N U W,?_⟩
  intro L Γ I E _ _ _ _ _ _ v res D O Zin Win cap f sort hSize
  have up : D.PairCap (K+1) := fun a b hab i j => (cap a b hab i j).trans (Nat.le_succ _)
  exact (Nat.mul_le_mul_right (Fintype.card E) (Nat.le_succ d)).trans
    (count D v N U up Zin sort hSize (hN v res D O Zin Win cap f sort) (hU (Γ:=Γ) D O f))

section Used
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open SortedCore
variable {L I E Γ : Type*} [Field L] (D : Diagram L I E)

/-- Original site roster needed for all slots of an actual mask, with no disjointness assumption. -/
def used (M : Finset E) : Finset I :=
  M.image (role D 0) ∪ (M.image (role D 1) ∪ M.image (role D 2))

lemma role_subset (M : Finset E) (j : Fin 3) : M.image (role D j) ⊆ used D M := by
  fin_cases j
  · exact subset_union_left
  · exact subset_union_left.trans subset_union_right
  · exact subset_union_right.trans subset_union_right

lemma role_mem {M : Finset E} {e : E} (he : e∈M) (j : Fin 3) : D.site e j ∈ used D M :=
  (role_subset D M j) (mem_image_of_mem _ he)

lemma width_le_used (M : Finset E) : width D M ≤ (used D M).card :=
  max_le (card_le_card (role_subset D M 0))
    (max_le (card_le_card (role_subset D M 1)) (card_le_card (role_subset D M 2)))

lemma used_le_width (M : Finset E) : (used D M).card ≤ 3*width D M := by
  let A := M.image (role D 0);let B := M.image (role D 1);let C := M.image (role D 2)
  have h0 := card_union_le A (B∪C); have h1 := card_union_le B C
  change (A∪(B∪C)).card ≤ 3*max A.card (max B.card C.card); omega

/-- Allows the fixed-case oracle to count *all distinct occupied sites* instead of using
the maximum of the three occupied role counts. Only a factor of nine in precision is lost. -/
lemma fixed_of_used [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (s T : ℕ)
    (H : ∀M : Finset E, T ≤ (used D M).card → Fixed D v M → (9*s)*M.card ≤ (used D M).card^2) :
    fixQuota D v s T := by
  intro M hT hf
  have h := H M (hT.trans (width_le_used D M)) hf
  have hh := h.trans (Nat.pow_le_pow_left (used_le_width D M) 2)
  apply Nat.le_of_mul_le_mul_left (c:=9) _ (by decide)
  simpa only [Nat.mul_assoc,mul_pow,show (3:ℕ)^2=9 by decide] using hh
end
end Used
end Erdos104.SortedBridge
