import Submission.HierarchyCount

/-! # Elementary exterior estimates for the boundary cleanup -/
namespace EG.Hierarchy
noncomputable section
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

def heavy (E : Edges V) (A T : Finset V) (D : ℕ) := A.filter fun x => D < (nb E T x).card

theorem heavy_cost (E : Edges V) (A T : Finset V) (D : ℕ) : (D:ℝ)*sz (heavy E A T D) ≤ inc E A T := by
  calc (D:ℝ)*sz (heavy E A T D) = ∑ _x ∈ heavy E A T D, (D:ℝ) := by rw [size_const,mul_comm]
       _ ≤ inc E (heavy E A T D) T := sum_le_sum fun _ hx => Nat.cast_le.mpr (Nat.le_of_lt (mem_filter.mp hx).2)
       _ ≤ _ := inc_mono E (filter_subset ..) Subset.rfl

theorem light_degree {E : Edges V} {A T : Finset V} {D : ℕ} {x : V} (hx : x ∈ A) (hl : x ∉ heavy E A T D) :
    (nb E T x).card ≤ D := le_of_not_gt fun hh => hl (mem_filter.mpr ⟨hx,hh⟩)

theorem Boundary.remove {E : Edges V} {S C B : Finset V} {z q b : ℝ} (h : Boundary E S C z q)
    (hCS : C ⊆ S) (hB : B ⊆ C) (hb : sz B ≤ b) : Boundary E S (C \ B) (z+b) q := by
  have hw : B ⊆ S \ (C \ B) := fun _ hx => mem_sdiff.mpr ⟨hCS (hB hx), fun hh => (mem_sdiff.mp hh).2 hx⟩
  have hdiff : C \ ((C \ B) ∪ B) = ∅ := by ext x; simp only [mem_sdiff,mem_union,Finset.notMem_empty,iff_false]; tauto
  simpa only [add_zero] using h.restrict (T := C \ B) sdiff_subset hw hb (b := 0)
    (by rw [hdiff,inc_empty_right])

end
end EG.Hierarchy
