import Submission.E126FiberCounts

/-! Active vertex occurrences count the maximum pair depth, not the total height.
Consequently each prime contributes at most the pair bound to a Gram diagonal. -/
namespace E126Architecture
open Finset Interfaces
attribute [local instance] Classical.propDecidable

namespace ThresholdData
variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
variable {F : I → I → ℝ} (T : ThresholdData (P := P) F)

/-- Maximum opposite-sign depth from a vertex, with value zero for an empty type. -/
def maxDepth (p : P) (i : I) : ℕ := univ.sup (T.depth p i)

lemma maxDepth_le (p : P) (i : I) : T.maxDepth p i ≤ T.height p :=
  Finset.sup_le fun j _ ↦ T.depth_le p i j

lemma exists_depth_eq_max (p : P) (i : I) : ∃ j, T.depth p i j = T.maxDepth p i := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup univ ⟨i, mem_univ i⟩ (T.depth p i)
  exact ⟨j, hj.symm⟩

lemma active_fiber_iff_le_max (p : P) (h : ℕ) (hh : h ∈ Icc 1 (T.height p)) (i : I) :
    T.fiber p h i ∈ T.activeFibers p h ↔ h ≤ T.maxDepth p i := by
  rw [T.active_fiber_iff]
  have hp : 0 < h := by have := (mem_Icc.mp hh).1; omega
  have hH := (mem_Icc.mp hh).2
  constructor
  · rintro ⟨j, hj⟩
    exact ((T.threshold p h i j hp hH).mpr hj).trans (Finset.le_sup (mem_univ j))
  · intro hd
    obtain ⟨j, hj⟩ := T.exists_depth_eq_max p i
    exact ⟨j, (T.threshold p h i j hp hH).mp (hj.symm ▸ hd)⟩

lemma family_vertex_count (p : P) (i : I) :
    (∑ c, if i ∈ T.family.carrier p c then (1 : ℝ) else 0) = T.maxDepth p i := by
  rw [T.sum_family_carrier p (fun s ↦ if i ∈ s then (1 : ℝ) else 0)]
  calc
    _ = ∑ h ∈ Icc 1 (T.height p), if h ≤ T.maxDepth p i then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro h hh
      have he : (∑ s ∈ T.activeFibers p h, if i ∈ s then (1 : ℝ) else 0) =
          if T.fiber p h i ∈ T.activeFibers p h then 1 else 0 := by
        simpa only [and_self, (T.rel_equiv p h).refl i, true_and] using T.sum_active_pair p h i i
      simp only [he, T.active_fiber_iff_le_max p h hh i]
    _ = _ := fiber_level_count _ _ (T.maxDepth_le p i)

lemma family_primeGram_diag (p : P) (i : I) :
    T.family.primeGram p i i = T.weight p * (T.maxDepth p i : ℝ) := by
  rw [SignedLaminarFamily.primeGram_eq_counts]
  simp only [and_self, ne_self_iff_false, and_false, ite_false, sum_const_zero,
    mul_zero, sub_zero]
  rw [T.family_vertex_count]
  rfl

lemma family_diag_eq (i : I) :
    T.family.Z i i = ∑ p, T.weight p * (T.maxDepth p i : ℝ) := by
  unfold SignedLaminarFamily.Z
  simp_rw [T.family_primeGram_diag]

lemma weight_depth_le_F (p : P) (i j : I) :
    T.weight p * (T.depth p i j : ℝ) ≤ F i j := by
  classical
  rw [T.pair_log]
  exact single_le_sum (fun q _ ↦ mul_nonneg (T.weight_nonneg q) (Nat.cast_nonneg (T.depth q i j))) (mem_univ p)

lemma weight_maxDepth_le (R : ℝ) (hF : ∀ i j, F i j ≤ R) (p : P) (i : I) :
    T.weight p * (T.maxDepth p i : ℝ) ≤ R := by
  obtain ⟨j, hj⟩ := T.exists_depth_eq_max p i
  rw [← hj]
  exact (T.weight_depth_le_F p i j).trans (hF i j)

/-- The active-fiber condition is essential here: inactive classes would count
levels above `maxDepth` and need not obey this bound. -/
lemma family_diag_bound (R : ℝ) (_hR : 0 ≤ R) (hF : ∀ i j, F i j ≤ R) (i : I) :
    T.family.Z i i ≤ (Fintype.card P : ℝ) * R := by
  rw [T.family_diag_eq]
  calc
    _ ≤ ∑ _p : P, R := sum_le_sum fun p _ ↦ T.weight_maxDepth_le R hF p i
    _ = _ := by simp

lemma family_diag_nonneg (i : I) : 0 ≤ T.family.Z i i := by
  rw [T.family_diag_eq]
  exact sum_nonneg fun p _ ↦ mul_nonneg (T.weight_nonneg p) (Nat.cast_nonneg _)

end ThresholdData
end E126Architecture
