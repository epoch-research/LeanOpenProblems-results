import Submission.HN.PairCutTriangle

/-! # Passing a ceiling-constrained map to the surviving graph

The approximate list map naturally has five coordinates. When its positive
coordinates satisfy a ceiling and omit its cut edges, restricting the indices
to the root palette gives a continuous map into its surviving skeleton. The
inclusion back into the five-coordinate skeleton is exactly the original map.
-/

open Set ContinuousMap HN.PairCut

namespace HN.Rim

noncomputable section

/-- The surviving inclusion changes only the indexing of positive coordinates. -/
theorem includeSurviving_apply (P : Paint) (p : ℂ) (w : survivingSkeleton P p) (i : Label)
    (hi : i ∈ P.labels p) : (includeSurviving P p w).val i = w.val ⟨i,hi⟩ := by
  classical
  change push (Subtype.val : P.labels p → Label) w.val i = _
  rw [push, FunOnFinite.linearMap_apply_apply]
  have he : Finset.univ.filter (fun j : P.labels p ↦ j.val = i) = {⟨i,hi⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.ext_iff]
  rw [he, Finset.sum_singleton]

theorem includeSurviving_apply_of_notMem (P : Paint) (p : ℂ) (w : survivingSkeleton P p) (i : Label)
    (hi : i ∉ P.labels p) : (includeSurviving P p w).val i = 0 := by
  change push (Subtype.val : P.labels p → Label) w.val i = 0
  exact push_zero_of_fiber (fun j he ↦ (hi (he ▸ j.property)).elim)

/-- Restrict global barycentric coordinates which satisfy the ceiling and avoid the cuts. -/
def restrictSurviving (P : Paint) (p : ℂ) (w : globalSkeleton)
    (hceil : ∀ i, 0 < w.val i → i ∈ P.labels p)
    (hcut : ∀ i j, ({i,j} : Finset Label) ∈ rootMenu P p → ¬ (0 < w.val i ∧ 0 < w.val j)) :
    survivingSkeleton P p := by
  let u : P.labels p → ℝ := fun j ↦ w.val j.val
  refine ⟨u, (mem_skeleton_iff (survivingGraph P p) u).mpr ?_⟩
  have hG := (mem_skeleton_iff (⊤ : SimpleGraph Label) w.val).mp w.property
  refine ⟨⟨fun i ↦ hG.1.1 i.val,?_⟩, ?_, ?_⟩
  · change (∑ i : P.labels p, w.val i.val) = 1
    rw [Finset.sum_coe_sort, ← hG.1.2]
    apply Finset.sum_subset (Finset.subset_univ _)
    exact fun i _ hi ↦ le_antisymm (le_of_not_gt fun h ↦ hi (hceil i h)) (hG.1.1 i)
  · refine le_trans ?_ hG.2.1
    exact Finset.card_le_card_of_injOn (Subtype.val : P.labels p → Label)
      (fun i hi ↦ (mem_positiveSupport w.val i.val).2 ((mem_positiveSupport u i).1 hi))
      Subtype.val_injective.injOn
  · intro i j hne hi hj
    exact ⟨Subtype.val_injective.ne hne, fun h ↦ hcut i.val j.val h ⟨hi,hj⟩⟩

theorem include_restrictSurviving (P : Paint) (p : ℂ) (w : globalSkeleton)
    (hceil : ∀ i, 0 < w.val i → i ∈ P.labels p)
    (hcut : ∀ i j, ({i,j} : Finset Label) ∈ rootMenu P p → ¬ (0 < w.val i ∧ 0 < w.val j)) :
    includeSurviving P p (restrictSurviving P p w hceil hcut) = w := by
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ P.labels p
  · rw [includeSurviving_apply P p _ i hi]
    rfl
  · rw [includeSurviving_apply_of_notMem P p _ i hi]
    exact (le_antisymm (le_of_not_gt fun h ↦ hi (hceil i h)) (w.property.1.1 i)).symm

/-- The same restriction on each point of a continuous map. -/
def liftLocalMap {X : Type*} [TopologicalSpace X] (P : Paint) (p : ℂ) (f : C(X, globalSkeleton))
    (hceil : ∀ x i, 0 < (f x).val i → i ∈ P.labels p)
    (hcut : ∀ x i j, ({i,j} : Finset Label) ∈ rootMenu P p → ¬ (0 < (f x).val i ∧ 0 < (f x).val j)) :
    C(X, survivingSkeleton P p) where
  toFun x := restrictSurviving P p (f x) (hceil x) (hcut x)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply i.val).comp (continuous_subtype_val.comp f.continuous)

theorem include_liftLocalMap {X : Type*} [TopologicalSpace X] (P : Paint) (p : ℂ) (f : C(X, globalSkeleton))
    (hceil : ∀ x i, 0 < (f x).val i → i ∈ P.labels p)
    (hcut : ∀ x i j, ({i,j} : Finset Label) ∈ rootMenu P p → ¬ (0 < (f x).val i ∧ 0 < (f x).val j)) :
    (includeSurviving P p).comp (liftLocalMap P p f hceil hcut) = f :=
  ContinuousMap.ext fun x ↦ include_restrictSurviving P p (f x) (hceil x) (hcut x)

/-- Every ceiling-constrained map avoiding all the cuts is null if the local graph is a tree. -/
theorem nullhomotopic_of_survivingTree {X : Type*} [TopologicalSpace X] (P : Paint) (p : ℂ)
    (hT : (survivingGraph P p).IsTree) (f : C(X, globalSkeleton))
    (hceil : ∀ x i, 0 < (f x).val i → i ∈ P.labels p)
    (hcut : ∀ x i j, ({i,j} : Finset Label) ∈ rootMenu P p → ¬ (0 < (f x).val i ∧ 0 < (f x).val j)) :
    f.Nullhomotopic := by
  rw [← include_liftLocalMap P p f hceil hcut]
  exact (nullhomotopic_to_tree_skeleton hT (liftLocalMap P p f hceil hcut)).comp_right (includeSurviving P p)

end
end HN.Rim
