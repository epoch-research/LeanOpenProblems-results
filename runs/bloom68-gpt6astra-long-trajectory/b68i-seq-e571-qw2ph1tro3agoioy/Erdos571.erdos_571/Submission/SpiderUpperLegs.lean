import Submission.SpiderUpperBasic

/-!
# Whole labelled legs of a spider

The maps in this file retain all source vertices. Distinct legs meet only at
the centre, and each leg has exactly `a i+1` edges.  This provides the literal
identification with the length-vector definition in Jiang--Qiu.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Erdos571.SpiderUpper
open SimpleGraph Finset StationaryTree
variable {I : Type*} [Fintype I]

@[simp] theorem depth_armPoint (a : I → ℕ) (i : I) (j : ℕ) (hj : j ≤ a i) :
    depth a (armPoint a i j hj) = j := by
  by_cases hz : j = 0
  · simp [armPoint, hz, depth]
  · simp only [armPoint, dif_neg hz, depth]
    omega

theorem armPoint_eq_iff (a : I → ℕ) (i : I) (j k : ℕ)
    (hj : j ≤ a i) (hk : k ≤ a i) :
    armPoint a i j hj = armPoint a i k hk ↔ j = k := by
  constructor
  · intro h
    simpa only [depth_armPoint] using congrArg (depth a) h
  · rintro rfl
    rfl

theorem armPoint_adj_iff (a : I → ℕ) (i : I) (j k : ℕ)
    (hj : j ≤ a i) (hk : k ≤ a i) :
    (arms a).Adj (armPoint a i j hj) (armPoint a i k hk) ↔ j+1 = k ∨ k+1 = j := by
  by_cases hz : j = 0 <;> by_cases hz' : k = 0
  · simp [armPoint, hz, hz', arms]
  · simp only [armPoint, dif_pos hz, dif_neg hz', arms]
    omega
  · simp only [armPoint, dif_neg hz, dif_pos hz', arms]
    omega
  · simp only [armPoint, dif_neg hz, dif_neg hz', arms, true_and]
    omega

/-- All vertices of a leg, including the shared centre at 0 and the original
root at `a i+1`. This is a whole-path map, not just its endpoint pair. -/
def legVertex (a : I → ℕ) (i : I) (j : Fin (a i+2)) : I ⊕ CoreVertex a :=
  if h : j.val = a i+1 then .inl i else .inr (armPoint a i j.val (by have := j.isLt; omega))

@[simp] theorem legVertex_zero (a : I → ℕ) (i : I) : legVertex a i 0 = .inr none := by
  simp [legVertex]

@[simp] theorem legVertex_last (a : I → ℕ) (i : I) :
    legVertex a i (Fin.last (a i+1)) = .inl i := by simp [legVertex]

/-- Distance on the actual rooted graph. -/
def spiderDepth (a : I → ℕ) : I ⊕ CoreVertex a → ℕ
  | .inl i => a i+1
  | .inr u => depth a u

@[simp] theorem spiderDepth_legVertex (a : I → ℕ) (i : I) (j : Fin (a i+2)) :
    spiderDepth a (legVertex a i j) = j.val := by
  unfold legVertex
  split_ifs with h
  · exact h.symm
  · exact depth_armPoint a i j.val _

theorem legVertex_injective (a : I → ℕ) (i : I) : Function.Injective (legVertex a i) := by
  intro j k h
  apply Fin.ext
  simpa only [spiderDepth_legVertex] using congrArg (spiderDepth a) h

theorem legVertex_adj_iff (a : I → ℕ) (i : I) (j k : Fin (a i+2)) :
    (spider a).Adj (legVertex a i j) (legVertex a i k) ↔
      j.val+1 = k.val ∨ k.val+1 = j.val := by
  have hj := j.isLt
  have hk := k.isLt
  by_cases hJ : j.val = a i+1 <;> by_cases hK : k.val = a i+1
  · simp only [legVertex, dif_pos hJ, dif_pos hK, spider,
      CoronaFrontier.withLeaves]
    simp [hJ, hK]
  · simp only [legVertex, dif_pos hJ, dif_neg hK, spider_root_adj, rootParent,
      armPoint_eq_iff]
    omega
  · rw [(spider a).adj_comm]
    simp only [legVertex, dif_pos hK, dif_neg hJ, spider_root_adj, rootParent,
      armPoint_eq_iff]
    omega
  · simp only [legVertex, dif_neg hJ, dif_neg hK, spider_core_adj, armPoint_adj_iff]

/-- Each leg is an INDUCED copy of exactly the path with `a i+1` edges. -/
def legEmbedding (a : I → ℕ) (i : I) : pathGraph (a i+2) ↪g spider a where
  toFun := legVertex a i
  inj' := legVertex_injective a i
  map_rel_iff' := by
    intro j k
    change (spider a).Adj (legVertex a i j) (legVertex a i k) ↔ _
    rw [legVertex_adj_iff, pathGraph_adj]

/-- Distinct legs meet only at their common centre. -/
theorem legVertex_overlap (a : I → ℕ) {i i' : I} (hii : i ≠ i')
    (j : Fin (a i+2)) (k : Fin (a i'+2)) :
    legVertex a i j = legVertex a i' k ↔ j.val = 0 ∧ k.val = 0 := by
  constructor
  · intro h
    by_cases hJ : j.val = a i+1 <;> by_cases hK : k.val = a i'+1
    · simp only [legVertex, dif_pos hJ, dif_pos hK, Sum.inl.injEq] at h
      exact (hii h).elim
    · simp only [legVertex, dif_pos hJ, dif_neg hK, Sum.inl_ne_inr] at h
    · simp only [legVertex, dif_neg hJ, dif_pos hK, Sum.inr_ne_inl] at h
    · simp only [legVertex, dif_neg hJ, dif_neg hK, Sum.inr.injEq] at h
      by_cases hz : j.val = 0 <;> by_cases hz' : k.val = 0
      · exact ⟨hz,hz'⟩
      · simp [armPoint, hz, hz'] at h
      · simp [armPoint, hz, hz'] at h
      · simp only [armPoint, dif_neg hz, dif_neg hz', Option.some.injEq] at h
        exact (hii (congrArg Sigma.fst h)).elim
  · rintro ⟨hj,hk⟩
    have hj' : j = 0 := Fin.ext hj
    have hk' : k = 0 := Fin.ext hk
    simp [hj',hk']

/-- Every target vertex is on one of these literal legs when the root set is
nonempty. The shared centre is not accidentally counted as an extra root. -/
theorem legVertex_covers [Nonempty I] (a : I → ℕ) (v : I ⊕ CoreVertex a) :
    ∃ i, ∃ j : Fin (a i+2), legVertex a i j = v := by
  cases v with
  | inl i => exact ⟨i, Fin.last (a i+1), legVertex_last a i⟩
  | inr v =>
    cases v with
    | none => exact ⟨Classical.choice (inferInstance : Nonempty I), 0, legVertex_zero a _⟩
    | some x =>
      rcases x with ⟨i,j⟩
      refine ⟨i, ⟨j.val+1, by have := j.isLt; omega⟩, ?_⟩
      have hn : j.val+1 ≠ a i+1 := by have := j.isLt; omega
      simp only [legVertex, dif_neg hn, at_succ]

end Erdos571.SpiderUpper
