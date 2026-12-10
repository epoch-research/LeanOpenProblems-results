import Submission.SpiderUpperLegs

/-!
# Exhaustion by legs, exact leaf set, and parity

These are graph identities. In particular neither the centre nor any internal
arm vertex is an extra root, and no extra edges are present between the legs.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Erdos571.SpiderUpper
open SimpleGraph Finset StationaryTree TreeCut
variable {I : Type*} [Fintype I]

@[simp] theorem legVertex_internal (a : I → ℕ) (i : I) (j : Fin (a i)) :
    legVertex a i ⟨j.val+1, by have := j.isLt; omega⟩ = .inr (some ⟨i,j⟩) := by
  have hn : j.val+1 ≠ a i+1 := by have := j.isLt; omega
  simp only [legVertex, dif_neg hn, at_succ]

@[simp] theorem legVertex_before_root (a : I → ℕ) (i : I) :
    legVertex a i ⟨a i, by omega⟩ = .inr (rootParent a i) := by
  simp [legVertex, rootParent]

/-- The graph is exactly the edge union of its named paths. -/
theorem spider_adj_iff_leg (a : I → ℕ) (v w : I ⊕ CoreVertex a) :
    (spider a).Adj v w ↔ ∃ i, ∃ j k : Fin (a i+2),
      legVertex a i j = v ∧ legVertex a i k = w ∧ (pathGraph (a i+2)).Adj j k := by
  constructor
  · intro h
    rcases v with i | (_ | ⟨i,j⟩) <;> rcases w with i' | (_ | ⟨i',j'⟩)
    · exact h.elim
    · change none = rootParent a i at h
      refine ⟨i, Fin.last (a i+1), ⟨a i, by omega⟩, legVertex_last a i, ?_, ?_⟩
      · simpa only [legVertex_before_root] using congrArg Sum.inr h.symm
      · simp [pathGraph_adj]
    · change some ⟨i',j'⟩ = rootParent a i at h
      refine ⟨i, Fin.last (a i+1), ⟨a i, by omega⟩, legVertex_last a i, ?_, ?_⟩
      · simpa only [legVertex_before_root] using congrArg Sum.inr h.symm
      · simp [pathGraph_adj]
    · change none = rootParent a i' at h
      refine ⟨i', ⟨a i', by omega⟩, Fin.last (a i'+1), ?_, legVertex_last a i', ?_⟩
      · simpa only [legVertex_before_root] using congrArg Sum.inr h.symm
      · simp [pathGraph_adj]
    · exact h.elim
    · change j'.val = 0 at h
      refine ⟨i', 0, ⟨j'.val+1, by have := j'.isLt; omega⟩,
        legVertex_zero a i', legVertex_internal a i' j', ?_⟩
      simp [pathGraph_adj,h]
    · change some ⟨i,j⟩ = rootParent a i' at h
      refine ⟨i', ⟨a i', by omega⟩, Fin.last (a i'+1), ?_, legVertex_last a i', ?_⟩
      · simpa only [legVertex_before_root] using congrArg Sum.inr h.symm
      · simp [pathGraph_adj]
    · change j.val = 0 at h
      refine ⟨i, ⟨j.val+1, by have := j.isLt; omega⟩, 0,
        legVertex_internal a i j, legVertex_zero a i, ?_⟩
      simp [pathGraph_adj,h]
    · change i = i' ∧ (j.val+1 = j'.val ∨ j'.val+1 = j.val) at h
      rcases h with ⟨rfl,h⟩
      refine ⟨i, ⟨j.val+1, by have := j.isLt; omega⟩,
        ⟨j'.val+1, by have := j'.isLt; omega⟩,
        legVertex_internal a i j, legVertex_internal a i j', ?_⟩
      simp only [pathGraph_adj]
      omega
  · rintro ⟨i,j,k,rfl,rfl,h⟩
    exact (legEmbedding a i).toHom.map_rel h

theorem spider_depth_adj (a : I → ℕ) {v w : I ⊕ CoreVertex a} (h : (spider a).Adj v w) :
    spiderDepth a v + 1 = spiderDepth a w ∨ spiderDepth a w + 1 = spiderDepth a v := by
  obtain ⟨i,j,k,rfl,rfl,hp⟩ := (spider_adj_iff_leg a v w).mp h
  simpa only [spiderDepth_legVertex,pathGraph_adj] using hp

/-- Every nonroot has two different actual neighbours when there are at least
two legs. The centre is consequently not an omitted leaf root. -/
theorem nonroot_two_neighbors [Nontrivial I] (a : I → ℕ) (u : CoreVertex a) :
    ∃ v w, (spider a).Adj (.inr u) v ∧ (spider a).Adj (.inr u) w ∧ v ≠ w := by
  cases u with
  | none =>
    obtain ⟨i,i',hi⟩ := exists_pair_ne I
    let j : Fin (a i+2) := ⟨1,by omega⟩
    let j' : Fin (a i'+2) := ⟨1,by omega⟩
    refine ⟨legVertex a i j, legVertex a i' j', ?_, ?_, ?_⟩
    · rw [← legVertex_zero a i,legVertex_adj_iff]
      exact Or.inl rfl
    · rw [← legVertex_zero a i',legVertex_adj_iff]
      exact Or.inl rfl
    · intro he
      have hh := (legVertex_overlap a hi j j').mp he
      have : (1 : ℕ) = 0 := hh.1
      omega
  | some x =>
    rcases x with ⟨i,j⟩
    let p : Fin (a i+2) := ⟨j.val,by have := j.isLt; omega⟩
    let q : Fin (a i+2) := ⟨j.val+2,by have := j.isLt; omega⟩
    refine ⟨legVertex a i p,legVertex a i q,?_,?_,?_⟩
    · rw [← legVertex_internal a i j,legVertex_adj_iff]
      exact Or.inr rfl
    · rw [← legVertex_internal a i j,legVertex_adj_iff]
      exact Or.inl rfl
    · intro he
      have hh := congrArg Fin.val (legVertex_injective a i he)
      change j.val = j.val+2 at hh
      omega

/-- Precisely the designated roots, and no nonroots, have degree one. -/
theorem degree_one_iff_root [Nontrivial I] (a : I → ℕ) (v : I ⊕ CoreVertex a) :
    (spider a).degree v = 1 ↔ ∃ i, v = .inl i := by
  cases v with
  | inl i => exact ⟨fun _ => ⟨i,rfl⟩,fun _ => (spider_root_leaf a i).degree⟩
  | inr u =>
    constructor
    · intro h
      obtain ⟨v,w,hv,hw,hn⟩ := nonroot_two_neighbors a u
      obtain ⟨z,_,hz⟩ := degree_eq_one_iff_existsUnique_adj.mp h
      exact (hn ((hz v hv).trans (hz w hw).symm)).elim
    · rintro ⟨i,h⟩
      cases h

/-- The usual parity coloring, based on distance from the actual centre. -/
def color (a : I → ℕ) (c : Bool) (v : I ⊕ CoreVertex a) : Bool :=
  if spiderDepth a v % 2 = 0 then c else !c

theorem color_proper (a : I → ℕ) (c : Bool) : ProperColor (spider a) (color a c) := by
  intro v w h
  have hd := spider_depth_adj a h
  have hv : spiderDepth a v % 2 = 0 ∨ spiderDepth a v % 2 = 1 := by omega
  have hw : spiderDepth a w % 2 = 0 ∨ spiderDepth a w % 2 = 1 := by omega
  rcases hv with hv | hv <;> rcases hw with hw | hw
  · omega
  · cases c <;> simp [color,hv,hw]
  · cases c <;> simp [color,hv,hw]
  · omega

end Erdos571.SpiderUpper
