import Submission.StarWindowLocalPath
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# One actual simple cycle from physical chains and taboo-respecting bridges

`ClosingBridges` is geometric INPUT: actual simple walks, length at least two,
full interior avoidance, and pairwise interior disjointness.  It does not
assume a cycle, connectivity, degree, ownership or marginal conclusion.
The construction literally concatenates every chain and every bridge once.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalEdgeExpansion
open scoped BigOperators Classical
noncomputable section
namespace StarWindowLocal
variable {V I : Type*} {G : SimpleGraph V}

namespace PathSystem
variable (P : PathSystem G I)

def endpoint (i : I) (b : Bool) : V := if b then (P.path i).last else (P.path i).first

lemma endpoint_mem (i : I) (b : Bool) : P.endpoint i b ∈ (P.path i).walk.support := by
  cases b
  · exact (P.path i).walk.start_mem_support
  · exact (P.path i).walk.end_mem_support

lemma endpoint_injective : Function.Injective (fun ib : I × Bool => P.endpoint ib.1 ib.2) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ he
  change P.endpoint i b = P.endpoint j c at he
  have hij : i = j := by
    by_contra h
    exact P.disjoint h (P.endpoint_mem i b) (he.symm ▸ P.endpoint_mem j c)
  subst j
  congr 1
  cases b <;> cases c
  · rfl
  · exact ((P.path i).distinct he).elim
  · exact ((P.path i).distinct he.symm).elim
  · rfl

lemma endpoint_path_index {i j : I} {b : Bool}
    (h : P.endpoint i b ∈ (P.path j).walk.support) : i = j := by
  by_contra hn
  exact P.disjoint hn (P.endpoint_mem i b) h
end PathSystem

/-- The index order is a cycle. For one chain, its bridge returns to its own
first endpoint; length at least two rules out the doubled-edge degeneracy. -/
structure ClosingBridges {n : ℕ} (P : PathSystem G (Fin (n + 1))) where
  walk : (i : Fin (n + 1)) → G.Walk (P.path i).last (P.path (finRotate _ i)).first
  simple : ∀ i, (walk i).IsPath
  length : ∀ i, 2 ≤ (walk i).length
  avoids : ∀ i j v, v ∈ PhysicalEdgeExpansion.interior (walk i) →
    v ∉ (P.path j).walk.support
  disjoint : Pairwise fun i j => Disjoint (PhysicalEdgeExpansion.interior (walk i))
    (PhysicalEdgeExpansion.interior (walk j))

namespace ClosingBridges
variable {n : ℕ} {P : PathSystem G (Fin (n + 1))} (B : ClosingBridges P)

lemma hits_path (i j : Fin (n + 1)) {v : V}
    (hv : v ∈ (B.walk i).support) (hp : v ∈ (P.path j).walk.support) :
    v = (P.path i).last ∨ v = (P.path (finRotate _ i)).first := by
  by_contra h
  push Not at h
  exact B.avoids i j v ⟨hv, h.1, h.2⟩ hp

lemma path_tail_bridge_tail (i j : Fin (n + 1)) :
    List.Disjoint (P.path i).walk.support.tail (B.walk j).support.tail := by
  intro v hv hw
  rcases B.hits_path j i (List.mem_of_mem_tail hw) (List.mem_of_mem_tail hv) with he | he
  · exact EdgePathModel.start_not_mem_tail_of_isPath (B.simple j) (he ▸ hw)
  · have hi : finRotate (n + 1) j = i :=
      P.endpoint_path_index (b := false) (by
        change (P.path (finRotate (n + 1) j)).first ∈ (P.path i).walk.support
        rw [← he]
        exact List.mem_of_mem_tail hv)
    subst i
    exact EdgePathModel.start_not_mem_tail_of_isPath (P.path _).simple (he ▸ hv)

lemma bridge_tail_disjoint {i j : Fin (n + 1)} (hij : i ≠ j) :
    List.Disjoint (B.walk i).support.tail (B.walk j).support.tail := by
  intro v hv hw
  have hvi : v ≠ (P.path i).last := fun h =>
    EdgePathModel.start_not_mem_tail_of_isPath (B.simple i) (h ▸ hv)
  have hvj : v ≠ (P.path j).last := fun h =>
    EdgePathModel.start_not_mem_tail_of_isPath (B.simple j) (h ▸ hw)
  by_cases hi : v = (P.path (finRotate _ i)).first
  · have hp : v ∈ (P.path (finRotate _ i)).walk.support := by
      rw [hi]
      exact (P.path _).walk.start_mem_support
    rcases B.hits_path j (finRotate _ i) (List.mem_of_mem_tail hw) hp with hj | hj
    · exact hvj hj
    · have he : (finRotate (n + 1) i, false) = (finRotate (n + 1) j, false) :=
        P.endpoint_injective (hi.symm.trans hj)
      exact hij ((finRotate (n + 1)).injective (congrArg Prod.fst he))
  · by_cases hj : v = (P.path (finRotate _ j)).first
    · exact B.avoids i (finRotate _ j) v ⟨List.mem_of_mem_tail hv, hvi, hi⟩
        (by rw [hj]; exact (P.path _).walk.start_mem_support)
    · exact Set.disjoint_left.mp (B.disjoint hij)
        ⟨List.mem_of_mem_tail hv, hvi, hi⟩ ⟨List.mem_of_mem_tail hw, hvj, hj⟩

/-- A block contains one entire old chain followed by its new closing bridge. -/
def block (i : Fin (n + 1)) :
    G.Walk (P.path i).first (P.path (finRotate _ i)).first :=
  (P.path i).walk.append (B.walk i)

lemma block_tail_nodup (i : Fin (n + 1)) : (B.block i).support.tail.Nodup := by
  rw [block, Walk.tail_support_append, List.nodup_append']
  exact ⟨(P.path i).simple.support_nodup.tail, (B.simple i).support_nodup.tail,
    B.path_tail_bridge_tail i i⟩

lemma block_tail_disjoint {i j : Fin (n + 1)} (hij : i ≠ j) :
    List.Disjoint (B.block i).support.tail (B.block j).support.tail := by
  intro v hv hw
  rw [block, Walk.tail_support_append, List.mem_append] at hv hw
  rcases hv with hv | hv <;> rcases hw with hw | hw
  · exact P.disjoint hij (List.mem_of_mem_tail hv) (List.mem_of_mem_tail hw)
  · exact B.path_tail_bridge_tail i j hv hw
  · exact B.path_tail_bridge_tail j i hw hv
  · exact B.bridge_tail_disjoint hij hv hw

lemma block_length (i : Fin (n + 1)) : 3 ≤ (B.block i).length := by
  have hp := (P.path i).length_pos
  have hq := B.length i
  simpa only [block, Walk.length_append] using (show 3 ≤ (P.path i).walk.length + (B.walk i).length by omega)

/-- Only the order index is reduced modulo the chain count; vertices are not projected. -/
def base (_B : ClosingBridges P) (i : ℕ) : V := (P.path ⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩).first

lemma base_eq (i : ℕ) (hi : i < n + 1) : B.base i = (P.path ⟨i, hi⟩).first := by
  simp only [base, Nat.mod_eq_of_lt hi]

lemma base_next (i : ℕ) (hi : i < n + 1) :
    B.base (i + 1) = (P.path (finRotate (n + 1) ⟨i, hi⟩)).first := by
  by_cases h : i < n
  · rw [finRotate_of_lt h, B.base_eq (i + 1) (by omega)]
  · have he : i = n := by omega
    subst i
    rw [finRotate_last']
    simp [base]

lemma base_closed : B.base (n + 1) = B.base 0 := by simp [base]

def orderedBlock (i : ℕ) (hi : i < n + 1) : G.Walk (B.base i) (B.base (i + 1)) :=
  (B.block ⟨i, hi⟩).copy (B.base_eq i hi).symm (B.base_next i hi).symm

/-- The actual cycle, formed without loop erasure or path extraction. -/
def cycleWalk : G.Walk (B.base 0) (B.base 0) :=
  (chainWalk B.base (n + 1) B.orderedBlock).copy rfl B.base_closed

theorem cycleWalk_isCycle : B.cycleWalk.IsCycle := by
  apply chainWalk_isCycle
  · intro i hi
    simpa only [orderedBlock, Walk.support_copy] using B.block_tail_nodup ⟨i, hi⟩
  · intro i hi j hj hij
    simpa only [orderedBlock, Walk.support_copy] using
      B.block_tail_disjoint (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
        (fun h => hij (congrArg Fin.val h))
  · calc
      3 ≤ (B.orderedBlock 0 (Nat.succ_pos n)).length := by
        simpa only [orderedBlock, Walk.length_copy] using B.block_length ⟨0, Nat.succ_pos n⟩
      _ ≤ ∑ i : Fin (n + 1), (B.orderedBlock i i.isLt).length :=
        Finset.single_le_sum (f := fun i : Fin (n + 1) => (B.orderedBlock i i.isLt).length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, Nat.succ_pos n⟩)

/-- Exact physical edge set: all old paths and all bridges, and nothing else. -/
theorem cycleWalk_edges (e : Sym2 V) : e ∈ B.cycleWalk.edges ↔
    (∃ i, e ∈ (P.path i).walk.edges) ∨ ∃ i, e ∈ (B.walk i).edges := by
  rw [cycleWalk, Walk.edges_copy, chainWalk_edges]
  simp only [orderedBlock, Walk.edges_copy, block, Walk.edges_append, List.mem_append]
  constructor
  · rintro ⟨i, hi, he | he⟩
    · exact Or.inl ⟨⟨i, hi⟩, he⟩
    · exact Or.inr ⟨⟨i, hi⟩, he⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨i, i.isLt, Or.inl hi⟩
    · exact ⟨i, i.isLt, Or.inr hi⟩

/-- Edges are traversed once, including the single-chain case. -/
theorem cycleWalk_edge_count [DecidableEq V] {e : Sym2 V} (he : e ∈ B.cycleWalk.edges) :
    B.cycleWalk.edges.count e = 1 := B.cycleWalk_isCycle.isTrail.count_edges_eq_one he

/-- Stable geometric local assembly output. No closed-trail surrogate is used. -/
def cycle : SelectiveScaffold.CycleWalk G := ⟨B.base 0, B.cycleWalk, B.cycleWalk_isCycle⟩

end ClosingBridges
end StarWindowLocal
