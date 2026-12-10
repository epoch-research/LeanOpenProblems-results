import Submission.PhysicalCompositeCover
import Submission.EdgePathCyclePartition

/-!
# Literal physical paths and concatenation for local star-window assembly

All walks live in the original ambient simple graph.  The concatenation
operation below never extracts a subpath or discards an edge.  In particular,
its cycle theorem proves `Walk.IsCycle`, not merely `IsTrail` or reachability.
There is no local routing/existence hypothesis in these definitions.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalEdgeExpansion
open scoped BigOperators Classical
noncomputable section

namespace StarWindowLocal
variable {V I : Type*} {G : SimpleGraph V}

/-- A nonempty actual simple path. Distinct endpoints exclude singleton paths. -/
structure PositivePath (G : SimpleGraph V) where
  first : V
  last : V
  walk : G.Walk first last
  simple : walk.IsPath
  distinct : first ≠ last

namespace PositivePath
variable (P : PositivePath G)
lemma not_nil : ¬P.walk.Nil := Walk.not_nil_of_ne P.distinct
lemma length_pos : 0 < P.walk.length := Walk.not_nil_iff_lt_length.mp P.not_nil

def support [DecidableEq V] : Finset V := P.walk.support.toFinset
def edges [DecidableEq V] : Finset (Sym2 V) := P.walk.edges.toFinset
def endpoints [DecidableEq V] : Finset V := {P.first, P.last}
def interior [DecidableEq V] : Finset V := P.support \ P.endpoints

lemma edge_count [DecidableEq V] {e : Sym2 V} (he : e ∈ P.walk.edges) :
    P.walk.edges.count e = 1 := P.simple.isTrail.count_edges_eq_one he

lemma endpoints_subset [DecidableEq V] : P.endpoints ⊆ P.support := by
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact List.mem_toFinset.mpr P.walk.start_mem_support
  · have he := Finset.mem_singleton.mp hv
    subst v
    exact List.mem_toFinset.mpr P.walk.end_mem_support

lemma support_eq [DecidableEq V] : P.support = P.endpoints ∪ P.interior := by
  exact (Finset.union_sdiff_of_subset P.endpoints_subset).symm
end PositivePath

/-- Disjointness is of entire physical vertex supports, not just endpoints. -/
structure PathSystem (G : SimpleGraph V) (I : Type*) where
  path : I → PositivePath G
  disjoint : Pairwise fun i j => List.Disjoint (path i).walk.support (path j).walk.support

namespace PathSystem
variable (P : PathSystem G I)
lemma edge_owner_unique {i j : I} {e : Sym2 V}
    (hi : e ∈ (P.path i).walk.edges) (hj : e ∈ (P.path j).walk.edges) : i = j := by
  by_contra h
  induction e using Sym2.ind with | _ x y =>
    exact P.disjoint h ((P.path i).walk.fst_mem_support_of_mem_edges hi)
      ((P.path j).walk.fst_mem_support_of_mem_edges hj)

/-- Every HP component is a literal physical path retaining its full composites. -/
def ofHP {T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]
    {M : PhysicalPathCover.Matching T} {B : T → U → Prop}
    (D : PhysicalPathCover.CompositeFamily M B G) (s : PhysicalPathCover.State M B) :
    PathSystem G s.representatives where
  path i := {
    first := D.vertex (.inl (s.componentLeft i.val))
    last := D.vertex (.inl (s.componentRight i.val))
    walk := D.path s i
    simple := D.path_isPath s i
    distinct := D.path_endpoints_ne s i }
  disjoint := fun _ _ h => D.paths_disjoint s h
end PathSystem

/-- Literal ordered concatenation. The vertices after the final index are irrelevant. -/
def chainWalk (a : ℕ → V) : (n : ℕ) →
    ((i : ℕ) → i < n → G.Walk (a i) (a (i + 1))) → G.Walk (a 0) (a n)
  | 0, _ => .nil
  | n + 1, p => (chainWalk a n (fun i hi => p i (Nat.lt_succ_of_lt hi))).append
      (p n (Nat.lt_succ_self n))

lemma chainWalk_tail (a : ℕ → V) (n : ℕ)
    (p : (i : ℕ) → i < n → G.Walk (a i) (a (i + 1))) (v : V) :
    v ∈ (chainWalk a n p).support.tail ↔ ∃ i, ∃ hi : i < n, v ∈ (p i hi).support.tail := by
  induction n with
  | zero => simp [chainWalk]
  | succ n ih =>
    rw [chainWalk, Walk.tail_support_append, List.mem_append, ih]
    constructor
    · rintro (⟨i, hi, hv⟩ | hv)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hv⟩
      · exact ⟨n, Nat.lt_succ_self n, hv⟩
    · rintro ⟨i, hi, hv⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inl ⟨i, hi, hv⟩
      · exact Or.inr hv

lemma chainWalk_edges (a : ℕ → V) (n : ℕ)
    (p : (i : ℕ) → i < n → G.Walk (a i) (a (i + 1))) (e : Sym2 V) :
    e ∈ (chainWalk a n p).edges ↔ ∃ i, ∃ hi : i < n, e ∈ (p i hi).edges := by
  induction n with
  | zero => simp [chainWalk]
  | succ n ih =>
    rw [chainWalk, Walk.edges_append, List.mem_append, ih]
    constructor
    · rintro (⟨i, hi, he⟩ | he)
      · exact ⟨i, Nat.lt_succ_of_lt hi, he⟩
      · exact ⟨n, Nat.lt_succ_self n, he⟩
    · rintro ⟨i, hi, he⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inl ⟨i, hi, he⟩
      · exact Or.inr he

lemma chainWalk_length (a : ℕ → V) (n : ℕ)
    (p : (i : ℕ) → i < n → G.Walk (a i) (a (i + 1))) :
    (chainWalk a n p).length = ∑ i : Fin n, (p i i.isLt).length := by
  induction n with
  | zero => simp [chainWalk]
  | succ n ih =>
    rw [chainWalk, Walk.length_append, ih, Fin.sum_univ_castSucc]
    rfl

lemma chainWalk_tail_nodup (a : ℕ → V) (n : ℕ)
    (p : (i : ℕ) → i < n → G.Walk (a i) (a (i + 1)))
    (hp : ∀ i hi, (p i hi).support.tail.Nodup)
    (hd : ∀ i hi j hj, i ≠ j → List.Disjoint (p i hi).support.tail (p j hj).support.tail) :
    (chainWalk a n p).support.tail.Nodup := by
  induction n with
  | zero => simp [chainWalk]
  | succ n ih =>
    rw [chainWalk, Walk.tail_support_append, List.nodup_append']
    refine ⟨ih (fun i hi => p i (Nat.lt_succ_of_lt hi)) (fun i hi => hp i (Nat.lt_succ_of_lt hi))
      (fun i hi j hj hij => hd i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj) hij),
      hp n (Nat.lt_succ_self n), ?_⟩
    intro v hv hw
    obtain ⟨i, hi, hv⟩ := (chainWalk_tail a n _ v).mp hv
    exact hd i (Nat.lt_succ_of_lt hi) n (Nat.lt_succ_self n) (Nat.ne_of_lt hi) hv hw

/-- Half-open supports are a convenient exact geometric criterion for a cycle.
The length test excludes a doubled single edge. -/
theorem chainWalk_isCycle (a : ℕ → V) (n : ℕ)
    (p : (i : ℕ) → i < n → G.Walk (a i) (a (i + 1))) (hc : a n = a 0)
    (hp : ∀ i hi, (p i hi).support.tail.Nodup)
    (hd : ∀ i hi j hj, i ≠ j → List.Disjoint (p i hi).support.tail (p j hj).support.tail)
    (hl : 3 ≤ ∑ i : Fin n, (p i i.isLt).length) :
    ((chainWalk a n p).copy rfl hc).IsCycle := by
  have hlen : 3 ≤ ((chainWalk a n p).copy rfl hc).length := by
    simpa only [Walk.length_copy, chainWalk_length] using hl
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, hlen⟩
  apply Walk.IsPath.mk'
  rw [Walk.support_tail_of_not_nil _ (Walk.not_nil_iff_lt_length.mpr (by omega))]
  simpa only [Walk.support_copy] using chainWalk_tail_nodup a n p hp hd

end StarWindowLocal
