import Submission.GroupDefs

/-! # Extending a partial routing by one request -/

namespace EG184.GroupRoute

open SimpleGraph
open scoped Classical

universe u v w

variable {V : Type u} {I : Type v} {J : Type w} [DecidableEq V]

/-- Before any request is processed, any family of walks is a valid packing. -/
theorem packed_empty (G : SimpleGraph V) (a b : I → V) (g : I → J)
    (p : ∀ j, G.Walk (a j) (b j)) (L h : ℕ) : Packed G a b g ∅ p L h := by
  classical
  constructor <;> simp [inside]

variable [DecidableEq I] {G : SimpleGraph V} {a b : I → V} {s : Finset I}
  {p : ∀ j, G.Walk (a j) (b j)} {i : I}

/-- Updating at a fresh request adds one use precisely at its internal vertices. -/
private theorem inside_insert_update (hi : i ∉ s) (q : G.Walk (a i) (b i)) (z : V) :
    inside G a b (insert i s) (Function.update p i q) z =
      if z ∈ q.support ∧ z ≠ a i ∧ z ≠ b i then inside G a b s p z + 1
      else inside G a b s p z := by
  classical
  have hf : (s.filter fun j => z ∈ (Function.update p i q j).support ∧ z ≠ a j ∧ z ≠ b j) =
      s.filter fun j => z ∈ (p j).support ∧ z ≠ a j ∧ z ≠ b j := by
    apply Finset.filter_congr
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simp only [Function.update_of_ne hji]
  simp only [inside, Finset.filter_insert, hf, Function.update_self]
  split_ifs
  · exact Finset.card_insert_of_notMem (fun hj => hi (Finset.mem_filter.mp hj).1)
  · rfl

variable [Fintype V] [Fintype I] {g : I → J} {L h : ℕ}

/-- Extend a packing by routing a fresh request on a short path outside the
forbidden vertices and disjoint from the reserved edges. -/
theorem Packed.extend (K : Packed G a b g s p L h) (hi : i ∉ s) (q : G.Walk (a i) (b i))
    (hpath : q.IsPath) (hlen : q.length ≤ L)
    (havoid : ∀ z ∈ q.support, z ∉ forbidden G a b g s p h i)
    (hedges : Disjoint q.edgeSet (↑(used G a b s p) : Set (Sym2 V))) :
    ∃ p' : ∀ j, G.Walk (a j) (b j), Packed G a b g (insert i s) p' L h := by
  classical
  let p' : ∀ j, G.Walk (a j) (b j) := Function.update p i q
  have hnew : p' i = q := by simp [p']
  have hold {j : I} (hj : j ∈ s) : p' j = p j := by
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simp [p', hji]
  -- Separate the three reasons a visited vertex could be forbidden.
  simp only [forbidden, Finset.mem_union, not_or, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_insert,
    Finset.mem_singleton] at havoid
  have edge (j : I) (hj : j ∈ s) : Disjoint q.edgeSet (p j).edgeSet := by
    apply hedges.mono_right
    intro e he
    exact Finset.mem_biUnion.mpr ⟨j, hj, List.mem_toFinset.mpr he⟩
  have apart (j : I) (hj : j ∈ s) (hg : g j = g i) : List.Disjoint q.support (p j).support := by
    intro z hz hzj
    exact (havoid z hz).1.2 ⟨j, ⟨hj, hg⟩, hzj⟩
  -- The two pairwise conditions use the same new/old case split.
  have pair (j : I) (hj : j ∈ insert i s) (k : I) (hk : k ∈ insert i s) (hjk : j ≠ k) :
      Disjoint (p' j).edgeSet (p' k).edgeSet ∧
        (g j = g k → List.Disjoint (p' j).support (p' k).support) := by
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · have hks : k ∈ s := (Finset.mem_insert.mp hk).resolve_left hjk.symm
      simp only [hnew, hold hks]
      exact ⟨edge k hks, fun hg => apart k hks hg.symm⟩
    rcases Finset.mem_insert.mp hk with rfl | hks
    · simp only [hold hjs, hnew]
      exact ⟨(edge j hjs).symm, fun hg => (apart j hjs hg).symm⟩
    · simp only [hold hjs, hold hks]
      exact ⟨K.disj j hjs k hks hjk, K.apart j hjs k hks hjk⟩
  refine ⟨p', {
    path := ?_
    len := ?_
    disj := fun j hj k hk hjk => (pair j hj k hk hjk).1
    apart := fun j hj k hk hjk => (pair j hj k hk hjk).2
    safe := ?_
    cap := ?_ }⟩
  · rw [Finset.forall_mem_insert, hnew]
    exact ⟨hpath, fun j hj => by simpa only [hold hj] using K.path j hj⟩
  · rw [Finset.forall_mem_insert, hnew]
    exact ⟨hlen, fun j hj => by simpa only [hold hj] using K.len j hj⟩
  · rw [Finset.forall_mem_insert, hnew]
    constructor
    · intro j hij hg
      exact ⟨fun hz => (havoid _ hz).2 ⟨j, ⟨hij.symm, hg.symm⟩, Or.inl rfl⟩,
        fun hz => (havoid _ hz).2 ⟨j, ⟨hij.symm, hg.symm⟩, Or.inr rfl⟩⟩
    · intro j hj k hjk hg
      simpa only [hold hj] using K.safe j hj k hjk hg
  · intro z
    change inside G a b (insert i s) (Function.update p i q) z ≤ h
    rw [inside_insert_update hi q z]
    split_ifs with hz
    · apply Nat.succ_le_of_lt
      apply lt_of_not_ge
      intro hsat
      exact (havoid z hz.1).1.1 ⟨hsat, hz.2⟩
    · exact K.cap z

end EG184.GroupRoute
