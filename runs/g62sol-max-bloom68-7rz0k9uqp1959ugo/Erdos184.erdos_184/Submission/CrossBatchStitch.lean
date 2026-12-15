import Submission.Packing
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Cyclic concatenation of walks

A cyclic sequence of walks with disjoint edge sets and disjoint tail supports stitches to a
simple cycle, provided at least one segment is nonempty. The tail formulation also allows
nil segments, or one segment which is itself a cycle. -/

namespace Erdos184.WalkStitch

open SimpleGraph

universe u
variable {V : Type u} {G D : SimpleGraph V}

private def chain (x : ℕ → V) : (n : ℕ) →
    (∀ i < n, G.Walk (x i) (x (i+1))) → G.Walk (x 0) (x n)
  | 0, _ => .nil
  | n+1, P => (chain x n fun i hi ↦ P i (Nat.lt_succ_of_lt hi)).append (P n n.lt_succ_self)

private theorem mem_edgeSet_chain (x : ℕ → V) (n : ℕ)
    (P : ∀ i < n, G.Walk (x i) (x (i+1))) {e : Sym2 V} :
    e ∈ (chain x n P).edgeSet ↔ ∃ (i : ℕ) (hi : i < n), e ∈ (P i hi).edgeSet := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain, Walk.edgeSet_append, Set.mem_union, ih]
    constructor
    · rintro (⟨i, hi, he⟩ | he)
      · exact ⟨i, Nat.lt_succ_of_lt hi, he⟩
      · exact ⟨n, n.lt_succ_self, he⟩
    · rintro ⟨i, hi, he⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hn | rfl
      · exact Or.inl ⟨i, hn, he⟩
      · exact Or.inr he

private theorem mem_tail_chain (x : ℕ → V) (n : ℕ)
    (P : ∀ i < n, G.Walk (x i) (x (i+1))) {v : V} :
    v ∈ (chain x n P).support.tail ↔ ∃ (i : ℕ) (hi : i < n), v ∈ (P i hi).support.tail := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain, Walk.tail_support_append, List.mem_append, ih]
    constructor
    · rintro (⟨i, hi, hv⟩ | hv)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hv⟩
      · exact ⟨n, n.lt_succ_self, hv⟩
    · rintro ⟨i, hi, hv⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hn | rfl
      · exact Or.inl ⟨i, hn, hv⟩
      · exact Or.inr hv

private theorem length_le_chain (x : ℕ → V) (n : ℕ)
    (P : ∀ i < n, G.Walk (x i) (x (i+1))) (i : ℕ) (hi : i < n) :
    (P i hi).length ≤ (chain x n P).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [chain, Walk.length_append]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hn | rfl
    · exact (ih (fun j hj ↦ P j (Nat.lt_succ_of_lt hj)) hn).trans (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _

private theorem chain_simple (x : ℕ → V) (n : ℕ)
    (P : ∀ i < n, G.Walk (x i) (x (i+1)))
    (htrail : ∀ i hi, (P i hi).IsTrail) (htail : ∀ i hi, (P i hi).support.tail.Nodup)
    (hedges : ∀ ⦃i j⦄ (hi : i < n) (hj : j < n), i ≠ j → Disjoint (P i hi).edgeSet (P j hj).edgeSet)
    (hverts : ∀ ⦃i j⦄ (hi : i < n) (hj : j < n), i ≠ j →
      (P i hi).support.tail.Disjoint (P j hj).support.tail) :
    (chain x n P).IsTrail ∧ (chain x n P).support.tail.Nodup := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    let Q (i : ℕ) (hi : i < n) := P i (Nat.lt_succ_of_lt hi)
    have hQ := ih Q (fun i hi ↦ htrail i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ htail i (Nat.lt_succ_of_lt hi))
      (fun {_ _} hi hj ↦ hedges (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))
      (fun {_ _} hi hj ↦ hverts (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))
    change ((chain x n Q).append (P n n.lt_succ_self)).IsTrail ∧
      ((chain x n Q).append (P n n.lt_succ_self)).support.tail.Nodup
    rw [Walk.isTrail_append, Walk.tail_support_append, List.nodup_append']
    refine ⟨⟨hQ.1, htrail _ _, List.disjoint_left.mpr ?_⟩, ⟨hQ.2, htail _ _, List.disjoint_left.mpr ?_⟩⟩
    · intro e he he'
      have hm : e ∈ (chain x n Q).edgeSet := he
      obtain ⟨i, hi, he⟩ := (mem_edgeSet_chain x n Q).mp hm
      exact Set.disjoint_left.mp (hedges (Nat.lt_succ_of_lt hi) n.lt_succ_self hi.ne) he he'
    · intro v hv hv'
      obtain ⟨i, hi, hv⟩ := (mem_tail_chain x n Q).mp hv
      exact List.disjoint_left.mp (hverts (Nat.lt_succ_of_lt hi) n.lt_succ_self hi.ne) hv hv'

variable {n : ℕ}

private abbrev vertex (x : Fin (n+1) → V) (i : ℕ) : V :=
  x ⟨i % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩

private theorem vertex_start (x : Fin (n+1) → V) : vertex x 0 = x 0 :=
  congrArg x (Fin.ext (by simp))

private theorem vertex_end (x : Fin (n+1) → V) : vertex x (n+1) = x 0 :=
  congrArg x (Fin.ext (by simp))

private def segment (x : Fin (n+1) → V)
    (P : ∀ i : Fin (n+1), G.Walk (x i) (x (finRotate (n+1) i)))
    (i : ℕ) (hi : i < n+1) : G.Walk (vertex x i) (vertex x (i+1)) :=
  (P ⟨i, hi⟩).copy (congrArg x (Fin.ext (Nat.mod_eq_of_lt hi).symm)) (by
    apply congrArg x
    apply Fin.ext
    simp only [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod])

/-- Concatenate walks in the cyclic order `0, 1, …, n, 0`. -/
def stitch (x : Fin (n+1) → V)
    (P : ∀ i : Fin (n+1), G.Walk (x i) (x (finRotate (n+1) i))) : G.Walk (x 0) (x 0) :=
  (chain (vertex x) (n+1) (segment x P)).copy (vertex_start x) (vertex_end x)

theorem mem_edgeSet_stitch (x : Fin (n+1) → V)
    (P : ∀ i : Fin (n+1), G.Walk (x i) (x (finRotate (n+1) i))) {e : Sym2 V} :
    e ∈ (stitch x P).edgeSet ↔ ∃ i, e ∈ (P i).edgeSet := by
  rw [stitch, Walk.edgeSet_copy, mem_edgeSet_chain]
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨⟨i, hi⟩, by simpa only [segment, Walk.edgeSet_copy] using he⟩
  · rintro ⟨i, he⟩
    exact ⟨i.val, i.isLt, by simpa only [segment, Walk.edgeSet_copy] using he⟩

theorem length_le_stitch (x : Fin (n+1) → V)
    (P : ∀ i : Fin (n+1), G.Walk (x i) (x (finRotate (n+1) i))) (i : Fin (n+1)) :
    (P i).length ≤ (stitch x P).length := by
  rw [stitch, Walk.length_copy]
  have h := length_le_chain (vertex x) (n+1) (segment x P) i.val i.isLt
  rw [segment, Walk.length_copy] at h
  exact h

/-- The stitched walk is a cycle if the segments are trails with mutually disjoint edges,
and the segments' tail supports together have no repeats. -/
theorem stitch_isCycle (x : Fin (n+1) → V)
    (P : ∀ i : Fin (n+1), G.Walk (x i) (x (finRotate (n+1) i)))
    (htrail : ∀ i, (P i).IsTrail) (htail : ∀ i, (P i).support.tail.Nodup)
    (hedges : Pairwise fun i j ↦ Disjoint (P i).edgeSet (P j).edgeSet)
    (hverts : Pairwise fun i j ↦ (P i).support.tail.Disjoint (P j).support.tail)
    (hpos : ∃ i, 0 < (P i).length) : (stitch x P).IsCycle := by
  have hn {i j : ℕ} (hi : i < n+1) (hj : j < n+1) (h : i ≠ j) :
      (⟨i, hi⟩ : Fin (n+1)) ≠ ⟨j, hj⟩ := fun he ↦ h (congrArg Fin.val he)
  have hc := chain_simple (vertex x) (n+1) (segment x P)
    (fun i hi ↦ by rw [segment, Walk.isTrail_copy]; exact htrail ⟨i, hi⟩)
    (fun i hi ↦ by rw [segment, Walk.support_copy]; exact htail ⟨i, hi⟩)
    (fun {_ _} hi hj h ↦ by
      rw [segment, segment, Walk.edgeSet_copy, Walk.edgeSet_copy]
      exact hedges (hn hi hj h))
    (fun {_ _} hi hj h ↦ by
      rw [segment, segment, Walk.support_copy, Walk.support_copy]
      exact hverts (hn hi hj h))
  apply (Walk.isCycle_def _).mpr
  refine ⟨by simpa only [stitch, Walk.isTrail_copy] using hc.1, ?_,
    by simpa only [stitch, Walk.support_copy] using hc.2⟩
  intro he
  obtain ⟨i, hi⟩ := hpos
  have hl := hi.trans_le (length_le_stitch x P i)
  rw [he, Walk.length_nil] at hl
  exact (Nat.lt_irrefl 0) hl

/-- A cycle described in any ambient graph is a good piece on exactly its edge set. -/
theorem goodPiece_of_edgeSet_eq {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) (he : p.edgeSet = D.edgeSet) : GoodPiece D := by
  have ht (e : Sym2 V) (hm : e ∈ p.edges) : e ∈ D.edgeSet := he ▸ hm
  exact Or.inr ⟨v, p.transfer D ht, hp.transfer ht, (Walk.edgeSet_transfer _ _).trans he⟩

end Erdos184.WalkStitch
