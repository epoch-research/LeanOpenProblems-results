import Submission.Configuration
import Submission.TreeInduction

/-! # Bin counts for growing and rerooting a tree

In the two-free-list count (`root = none`) the number of constrained bins at an active vertex is
its degree minus one. With a single root, the root uses its full degree instead. A new leaf has
no constrained bins, and its parent acquires one. In a tree of order at least two, increasing the
two-list quota at the testing parent has exactly the effect of rooting the quotas there.
-/

namespace Erdos548.Count

variable {R : Type*}

/-- Degree counted in the active vertex set. -/
noncomputable def degIn (T : SimpleGraph R) (S : Finset R) (v : R) : ℕ := by
  classical
  exact (S.filter (T.Adj v)).card

variable [DecidableEq R]

/-- Number of constrained lists at a role, with or without a single designated root. -/
noncomputable def slots (T : SimpleGraph R) (S : Finset R) (root : Option R) (v : R) : ℕ :=
  if v ∈ S then degIn T S v - (if root = some v then 0 else 1) else 0

theorem slots_notMem (T : SimpleGraph R) {S : Finset R} (root : Option R) {v : R} (hv : v ∉ S) :
    slots T S root v = 0 := by simp [slots, hv]

theorem slots_singleton (T : SimpleGraph R) (r : R) :
    slots T {r} (some r) = fun _ => 0 := by
  classical
  funext v
  rcases eq_or_ne v r with rfl | h
  · simp [slots, degIn]
  · simp [slots, h]

theorem slots_edge (T : SimpleGraph R) (r x : R) (ha : T.Adj x r) :
    slots T (insert x {r}) none = fun _ => 0 := by
  classical
  funext v
  rcases eq_or_ne v x with rfl | hvx
  · simp [slots, degIn, Finset.filter_insert, Finset.filter_singleton, ha]
  rcases eq_or_ne v r with rfl | hvr
  · simp [slots, degIn, Finset.filter_insert, Finset.filter_singleton, ha.symm]
  · simp [slots, hvx, hvr]

private theorem degIn_new (T : SimpleGraph R) {S : Finset R} {x p : R} (hp : p ∈ S)
    (hl : ∀ v ∈ S, T.Adj x v ↔ v = p) : degIn T (insert x S) x = 1 := by
  classical
  have hf : (insert x S).filter (T.Adj x) = {p} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hv, ha⟩
      · exact (T.irrefl ha).elim
      · exact (hl v hv).mp ha
    · rintro rfl
      exact ⟨Or.inr hp, (hl _ hp).mpr rfl⟩
  simp [degIn, hf]

private theorem degIn_old (T : SimpleGraph R) {S : Finset R} {x p v : R} (hx : x ∉ S)
    (hl : ∀ w ∈ S, T.Adj x w ↔ w = p) (hv : v ∈ S) :
    degIn T (insert x S) v = degIn T S v + (if v = p then 1 else 0) := by
  classical
  have hadj := (T.adj_comm v x).trans (hl v hv)
  have hn : x ∉ S.filter (T.Adj v) := fun h ↦ hx (Finset.mem_filter.mp h).1
  by_cases h : v = p
  · simp only [degIn, Finset.filter_insert, if_pos (hadj.mpr h), Finset.card_insert_of_notMem hn,
      if_pos h]
  · simp only [degIn, Finset.filter_insert, if_neg (mt hadj.mp h), if_neg h, Nat.add_zero]

/-- Growing by a leaf increments exactly the parent's quota, provided the old parent
already has a neighbor or is the exceptional single root. -/
theorem slots_insert (T : SimpleGraph R) {S : Finset R} {x p : R} (root : Option R)
    (hp : p ∈ S) (hx : x ∉ S) (hl : ∀ v ∈ S, T.Adj x v ↔ v = p)
    (hnew : root ≠ some x) (hold : root = some p ∨ 0 < degIn T S p) :
    slots T (insert x S) root = bump (slots T S root) p := by
  have hxp : x ≠ p := fun he ↦ hx (he ▸ hp)
  funext v
  rcases eq_or_ne v x with rfl | hvx
  · simp [slots, bump, hxp, hx, degIn_new T hp hl, hnew]
  by_cases hv : v ∈ S
  · have hd := degIn_old T hx hl hv
    rcases eq_or_ne v p with rfl | hvp
    · rw [slots, if_pos (Finset.mem_insert_of_mem hv), hd, bump, Function.update_self, slots,
        if_pos hp]
      by_cases e : root = some v
      · simp [e]
      · have hpos := hold.resolve_left e
        simp [e]; omega
    · simp [slots, bump, hvp, hv, hd]
  · simp [slots, bump, hv, hvx, show v ≠ p from fun he ↦ hv (he ▸ hp)]

/-- The bin identity that allows a failed extension at `p` to be counted as a single-root
configuration on the same tree. -/
theorem slots_root (T : SimpleGraph R) {S : Finset R} {p : R} (hp : p ∈ S)
    (hpos : 0 < degIn T S p) : slots T S (some p) = bump (slots T S none) p := by
  funext v
  rcases eq_or_ne v p with rfl | hvp
  · simp [slots, bump, hp]; omega
  · simp [slots, bump, hvp, hvp.symm]

omit [DecidableEq R] in
theorem degIn_pos [Fintype R] (T : SimpleGraph R) {S : Finset R} (ht : TreeOn T S)
    (hs : 2 ≤ S.card) {v : R} (hv : v ∈ S) : 0 < degIn T S v := by
  classical
  obtain ⟨w, hw, ha⟩ := exists_neighbor_in T S ht hs v hv
  exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ha⟩⟩

end Erdos548.Count
