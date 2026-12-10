import Submission.Lovasz.Forest

/-! Rooted path branches and their independent tail reversals. -/

open SimpleGraph
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Lovasz.InsertionAux

variable {V : Type*} [DecidableEq V]

/-- The part of a nonempty branch after its root. It may have length zero. -/
structure BranchTail (u : V) where
  first : V
  last : V
  walk : (⊤ : SimpleGraph V).Walk first last
  simple : walk.IsPath
  avoids : u ∉ walk.support

namespace BranchTail

variable {u : V}

@[implicit_reducible] def reverse (p : BranchTail u) : BranchTail u where
  first := p.last
  last := p.first
  walk := p.walk.reverse
  simple := p.simple.reverse
  avoids := by simpa using p.avoids

lemma root_ne_first (p : BranchTail u) : u ≠ p.first :=
  fun h => p.avoids ((congrArg (fun x => x ∈ p.walk.support) h).mpr p.walk.start_mem_support)

lemma root_ne_last (p : BranchTail u) : u ≠ p.last :=
  fun h => p.avoids ((congrArg (fun x => x ∈ p.walk.support) h).mpr p.walk.end_mem_support)

end BranchTail

/-- `none` is the length-zero branch at the root. -/
abbrev Branch (u : V) := Option (BranchTail u)

namespace Branch

variable {u : V}

@[implicit_reducible] def tip : Branch u → V
  | none => u
  | some p => p.last

@[implicit_reducible] def attach : Branch u → V
  | none => u
  | some p => p.first

@[implicit_reducible] def vertices : Branch u → List V
  | none => []
  | some p => p.walk.support

@[implicit_reducible] def coreEdges : Branch u → Finset (Sym2 V)
  | none => ∅
  | some p => p.walk.edges.toFinset

@[implicit_reducible] def active (b : Branch u) : Prop := b.isSome = true

instance (b : Branch u) : Decidable b.active := inferInstanceAs (Decidable (b.isSome = true))

@[implicit_reducible] def walk : (b : Branch u) → (⊤ : SimpleGraph V).Walk u b.tip
  | none => .nil
  | some p => p.walk.cons p.root_ne_first

/-- Branch edges, with the dependent walk endpoints hidden. -/
def edgeFinset (b : Branch u) : Finset (Sym2 V) := b.walk.edges.toFinset

@[implicit_reducible] def orient (b : Branch u) (o : Bool) : Branch u :=
  if o then b.map BranchTail.reverse else b

@[simp] lemma orient_false (b : Branch u) : b.orient false = b := rfl

@[simp] lemma active_none : ¬active (none : Branch u) := by simp [active]
@[simp] lemma active_some (p : BranchTail u) : active (some p : Branch u) := rfl

@[simp] lemma active_orient (b : Branch u) (o : Bool) : (b.orient o).active ↔ b.active := by
  cases b <;> cases o <;> simp [orient, active]

@[simp] lemma tip_orient (b : Branch u) (o : Bool) :
    (b.orient o).tip = if o then b.attach else b.tip := by
  cases b <;> cases o <;> rfl

@[simp] lemma attach_orient (b : Branch u) (o : Bool) :
    (b.orient o).attach = if o then b.tip else b.attach := by
  cases b <;> cases o <;> rfl

@[simp] lemma mem_vertices_orient (b : Branch u) (o : Bool) (x : V) :
    x ∈ (b.orient o).vertices ↔ x ∈ b.vertices := by
  cases b <;> cases o <;> simp [orient, vertices, BranchTail.reverse]

@[simp] lemma coreEdges_orient (b : Branch u) (o : Bool) :
    (b.orient o).coreEdges = b.coreEdges := by
  cases b <;> cases o <;> simp [orient, coreEdges, BranchTail.reverse]

lemma vertices_nodup (b : Branch u) : b.vertices.Nodup := by
  cases b with
  | none => simp [vertices]
  | some p => exact p.simple.support_nodup

lemma root_not_vertices (b : Branch u) : u ∉ b.vertices := by
  cases b with
  | none => simp [vertices]
  | some p => exact p.avoids

lemma root_ne_attach (b : Branch u) (h : b.active) : u ≠ b.attach := by
  cases b with
  | none => exact (active_none h).elim
  | some p => exact p.root_ne_first

lemma root_ne_tip (b : Branch u) (h : b.active) : u ≠ b.tip := by
  cases b with
  | none => exact (active_none h).elim
  | some p => exact p.root_ne_last

lemma active_of_tip_ne (b : Branch u) (h : b.tip ≠ u) : b.active := by
  cases b with
  | none => exact (h rfl).elim
  | some p => rfl

lemma attach_mem_vertices (b : Branch u) (h : b.active) : b.attach ∈ b.vertices := by
  cases b with
  | none => exact (active_none h).elim
  | some p => exact p.walk.start_mem_support

lemma tip_mem_vertices (b : Branch u) (h : b.active) : b.tip ∈ b.vertices := by
  cases b with
  | none => exact (active_none h).elim
  | some p => exact p.walk.end_mem_support

@[simp] lemma support_walk (b : Branch u) : b.walk.support = u :: b.vertices := by
  cases b <;> rfl

lemma walk_simple (b : Branch u) : b.walk.IsPath := by
  rw [Walk.isPath_def, support_walk, List.nodup_cons]
  exact ⟨b.root_not_vertices, b.vertices_nodup⟩

lemma core_not_root (b : Branch u) {e : Sym2 V} (he : e ∈ b.coreEdges) : u ∉ e := by
  cases b with
  | none => simp [coreEdges] at he
  | some p =>
    intro hu
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hu
    exact p.avoids (p.walk.fst_mem_support_of_mem_edges (by simpa [coreEdges] using he))

lemma mem_walk_edges (b : Branch u) (e : Sym2 V) :
    e ∈ b.edgeFinset ↔ e ∈ b.coreEdges ∨ (b.active ∧ e = s(u, b.attach)) := by
  cases b <;> simp [edgeFinset, walk, tip, coreEdges, active, attach, Walk.edges_cons, Walk.edges_nil, or_comm]

lemma mem_orient_edges (b : Branch u) (o : Bool) (e : Sym2 V) :
    e ∈ (b.orient o).edgeFinset ↔
      (u ∉ e ∧ e ∈ b.edgeFinset) ∨
        (b.active ∧ e = s(u, (b.orient o).attach)) := by
  rw [mem_walk_edges, coreEdges_orient, active_orient, mem_walk_edges]
  constructor
  · rintro (he | he)
    · exact Or.inl ⟨b.core_not_root he, Or.inl he⟩
    · exact Or.inr he
  · rintro (⟨hue, he | ⟨_, rfl⟩⟩ | he)
    · exact Or.inl he
    · exact (hue (by simp)).elim
    · exact Or.inr he

lemma ends_balance (b : Branch u) (o : Bool) (x : V) :
    (if (b.orient o).tip = x then (1 : ℕ) else 0) +
        (if b.active then (if (b.orient o).attach = x then 1 else 0) else 0) =
      (if b.tip = x then 1 else 0) +
        (if b.active then (if b.attach = x then 1 else 0) else 0) := by
  cases b <;> cases o <;> simp [orient, tip, attach, active, BranchTail.reverse, Nat.add_comm]

end Branch

/-- Two branches whose only common vertex is the root. -/
structure RootedPiece (u : V) where
  left : Branch u
  right : Branch u
  disjoint : left.vertices.Disjoint right.vertices
  nonempty : left.active ∨ right.active

namespace RootedPiece

variable {u : V}

lemma simple (p : RootedPiece u) : (p.left.walk.reverse.append p.right.walk).IsPath := by
  apply Walk.IsPath.mk'
  rw [Walk.support_append, Walk.support_reverse, Branch.support_walk,
    Branch.support_walk, List.tail_cons]
  apply List.Nodup.append
  · simpa only [Walk.support_reverse, Branch.support_walk] using
      p.left.walk_simple.reverse.support_nodup
  · exact p.right.vertices_nodup
  · intro x hx hy
    simp only [List.mem_reverse, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact p.right.root_not_vertices hy
    · exact p.disjoint hx hy

lemma tips_ne (p : RootedPiece u) : p.left.tip ≠ p.right.tip := by
  intro he
  rcases p.nonempty with h | h
  · have hl := p.left.tip_mem_vertices h
    cases hr : p.right with
    | none => exact p.left.root_ne_tip h (by simpa [hr, Branch.tip] using he.symm)
    | some q =>
      have hh : p.right.active := by simp [hr]
      exact p.disjoint hl (he ▸ p.right.tip_mem_vertices hh)
  · have hr := p.right.tip_mem_vertices h
    cases hl : p.left with
    | none => exact p.right.root_ne_tip h (by simpa [hl, Branch.tip] using he)
    | some q =>
      have hh : p.left.active := by simp [hl]
      exact p.disjoint (he.symm ▸ p.left.tip_mem_vertices hh) hr

@[implicit_reducible] def piece (p : RootedPiece u) : PathPiece V where
  first := p.left.tip
  last := p.right.tip
  walk := p.left.walk.reverse.append p.right.walk
  simple := p.simple
  nontrivial := p.tips_ne

@[implicit_reducible] def branch (p : RootedPiece u) (s : Bool) : Branch u := if s then p.right else p.left

@[implicit_reducible] def orient (p : RootedPiece u) (o : Bool → Bool) : RootedPiece u where
  left := p.left.orient (o false)
  right := p.right.orient (o true)
  disjoint := by
    intro x hx hy
    exact p.disjoint ((Branch.mem_vertices_orient _ _ _).mp hx)
      ((Branch.mem_vertices_orient _ _ _).mp hy)
  nonempty := by simpa using p.nonempty

@[simp] lemma branch_orient (p : RootedPiece u) (o : Bool → Bool) (s : Bool) :
    (p.orient o).branch s = (p.branch s).orient (o s) := by cases s <;> rfl

lemma mem_piece_edges (p : RootedPiece u) (e : Sym2 V) :
    e ∈ p.piece.edgeFinset ↔ ∃ s : Bool, e ∈ (p.branch s).edgeFinset := by
  simp [piece, PathPiece.edgeFinset, Walk.edges_append, branch, Branch.edgeFinset, Bool.exists_bool]

lemma root_mem (p : RootedPiece u) : u ∈ p.piece.walk.support := by
  simp [piece, Walk.mem_support_append_iff]

lemma attach_injective (p : RootedPiece u) {s t : Bool}
    (hs : (p.branch s).active) (ht : (p.branch t).active)
    (h : (p.branch s).attach = (p.branch t).attach) : s = t := by
  cases s <;> cases t
  · rfl
  · exact (p.disjoint (p.left.attach_mem_vertices hs)
      (h ▸ p.right.attach_mem_vertices ht)).elim
  · exact (p.disjoint (h.symm ▸ p.left.attach_mem_vertices ht)
      (p.right.attach_mem_vertices hs)).elim
  · rfl

end RootedPiece

end Lovasz.InsertionAux
