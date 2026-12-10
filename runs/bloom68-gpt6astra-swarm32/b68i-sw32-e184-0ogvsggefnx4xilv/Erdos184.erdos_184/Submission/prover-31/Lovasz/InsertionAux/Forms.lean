import Submission.Lovasz.InsertionAux.Branches

/-! Splitting an indexed path at a root and reconstructing it after branch reversals. -/

open SimpleGraph
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.tacticCheckInstances true

namespace Lovasz.InsertionAux

variable {V : Type*} [DecidableEq V]

lemma pathPiece_eq {p q : PathPiece V} (hf : p.first = q.first) (hl : p.last = q.last)
    (hs : p.walk.support = q.walk.support) : p = q := by
  rcases p with ⟨a, b, p, hp, hn⟩
  rcases q with ⟨c, d, q, hq, hm⟩
  dsimp at hf hl hs
  subst c
  subst d
  have h := Walk.ext_support hs
  subst q
  rfl

lemma exists_branch {u v : V} (p : (⊤ : SimpleGraph V).Walk u v) (hp : p.IsPath) :
    ∃ b : Branch u, b.tip = v ∧ b.walk.support = p.support := by
  cases p with
  | nil => exact ⟨none, rfl, rfl⟩
  | cons h p =>
    have hh := (Walk.cons_isPath_iff h p).mp hp
    exact ⟨some ⟨_, _, p, hh.1, hh.2⟩, rfl, rfl⟩

lemma exists_rootedPiece (p : PathPiece V) {u : V} (hu : u ∈ p.walk.support) :
    ∃ q : RootedPiece u, q.piece = p := by
  let l := p.walk.takeUntil u hu
  let r := p.walk.dropUntil u hu
  have hl : l.IsPath := p.simple.takeUntil hu
  have hr : r.IsPath := p.simple.dropUntil hu
  have hjoin : l.append r = p.walk := p.walk.take_spec hu
  obtain ⟨a, hat, has⟩ := exists_branch l.reverse hl.reverse
  obtain ⟨b, hbt, hbs⟩ := exists_branch r hr
  have hbTail : b.vertices = r.support.tail := by
    rw [← hbs, Branch.support_walk]
    rfl
  have hsupport : ((u :: a.vertices).reverse ++ b.vertices) = p.walk.support := by
    rw [← Branch.support_walk a, has, Walk.support_reverse, List.reverse_reverse,
      hbTail, ← Walk.support_append, hjoin]
  have hnd : ((u :: a.vertices).reverse ++ b.vertices).Nodup :=
    hsupport ▸ p.simple.support_nodup
  have hd : a.vertices.Disjoint b.vertices := by
    intro x hx hy
    exact (List.disjoint_of_nodup_append hnd)
      (by simp only [List.mem_reverse, List.mem_cons]; exact Or.inr hx) hy
  have hn : a.active ∨ b.active := by
    cases a <;> cases b <;> simp only [Branch.active, Option.isSome_none,
      Bool.false_eq_true, Option.isSome_some, or_true, true_or]
    exact (p.nontrivial (hat.symm.trans hbt)).elim
  let q : RootedPiece u := ⟨a, b, hd, hn⟩
  refine ⟨q, pathPiece_eq hat hbt ?_⟩
  simpa [q, RootedPiece.piece, Walk.support_append, Walk.support_reverse,
    Branch.support_walk] using hsupport

/-- A path is either wholly away from the root, or represented by its two
root-branches (one of which may be empty). -/
inductive PathForm (u : V) where
  | away (p : PathPiece V) (avoids : u ∉ p.walk.support)
  | rooted (p : RootedPiece u)

namespace PathForm

variable {u : V}

@[implicit_reducible] def piece : PathForm u → PathPiece V
  | .away p _ => p
  | .rooted p => p.piece

@[implicit_reducible] def branch : PathForm u → Bool → Branch u
  | .away _ _, _ => none
  | .rooted p, s => p.branch s

@[implicit_reducible] def orient : PathForm u → (Bool → Bool) → PathForm u
  | .away p h, _ => .away p h
  | .rooted p, o => .rooted (p.orient o)

@[simp] lemma branch_orient (p : PathForm u) (o : Bool → Bool) (s : Bool) :
    (p.orient o).branch s = (p.branch s).orient (o s) := by
  cases p with
  | away p h => cases ho : o s <;> rfl
  | rooted p => exact p.branch_orient o s

lemma orient_away (p : PathForm u) (o : Bool → Bool) (h : u ∉ p.piece.walk.support) :
    (p.orient o).piece = p.piece := by
  cases p with
  | away p h => rfl
  | rooted p => exact (h p.root_mem).elim

lemma avoids_edge {p : PathPiece V} (h : u ∉ p.walk.support) {e : Sym2 V}
    (he : e ∈ p.edgeFinset) : u ∉ e := by
  intro hu
  obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hu
  exact h (p.walk.fst_mem_support_of_mem_edges (by simpa [PathPiece.edgeFinset] using he))

lemma mem_orient_edges (p : PathForm u) (o : Bool → Bool) (e : Sym2 V) :
    e ∈ (p.orient o).piece.edgeFinset ↔
      (u ∉ e ∧ e ∈ p.piece.edgeFinset) ∨
        ∃ s : Bool, (p.branch s).active ∧ e = s(u, ((p.branch s).orient (o s)).attach) := by
  cases p with
  | away p h =>
    simp only [orient, piece, branch, Branch.active_none, false_and, exists_false,
      or_false]
    exact ⟨fun he => ⟨avoids_edge h he, he⟩, And.right⟩
  | rooted p =>
    change e ∈ (p.orient o).piece.edgeFinset ↔
      (u ∉ e ∧ e ∈ p.piece.edgeFinset) ∨
        ∃ s : Bool, (p.branch s).active ∧ e = s(u, ((p.branch s).orient (o s)).attach)
    simp_rw [RootedPiece.mem_piece_edges, RootedPiece.branch_orient, Branch.mem_orient_edges]
    constructor
    · rintro ⟨s, (⟨hu, he⟩ | he)⟩
      · exact Or.inl ⟨hu, s, he⟩
      · exact Or.inr ⟨s, he⟩
    · rintro (⟨hu, s, he⟩ | ⟨s, he⟩)
      · exact ⟨s, Or.inl ⟨hu, he⟩⟩
      · exact ⟨s, Or.inr he⟩

@[simp] lemma orient_false_piece (p : PathForm u) :
    (p.orient (fun _ => false)).piece = p.piece := by
  cases p <;> rfl

lemma mem_edges (p : PathForm u) (e : Sym2 V) :
    e ∈ p.piece.edgeFinset ↔
      (u ∉ e ∧ e ∈ p.piece.edgeFinset) ∨
        ∃ s : Bool, (p.branch s).active ∧ e = s(u, (p.branch s).attach) := by
  simpa using p.mem_orient_edges (fun _ => false) e

lemma star_mem (p : PathForm u) (s : Bool) (h : (p.branch s).active) :
    s(u, (p.branch s).attach) ∈ p.piece.edgeFinset :=
  (p.mem_edges _).2 (Or.inr ⟨s, h, rfl⟩)

lemma attach_injective (p : PathForm u) {s t : Bool}
    (hs : (p.branch s).active) (ht : (p.branch t).active)
    (h : (p.branch s).attach = (p.branch t).attach) : s = t := by
  cases p with
  | away p hu => exact (Branch.active_none hs).elim
  | rooted p => exact p.attach_injective hs ht h

lemma endpoint_branch (p : PathForm u) {x : V} (hx : x ≠ u)
    (he : p.piece.first = x ∨ p.piece.last = x) :
    (u ∉ p.piece.walk.support) ∨
      ∃ s, (p.branch s).active ∧ (p.branch s).tip = x := by
  cases p with
  | away p hu => exact Or.inl hu
  | rooted p =>
    apply Or.inr
    rcases he with he | he
    · refine ⟨false, ?_, he⟩
      exact p.left.active_of_tip_ne (fun hroot => hx (he.symm.trans hroot))
    · refine ⟨true, ?_, he⟩
      exact p.right.active_of_tip_ne (fun hroot => hx (he.symm.trans hroot))

lemma ends_balance (p : PathForm u) (o : Bool → Bool) (x : V) :
    ForestAux.ends (p.orient o).piece x +
        (∑ s : Bool, if (p.branch s).active then
          (if ((p.branch s).orient (o s)).attach = x then 1 else 0) else 0) =
      ForestAux.ends p.piece x +
        (∑ s : Bool, if (p.branch s).active then
          (if (p.branch s).attach = x then 1 else 0) else 0) := by
  cases p with
  | away p hu => simp [orient, piece, branch]
  | rooted p =>
    have hl := p.left.ends_balance (o false) x
    have hr := p.right.ends_balance (o true) x
    simp only [orient, piece, ForestAux.ends, RootedPiece.piece, RootedPiece.orient,
      Fintype.sum_bool, branch, RootedPiece.branch, Bool.false_eq_true, if_false,
      if_true]
    omega

lemma exists_form (p : PathPiece V) (u : V) : ∃ q : PathForm u, q.piece = p := by
  by_cases hu : u ∈ p.walk.support
  · obtain ⟨q, hq⟩ := exists_rootedPiece p hu
    exact ⟨.rooted q, hq⟩
  · exact ⟨.away p hu, rfl⟩

end PathForm

end Lovasz.InsertionAux
