import Submission.E713.PRVRail

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Two clean rails determine the embedding. In each rail we use its actual
cyclic edge label, including at the wraparound. Common labels account for
exactly the 63 identified rungs. -/
noncomputable section
open SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PRV
variable {X : Type} [Fintype X] {G : SimpleGraph X} {t : Table X} {cl : Closed G t}
    (m : Bool → Rail X)
    (clean : ∀ s, Clean cl (m s))
    (cross : ∀ s u, s ≠ u → Across cl (m s) (m u))
    (same : ∀ j : Ix, j ≠ 63 → label t (m false) j = label t (m true) j)
    (split : label t (m false) 63 ≠ label t (m true) 63)

private def rung : Option Ix → X
  | none => label t (m true) 63
  | some j => label t (m false) j
private def name : Row → X := Sum.elim (fun b ↦ m b.1 b.2) (rung (t := t) m)
private def col (p : Branch × Bool) := wit cl (m p.1.1) p.1.2 p.2

include clean cross in
private lemma move_inj : Function.Injective (fun b : Branch ↦ m b.1 b.2) := by
  rintro ⟨s,j⟩ ⟨u,k⟩ he
  by_cases eq : s = u
  · subst u; apply congrArg (Prod.mk s); apply Sum.inl.inj (β := Ix)
    exact (clean s).pts (a₁ := Sum.inl j) (a₂ := Sum.inl k) he
  · exact ((cross s u eq).pm (.inl j) k he).elim

include clean cross in
private lemma move_ne_lab (s u : Bool) (j k : Ix) : m s j ≠ label t (m u) k := by
  intro he; by_cases eq : s = u
  · subst u; have := (clean s).pts (a₁ := Sum.inl j) (a₂ := Sum.inr k) he; contradiction
  · exact (cross u s (Ne.symm eq)).pm (.inr k) j he.symm

include clean same split in
private lemma rung_inj : Function.Injective (rung (t := t) m) := by
  have hi (s : Bool) : Function.Injective (label t (m s)) := fun a b e ↦
    Sum.inr.inj ((clean s).pts (a₁ := Sum.inr a) (a₂ := Sum.inr b) e)
  have ne (j : Ix) : label t (m false) j ≠ label t (m true) 63 := by
    by_cases hj : j = 63
    · exact hj ▸ split
    · rw [same j hj]; exact fun he ↦ hj (hi true he)
  rintro (_|j) (_|k) he
  · rfl
  · exact (ne k he.symm).elim
  · exact (ne j he).elim
  · exact congrArg some (hi false he)

include clean cross same split in
private lemma name_inj : Function.Injective (name (t := t) m) := by
  rintro (b|o) (c|v) he
  · exact congrArg Sum.inl (move_inj m clean cross he)
  · cases v <;> exact (move_ne_lab m clean cross _ _ _ _ he).elim
  · cases o <;> exact (move_ne_lab m clean cross _ _ _ _ he.symm).elim
  · exact congrArg Sum.inr (rung_inj m clean same split he)

include clean cross in
private lemma col_inj : Function.Injective (col (cl := cl) m) := by
  rintro ⟨⟨s,j⟩,a⟩ ⟨⟨u,k⟩,b⟩ he; by_cases eq : s = u
  · subst u; have eq := (clean s).cols (a₁ := (j,a)) (a₂ := (k,b)) he
    exact congrArg (fun q : Ix × Bool ↦ ((s,q.1),q.2)) eq
  · exact ((cross s u eq).cc j a k b he).elim

include clean cross in
private lemma disjoint (r : Row) (q : Branch × Bool) : name (t := t) m r ≠ col (cl := cl) m q := by
  have ne (s : Bool) (r : Ix ⊕ Ix) : point t (m s) r ≠ col (cl := cl) m q := by
    by_cases h : s = q.1.1
    · subst s; exact (clean _).rc _ _ _
    · exact (cross _ _ h).rc _ _ _
  rcases r with ⟨s,j⟩ | (_|j)
  · exact ne s (.inl j)
  · exact ne true (.inr 63)
  · exact ne false (.inr j)

omit [Fintype X] in
include same in
private lemma name_p2 (s : Branch) : name (t := t) m (p2 s) = label t (m s.1) s.2 := by
  rcases s with ⟨s,j⟩; cases s
  · simp [name,p2,rung]
  · by_cases h : j = 63
    · subst j; rfl
    · simpa [name,p2,rung,h] using same j h

/-- Distinct last labels force the forbidden placement. -/
def placement : Placement G where
  row := ⟨name m,name_inj m clean cross same split⟩
  col := ⟨col m,col_inj m clean cross⟩
  ne_rc := disjoint m clean cross
  on0 s b := (pal_adj cl ((clean s.1).edge s.2) b).1
  on1 s b := (pal_adj cl ((clean s.1).edge s.2) b).2
  on2 s b := by
    change G.Adj (name m (p2 s)) _
    rw [name_p2 m same]; have ha := pal_adj cl ((clean s.1).edge s.2) b
    exact cl.complete ((clean s.1).edge s.2) ha.1 ha.2

end Erdos713Partial.Prism.PRV
