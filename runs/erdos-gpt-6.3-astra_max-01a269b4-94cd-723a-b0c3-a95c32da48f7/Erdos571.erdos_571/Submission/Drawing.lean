import Submission.Stretch
import Submission.Line

/-!
# Realizing a stretched power by paths in a host graph
-/

namespace Erdos571
open SimpleGraph Finset Function
open scoped Classical
noncomputable section

variable {V : Type}

/-- Locations for two anchors and the vertices of the unstretched power. -/
structure Sites (P : Tile) (p : ℕ) (G : SimpleGraph V) (a : Bool → V) (f : P.Vert p → V) : Prop where
  ainj : Injective a
  finj : Injective f
  sep : ∀ b x, a b ≠ f x
  join : ∀ x, G.Adj (a (P.color x)) (f x)

/-- Add a path for each edge, with disjoint interiors, disjoint also from the sites. -/
structure Drawing (P : Tile) (p k : ℕ) (G : SimpleGraph V) (a : Bool → V) (f : P.Vert p → V)
    (w : P.Edge p → ℕ → V) : Prop extends Sites P p G a f where
  path : ∀ d, Line G k (w d)
  src : ∀ d, w d 0 = f (P.src d)
  dst : ∀ d, w d k = f (P.dst d)
  na : ∀ d i, 0 < i → i < k → ∀ b, w d i ≠ a b
  nf : ∀ d i, 0 < i → i < k → ∀ x, w d i ≠ f x
  nd : ∀ d e i j, 0 < i → i < k → 0 < j → j < k → w d i = w e j → d = e

namespace Drawing
open Stretch

variable {P : Tile} {p l : ℕ} {G : SimpleGraph V} {a : Bool → V} {f : P.Vert p → V}
    {w : P.Edge p → ℕ → V}

lemma path_inj (h : Drawing P p (l+1) G a f w) {e e' : P.E} {i i' : Fin l} {j j' : Fin p}
    (he : w (e,j) (i.val+1) = w (e',j') (i'.val+1)) :
    (Sum.inr ((Sum.inr (e,i) : FreeV P l),j) : (P.stretch l).Vert p) =
      Sum.inr (.inr (e',i'),j') := by
  have de := h.nd (e,j) (e',j') _ _ (Nat.succ_pos i.val) (Nat.succ_lt_succ i.isLt)
    (Nat.succ_pos i'.val) (Nat.succ_lt_succ i'.isLt) he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj de
  have hi : i = i' := Fin.ext (Nat.succ.inj ((h.path (e,j)).inj _ _
    (Nat.succ_le_succ i.isLt.le) (Nat.succ_le_succ i'.isLt.le) he))
  rw [hi]

def place (P : Tile) (p l : ℕ) (a : Bool → V) (f : P.Vert p → V) (w : P.Edge p → ℕ → V) :
    (P.stretch l).Vert p → V
  | .inl (.inl r) => f (.inl r)
  | .inl (.inr b) => a b.val
  | .inr (.inl z,j) => f (.inr (z,j))
  | .inr (.inr (e,i),j) => w (e,j) (i.val+1)

lemma place_inj (h : Drawing P p (l+1) G a f w) : Injective (place P p l a f w) := by
  have hn (e : P.E) (j : Fin p) (i : Fin l) :=
    h.nf (e,j) _ (Nat.succ_pos i.val) (Nat.succ_lt_succ i.isLt)
  have ha (e : P.E) (j : Fin p) (i : Fin l) :=
    h.na (e,j) _ (Nat.succ_pos i.val) (Nat.succ_lt_succ i.isLt)
  rintro ((r|b)|⟨z|⟨e,i⟩,j⟩) ((r'|b')|⟨z'|⟨e',i'⟩,j'⟩) he <;>
    simp only [place] at he
  · exact congrArg (fun r => Sum.inl (Sum.inl r)) (Sum.inl.inj (h.finj he))
  · exact (h.sep _ _ he.symm).elim
  · cases h.finj he
  · exact (hn _ _ _ _ he.symm).elim
  · exact (h.sep _ _ he).elim
  · exact congrArg (fun b => Sum.inl (Sum.inr b)) (Subtype.ext (h.ainj he))
  · exact (h.sep _ _ he).elim
  · exact (ha _ _ _ _ he.symm).elim
  · cases h.finj he
  · exact (h.sep _ _ he.symm).elim
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (h.finj he))
    rfl
  · exact (hn _ _ _ _ he.symm).elim
  · exact (hn _ _ _ _ he).elim
  · exact (ha _ _ _ _ he).elim
  · exact (hn _ _ _ _ he).elim
  · exact h.path_inj he

lemma place_old (j : Fin p) (x : P.R ⊕ P.F) :
    place P p l a f w ((P.stretch l).inc j (old P l x)) = f (P.inc j x) := by
  cases x <;> rfl

lemma place_port (h : Drawing P p (l+1) G a f w) (j : Fin p) (e : P.E) (i : ℕ) (hi : i ≤ l+1) :
    place P p l a f w ((P.stretch l).inc j (port P l e i)) = w (e,j) i := by
  by_cases hz : i = 0
  · subst i; rw [pzero, place_old]; exact (h.src (e,j)).symm
  by_cases he : i = l+1
  · subst i; rw [plast, place_old]; exact (h.dst (e,j)).symm
  rw [inside _ _ _ _ (by omega) (by omega)]
  change w (e,j) (i-1+1) = _
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]

/-- A drawing gives an injective copy of the stretched power. -/
theorem occurs (h : Drawing P p (l+1) G a f w) : (P.stretch l).Occurs p G := by
  refine ⟨_,h.place_inj,?_⟩
  rintro ⟨⟨e,i⟩|z,j⟩
  · change G.Adj (place P p l a f w ((P.stretch l).inc j (port P l e i.val)))
      (place P p l a f w ((P.stretch l).inc j (port P l e (i.val+1))))
    rw [h.place_port _ _ _ i.isLt.le,h.place_port _ _ _ (by omega)]
    exact (h.path (e,j)).edge _ i.isLt
  · exact h.join (.inr (z,j))

end Drawing
end
end Erdos571
