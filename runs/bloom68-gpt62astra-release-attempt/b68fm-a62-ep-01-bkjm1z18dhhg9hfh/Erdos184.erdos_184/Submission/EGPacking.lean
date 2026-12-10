import Submission.EGLocal

/-! Numerical interfaces for collecting paths into simultaneously closable batches. -/
namespace EG

/-- Paths selected from a part of the graph before routing; all estimates refer
 to the ambient vertex count. -/
structure Jobs (V : Finset ℕ) (E : Edges) (P W : Finset ℕ) (q : ℕ) where
  bs : Batches
  ok : ∀ ls ∈ bs, BatchOK P W ls
  sub : jobEdges bs ≤ E.val
  batches : bs.length ≤ 100000 * W.card
  total : bs.flatten.length ≤ V.card^2 / q^24
  width : ∀ ls ∈ bs, ls.length ≤ V.card / q^8
  load : ∀ x, (jobEnds bs).count x ≤ V.card / (1000*q)

/-- An available reservoir for connecting the ends of selected paths. -/
def Router (V : Finset ℕ) (E : Edges) (P W : Finset ℕ) (q : ℕ) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ (F : Edges) (Z : Finset ℕ),
    F.card ≤ V.card^2 / q^4 → Z.card ≤ V.card / (10*q) →
    (neigh F x P).card ≤ V.card / (100*q) → (neigh F y P).card ≤ V.card / (100*q) →
    ∃ m : List ℕ, m ≠ [] ∧ m.Nodup ∧ (∀ z ∈ m, z ∈ P \ Z) ∧ m.length ≤ 20*q^2 ∧
      ∀ e ∈ chainEdges (x :: (m ++ [y])), e ∈ E \ F

/-- After packing short exterior excursions, the remaining exterior graph is
 disconnected into regions of total weight at most the number of nonterminals. -/
structure Outside (V : Finset ℕ) (E : Edges) (P W : Finset ℕ) (q : ℕ) extends Jobs V E P W q where
  mark : Finset ℕ
  mark_sub : mark ⊆ V
  small : 100 * mark.card ≤ W.card
  kids : List (Finset ℕ)
  kids_sub : ∀ S ∈ kids, S ⊆ V
  loss : (kids.map weight).sum ≤ V.card - W.card
  covers : ∀ x y, s(x,y) ∈ E → s(x,y) ∈ jobEdges bs ∨ x ∈ mark ∨ y ∈ mark ∨ ∃ S ∈ kids, x ∈ S ∧ y ∈ S

end EG
