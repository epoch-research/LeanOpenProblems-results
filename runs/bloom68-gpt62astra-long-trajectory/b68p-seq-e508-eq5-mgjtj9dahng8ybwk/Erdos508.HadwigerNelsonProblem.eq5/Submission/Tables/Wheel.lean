import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

/-! # Two fresh tables at a fourfold switch

`P` contains the actual limiting incidences; table entries and word slots are
whole lists, not selections of one name. All additions of directions take
place in `Fin 6`. There is no constraint between two exceptional feet.
-/

namespace Erdos508.Tables

abbrev Mask := Finset (Fin 5)
abbrev Word := Fin 6 → Mask
abbrev Feet := Fin 7 → Mask
abbrev Fresh := Fin 2 → Fin 7 → Word

/-- A limiting incidence on the wheel, specifying the source row, offset,
and destination row. `hub` goes *from* row 6, `back` goes *to* row 6. -/
inductive Return where
  | hub (i : Fin 6) | back (i : Fin 6) | next (i : Fin 6) | prev (i : Fin 6)
  deriving Inhabited, DecidableEq, Lean.ToExpr

def Return.row : Return → Fin 7
  | .hub _ => 6
  | .back i | .next i | .prev i => i.castSucc

def Return.col : Return → Fin 6
  | .hub i => i
  | .back i => i+3
  | .next i => i+2
  | .prev i => i+4

def Return.dest : Return → Fin 7
  | .hub i => i.castSucc
  | .back _ => 6
  | .next i => (i+1).castSucc
  | .prev i => (i+5).castSucc

/-- The weak (singleton-only) unit-bar exclusion. -/
def Pin (S T : Mask) : Prop := Disjoint S T ∨ (2 ≤ S.card ∧ 2 ≤ T.card)

def Cone (S A B : Mask) : Prop := 3 ≤ S.card → 2 ≤ (S \ (A ∪ B)).card

/-- The finite geometric hypotheses. In particular, the second half of
`arrive` tests *both* outgoing tables against the arriving list. Cluster
inclusions for the distinguished words follow from `last₀`, `last₁` and
`arrive` applied to `.hub i`. -/
structure Rules (T : Mask) (W D : Word) (P : Feet) (B : Fresh) : Prop where
  four : T.card = 4
  center : P 6 = T
  fixedSize : ∀ i, 1 ≤ (P i).card ∧ (P i).card ≤ 4
  last₀ : B 0 6 = W
  last₁ : B 1 6 = D
  small : ∀ a i k, 1 ≤ (B a i k).card ∧ (B a i k).card ≤ 2
  pin : ∀ a i k, Pin (B a i k) (P i)
  row : ∀ a i k, Disjoint (B a i k) (B a i (k+1))
  rim : ∀ a (i : Fin 6) k, Disjoint (B a i.castSucc k) (B a (i+1).castSucc k)
  spoke : ∀ a (i : Fin 6) k, Disjoint (B a i.castSucc k) (B a 6 k)
  cone : ∀ a i k, Cone (P i) (B a i k) (B a i (k+3))
  arrive : ∀ a (r : Return), B a r.row r.col ⊆ P r.dest ∧
    ∀ b l, (B b r.dest l \ B a r.row r.col).Nonempty

/-- At a coincidence the two cluster entries only have to be *contained*
in the actual foot list. -/
theorem Rules.cluster {T W D P B} (h : Rules T W D P B) (i : Fin 6) : W i ∪ D i ⊆ P i.castSucc := by
  apply Finset.union_subset
  · rw [← h.last₀]; exact (h.arrive 0 (.hub i)).1
  · rw [← h.last₁]; exact (h.arrive 1 (.hub i)).1

/-- Each opposite pair is unordered: the three tests of `check.py` suffice
to fill the six-directed `cone` field of `Rules` at a row. -/
theorem cone_of_first_three (S : Mask) (R : Word)
    (h : ∀ k : Fin 6, k.val < 3 → Cone S (R k) (R (k+3))) :
    ∀ k, Cone S (R k) (R (k+3)) := by
  intro k; by_cases hk : k.val < 3
  · exact h k hk
  · have hl : (k+3).val < 3 := by change (k.val+3)%6 < 3; omega
    have heq : k+3+3 = k := (show ∀ i : Fin 6, i+3+3 = i by decide) k
    simpa only [heq, Cone, Finset.union_comm (R (k+3))] using h (k+3) hl

/-- The exterior bit toggles at every sixth-turn. -/
def Alternates (e : Fin 5) (W : Word) : Prop := ∀ k, e ∈ W (k+1) ↔ e ∉ W k

/-- Words have complementary exterior bits at every slot. -/
def Opposite (e : Fin 5) (W D : Word) : Prop := ∀ k, e ∈ D k ↔ e ∉ W k

/-- Exactly the three slots of one parity avoid the exterior name, and they
all carry the same two-element list. The starting slot is not prescribed. -/
def Repeated (e : Fin 5) (W : Word) : Prop :=
  ∃ k : Fin 6, e ∉ W k ∧ (W k).card = 2 ∧ W (k+2) = W k ∧ W (k+4) = W k ∧ Alternates e W

end Erdos508.Tables
