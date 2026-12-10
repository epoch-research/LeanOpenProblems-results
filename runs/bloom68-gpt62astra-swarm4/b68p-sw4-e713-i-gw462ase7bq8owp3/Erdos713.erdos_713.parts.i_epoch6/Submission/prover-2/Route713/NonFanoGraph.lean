import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.DeriveFintype

/-!
# The non-Fano quadrangle test, as an ordinary graph

`B` has the seven point labels and eight line labels of a quadrangle with
three opposite-side intersections and **two distinct** diagonal joins. `Inc`
only lists required incidences; copies are not required to be induced.
-/

namespace Route713.NonFano

open SimpleGraph

set_option backward.isDefEq.respectTransparency.types false in
inductive Point where
  | p1 | p2 | p3 | p4 | d1 | d2 | d3
  deriving DecidableEq, Fintype

set_option backward.isDefEq.respectTransparency.types false in
inductive Line where
  | l12 | l13 | l14 | l23 | l24 | l34 | j12 | j13
  deriving DecidableEq, Fintype

abbrev Vertex := Point ⊕ Line

/-- The two opposite sides through `d1` are `l12,l34`, those through `d2`
are `l13,l24`, and those through `d3` are `l14,l23`. -/
def pointsOn : Line → Finset Point
  | .l12 => {.p1, .p2, .d1}
  | .l13 => {.p1, .p3, .d2}
  | .l14 => {.p1, .p4, .d3}
  | .l23 => {.p2, .p3, .d3}
  | .l24 => {.p2, .p4, .d2}
  | .l34 => {.p3, .p4, .d1}
  | .j12 => {.d1, .d2}
  | .j13 => {.d1, .d3}

def Inc (p : Point) (l : Line) : Prop := p ∈ pointsOn l

instance (p : Point) (l : Line) : Decidable (Inc p l) :=
  inferInstanceAs (Decidable (p ∈ pointsOn l))

/-- The ordinary, uncolored incidence graph of this list. -/
def B : SimpleGraph Vertex where
  Adj
    | .inl p, .inr l | .inr l, .inl p => Inc p l
    | _, _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
  loopless := ⟨by rintro (_ | _) h <;> exact h⟩

@[simp] theorem adj_inl_inr (p : Point) (l : Line) :
    B.Adj (.inl p) (.inr l) ↔ Inc p l := Iff.rfl
@[simp] theorem adj_inr_inl (l : Line) (p : Point) :
    B.Adj (.inr l) (.inl p) ↔ Inc p l := Iff.rfl
@[simp] theorem not_adj_inl_inl (p q : Point) : ¬ B.Adj (.inl p) (.inl q) := id
@[simp] theorem not_adj_inr_inr (l m : Line) : ¬ B.Adj (.inr l) (.inr m) := id

instance : DecidableRel B.Adj := by
  rintro (p | l) (q | m) <;> dsimp [B] <;> infer_instance

@[simp] theorem card_vertex : Fintype.card Vertex = 15 := by decide

set_option maxRecDepth 2048 in
@[simp] theorem card_edges : B.edgeFinset.card = 22 := by decide

theorem isBipartite_B : B.IsBipartite := by
  refine ⟨Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1), ?_⟩
  rintro (p | l) (q | m) h <;> first | exact h.elim | exact (by decide : (0 : Fin 2) ≠ 1) | exact (by decide : (1 : Fin 2) ≠ 0)

variable {V : Type*} {G : SimpleGraph V}

/-- To build an ordinary (not necessarily induced) copy, the two lists
must be injective *and disjoint from each other* in the single host type. -/
def mkCopy (P : Point → V) (L : Line → V) (hP : Function.Injective P)
    (hL : Function.Injective L) (hd : ∀ p l, P p ≠ L l)
    (hI : ∀ p l, Inc p l → G.Adj (P p) (L l)) : Copy B G where
  toHom := {
    toFun := Sum.elim P L
    map_rel' := by
      rintro (p | l) (q | m) h
      · exact h.elim
      · exact hI p m h
      · exact (hI q l h).symm
      · exact h.elim }
  injective' := by
    rintro (p | l) (q | m) h
    · exact congrArg Sum.inl (hP h)
    · exact (hd p m h).elim
    · exact (hd q l h.symm).elim
    · exact congrArg Sum.inr (hL h)

/-- Exact containment criterion for uncolored simple graphs. In particular,
extra host incidences/edges do not obstruct a copy. -/
theorem isContained_iff : B ⊑ G ↔
    ∃ (P : Point → V) (L : Line → V), Function.Injective P ∧ Function.Injective L ∧
      (∀ p l, P p ≠ L l) ∧ (∀ p l, Inc p l → G.Adj (P p) (L l)) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨fun p => f (.inl p), fun l => f (.inr l),
      fun _ _ h => Sum.inl.inj (f.injective h), fun _ _ h => Sum.inr.inj (f.injective h),
      fun p l h => Sum.inl_ne_inr (f.injective h), fun p l h => ?_⟩
    exact f.toHom.map_rel' ((adj_inl_inr p l).2 h)
  · rintro ⟨P, L, hP, hL, hd, hI⟩
    exact ⟨mkCopy P L hP hL hd hI⟩

/-- Useful in a one-sorted host: independence of all seven point images
rules out all point/line collisions, since each listed line is used. -/
theorem isContained_of_independent (P : Point → V) (L : Line → V)
    (hP : Function.Injective P) (hL : Function.Injective L)
    (hind : ∀ p q, ¬ G.Adj (P p) (P q))
    (hI : ∀ p l, Inc p l → G.Adj (P p) (L l)) : B ⊑ G := by
  apply isContained_iff.mpr
  refine ⟨P, L, hP, hL, ?_, hI⟩
  intro p l h
  obtain ⟨q, hq⟩ := (by decide : ∀ m : Line, ∃ q : Point, Inc q m) l
  exact hind q p (h ▸ hI q l hq)

end Route713.NonFano
