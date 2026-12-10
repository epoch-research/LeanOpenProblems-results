import FormalConjecturesUtil

/-! Finite layouts for the spaced-port planting lemma. Odd ports form groups;
within each group all ports meet an old shared line. -/
namespace E713.Ports
open Finset Fintype
open scoped Classical

/-- `Y`=even ports, `X`=odd ports, `A`=old line groups, `E`=links.
An even position is tested at most once in each old line group. -/
structure Layout (Y X A E : Type*) where
  group : X → A
  odd : E → X
  even : E → Y
  separated : ∀ i j, group (odd i) = group (odd j) → even i = even j → i = j

inductive Label (Y X A E : Type*) (k : ℕ) where
  | even (i : Y)
  | odd (i : X)
  | line (i : A)
  | wit (i : E) (j : Fin k)
  deriving DecidableEq, Fintype

/-- An injective placement in a point-line relation on ordinary ambient labels `V`. -/
structure Placement {Y X A E : Type*} (T : Layout Y X A E) (k : ℕ) {V : Type*} (R : V → V → Prop) where
  label : Label Y X A E k ↪ V
  line_inc : ∀ x, R (label (.odd x)) (label (.line (T.group x)))
  even_inc : ∀ e j, R (label (.even (T.even e))) (label (.wit e j))
  odd_inc : ∀ e j, R (label (.odd (T.odd e))) (label (.wit e j))

noncomputable def lineNbr {V : Type*} [Fintype V] (R : V → V → Prop) (x : V) : Finset V := univ.filter (R x)
noncomputable def pointNbr {V : Type*} [Fintype V] (R : V → V → Prop) (l : V) : Finset V := univ.filter (R · l)
noncomputable def joint {V : Type*} [Fintype V] (R : V → V → Prop) (x y : V) : Finset V := lineNbr R x ∩ lineNbr R y
noncomputable def cdeg {V : Type*} [Fintype V] (R : V → V → Prop) (x y : V) : ℕ := (joint R x y).card
noncomputable def wedgeMass {V : Type*} [Fintype V] (R : V → V → Prop) (k : ℕ) : ℕ :=
  ∑ x : V, ∑ y : V, if x ≠ y ∧ k ≤ cdeg R x y then cdeg R x y else 0

@[simp] lemma mem_lineNbr {V : Type*} [Fintype V] {R : V → V → Prop} {x l : V} :
    l ∈ lineNbr R x ↔ R x l := mem_filter_univ _
@[simp] lemma mem_pointNbr {V : Type*} [Fintype V] {R : V → V → Prop} {x l : V} :
    x ∈ pointNbr R l ↔ R x l := mem_filter_univ _
@[simp] lemma mem_joint {V : Type*} [Fintype V] {R : V → V → Prop} {x y l : V} :
    l ∈ joint R x y ↔ R x l ∧ R y l := by simp [joint]

end E713.Ports
