import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-!
# Interface for the two-sorted chart order test

In `Shadow713.Pencil`, `I : P → L → Prop` is the actual incidence relation,
`dual I` its transpose. `badMass I` counts `1+codeg` on **ordered distinct**
bad pairs. The ordered quartet is a function `Corner → P` (row bit first).
`failures I` counts quartets with no incident Fano diagram. A proper Fano
quartet in the usual unique-join/meet sense gives such a diagram by forgetting
uniqueness. In particular **no** bound on ambiguities conditional on a chosen
frame or a successful diagonal test is an input.

The final interface is `Submission.ShadowPencil`, `chart_order_window`: with
both sorts of size near `k²`, both degrees at most `(1+δ)k`, both bad masses
at most `δ k⁴`, and failures at most `δ k⁸`, a power of two lies in
`[0.88 k, 1.08 k]` for a fixed absolute `δ > 0` and sufficiently large `k`.
-/

namespace Shadow713.Pencil

inductive Axis | row | col | symb deriving DecidableEq

instance : Fintype Axis where
  elems := {.row, .col, .symb}
  complete x := by cases x <;> decide

open Finset
open scoped Classical
noncomputable section

variable {P L : Type*}

def dual (I : P → L → Prop) (l : L) (p : P) : Prop := I p l

@[simp] theorem dual_dual (I : P → L → Prop) : dual (dual I) = I := rfl

def neigh (I : P → L → Prop) [Fintype L] (p : P) : Finset L := univ.filter (I p)

@[simp] theorem mem_neigh {I : P → L → Prop} [Fintype L] {p : P} {l : L} :
    l ∈ neigh I p ↔ I p l := by simp [neigh]

def degree (I : P → L → Prop) [Fintype L] (p : P) := (neigh I p).card

def common (I : P → L → Prop) [Fintype L] (p q : P) : Finset L :=
  univ.filter fun l ↦ I p l ∧ I q l

@[simp] theorem mem_common {I : P → L → Prop} [Fintype L] {p q : P} {l : L} :
    l ∈ common I p q ↔ I p l ∧ I q l := by simp [common]

def codeg (I : P → L → Prop) [Fintype L] (p q : P) := (common I p q).card

@[simp] theorem codeg_self (I : P → L → Prop) [Fintype L] (p : P) : codeg I p p = degree I p := by
  simp [codeg, degree, common, neigh]

theorem same_common {I : P → L → Prop} [Fintype L] {p q : P} {l m : L} (h : codeg I p q = 1)
    (hl : I p l ∧ I q l) (hm : I p m ∧ I q m) : l = m :=
  Finset.card_le_one.mp h.le _ (mem_common.mpr hl) _ (mem_common.mpr hm)

/-- The input mass, without the diagonal. -/
def badMass (I : P → L → Prop) [Fintype P] [Fintype L] : ℕ :=
  ∑ p : P, ∑ q : P, if p ≠ q ∧ codeg I p q ≠ 1 then 1 + codeg I p q else 0

/-- For counting failures include diagonal pairs as well, and remember a witness. -/
def flagged (I : P → L → Prop) [Fintype L] (p q : P) : Finset L :=
  if codeg I p q = 1 then ∅ else common I p q

abbrev Flag (I : P → L → Prop) [Fintype L] := (p : P) × (q : P) × ↥(flagged I p q)

def flag {I : P → L → Prop} [Fintype L] {p q : P} {l : L} (h : codeg I p q ≠ 1)
    (hp : I p l) (hq : I q l) : Flag I :=
  ⟨p, q, l, by simp [flagged, h, hp, hq]⟩

theorem card_flag_le (I : P → L → Prop) [Fintype P] [Fintype L] {D : ℕ}
    (cap : ∀ p, degree I p ≤ D) : Fintype.card (Flag I) ≤ badMass I + Fintype.card P * D := by
  have bound (p q : P) : (flagged I p q).card ≤
      (if p ≠ q ∧ codeg I p q ≠ 1 then 1 + codeg I p q else 0) + (if p = q then D else 0) := by
    by_cases h : codeg I p q = 1
    · simp [flagged, h]
    · rw [flagged, if_neg h]; change codeg I p q ≤ _
      by_cases he : p = q
      · subst q; simpa using cap p
      · simp [he, h]
  simp only [Flag, Fintype.card_sigma, Fintype.card_coe]
  simpa [sum_add_distrib, badMass] using sum_le_sum (s := univ) (fun p _ ↦
    sum_le_sum (s := univ) (fun q _ ↦ bound p q))


@[simp] theorem card_axis : Fintype.card Axis = 3 := by decide

abbrev Corner := Bool × Bool

@[simp] theorem card_corner : Fintype.card Corner = 4 := rfl

/-- Which of the two parallel sides contains this corner? -/
def slot : Axis → Corner → Bool
  | .row, z => z.1
  | .col, z => z.2
  | .symb, z => z.1.xor z.2

/-- The other corner on the indicated side. -/
def step : Axis → Corner → Corner
  | .row, z => (z.1, !z.2)
  | .col, z => (!z.1, z.2)
  | .symb, z => (!z.1, !z.2)

theorem slot_step : ∀ (d : Axis) (z : Corner), slot d (step d z) = slot d z := by decide

def other : Axis → Axis | .row => .col | .col => .symb | .symb => .row

theorem ne_other : ∀ d, d ≠ other d := by decide

theorem cover_corners : ∀ (d e : Axis), d ≠ e → ∀ z t : Corner,
    t = z ∨ t = step d z ∨ t = step e z ∨ t = step d (step e z) := by decide

/-- Just the incidences in a Fano quartet. For the frame count it is safe to
forget *all* distinctness and uniqueness promises at this interface. -/
structure Diagram (I : P → L → Prop) (q : Corner → P) where
  base : L
  anchor : Axis → P
  side : Axis → Bool → L
  onBase : ∀ d, I (anchor d) base
  anchorOn : ∀ d b, I (anchor d) (side d b)
  cornerOn : ∀ z d, I (q z) (side d (slot d z))

/-- Ordinary proper Fano quartet: six distinct unique side joins, three
unique opposite-side meets, diagonal triple on the unique first-diagonal join.
We need only the weaker `Nonempty (Diagram I q)` part of this condition. -/
def ProperFano (I : P → L → Prop) [Fintype P] [Fintype L] (q : Corner → P) : Prop :=
  ∃ w : Diagram I q, Function.Injective q ∧ Function.Injective (fun b : Axis × Bool ↦ w.side b.1 b.2) ∧
    (∀ z d, codeg I (q z) (q (step d z)) = 1) ∧
    (∀ d, codeg (dual I) (w.side d false) (w.side d true) = 1) ∧
    codeg I (w.anchor .row) (w.anchor .col) = 1

abbrev Presented (I : P → L → Prop) := {q : Corner → P // Nonempty (Diagram I q)}

def witness {I : P → L → Prop} (x : Presented I) : Diagram I x.val := x.property.some

def failures (I : P → L → Prop) [Fintype P] :=
  (univ.filter fun q : Corner → P ↦ ¬ Nonempty (Diagram I q)).card

/-- The stronger failure statistic furnished by the proper-quartet argument. -/
def properFailures (I : P → L → Prop) [Fintype P] [Fintype L] :=
  (univ.filter fun q : Corner → P ↦ ¬ ProperFano I q).card

theorem failures_le_improper (I : P → L → Prop) [Fintype P] [Fintype L] :
    failures I ≤ properFailures I := by
  apply card_le_card; intro q hq
  exact mem_filter.mpr ⟨mem_univ _, fun ⟨w, _⟩ ↦ (mem_filter.mp hq).2 ⟨w⟩⟩

theorem presented_add_failures (I : P → L → Prop) [Fintype P] :
    Fintype.card (Presented I) + failures I = Fintype.card P ^ 4 := by
  simp only [Presented, Fintype.card_subtype, failures, card_filter_add_card_filter_not,
    card_univ, Fintype.card_fun, card_corner]

end
end Shadow713.Pencil
