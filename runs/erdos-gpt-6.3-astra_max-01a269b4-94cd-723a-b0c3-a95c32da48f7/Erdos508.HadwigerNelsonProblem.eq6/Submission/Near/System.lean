import Submission.Near.Base

/-! Incidence and parity data in a six-label tricolored triangulation. -/
namespace Near508

noncomputable section
open Finset

abbrev Family := Finset Face
abbrev Chain := V → K

def tally (t : Face → V) (U : Family) (T : V) : K :=
  ∑ y ∈ U, if t y = T then 1 else 0

def cut (a : C) (n : Chain) (T : V) : K := if a ∈ T then n T else 0

/-- The coefficient of `ab` in the mod-2 boundary of a two-chain. -/
def bd (n : Chain) (a b : C) : K :=
  ∑ i : C, if i = a ∨ i = b then 0 else n {a,b,i}

def Circ (T : V) (n : Chain) : Prop :=
  ∀ i j : C, i ≠ j → bd n i j = if i ∉ T ∧ j ∉ T then 1 else 0

/-- A packet collects tricolored faces incident to one monochromatic component. -/
structure Good (t : Face → V) (n : Face → Chain) (a : C) (U : Family) : Prop where
  mem : ∀ x ∈ U, (t x).card = 3 ∧ a ∈ t x
  circ : ∀ x ∈ U, Circ (t x) (n x)
  same : ∀ x ∈ U, ∀ y ∈ U, cut a (n x) = cut a (n y)
  avoid : ∀ x ∈ U, ∀ y ∈ U, n x (t y)ᶜ = 0
  pairs : ∀ b : C, b ≠ a → ∀ h : Chain → K,
    (∑ x ∈ U, if b ∈ t x then h (cut b (n x)) else 0) = 0

structure System (t : Face → V) (D : Face → Family) (n : Face → Chain) (Z : Face → Prop) : Prop where
  circ : ∀ x, Z x → (t x).card = 3 → Circ (t x) (n x)
  self : ∀ x, Z x → (t x).card = 3 → x ∈ D x
  size : ∀ x, Z x → (t x).card = 3 → ∀ y ∈ D x, (t y).card = 3
  meet : ∀ x, Z x → (t x).card = 3 → ∀ y ∈ D x, ∀ z ∈ D x, ¬ Disjoint (t y) (t z)
  count : ∀ x, Z x → (t x).card = 3 → n x = tally t (D x)
  packets : ∀ x, Z x → (t x).card = 3 → ∀ a ∈ t x, ∃ L : Finset Family,
    (∀ U ∈ L, U ⊆ D x ∧ Good t n a U) ∧
    ∀ T : V, a ∈ T → n x T = ∑ U ∈ L, tally t U T

/-- The link graph has degree exactly two at all five vertices when nonzero. -/
def Regular (a : C) (m : Chain) : Prop := ∀ b : C, b ≠ a →
  (univ.filter fun c : C => c ≠ a ∧ c ≠ b ∧ m {a,b,c} ≠ 0).card = 2

def Active (a : C) (m : Chain) : Prop := ∃ b c : C, b ≠ a ∧ c ≠ a ∧ c ≠ b ∧ m {a,b,c} ≠ 0

/-- An enumeration of the six labels. -/
def Six (a b c d e f : C) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
  c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f

theorem Six.enum {a b c d e f : C} (h : Six a b c d e f) :
    (univ : V) = {a,b,c,d,e,f} := by
  symm
  apply eq_univ_of_card
  unfold Six at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := h
  simp_all [card_insert_of_notMem]

theorem Six.all {a b c d e f : C} (h : Six a b c d e f) (z : C) :
    z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = f := by
  have hz := mem_univ z
  rw [h.enum] at hz
  simpa using hz

theorem trPerm (a b c : C) : ({a,b,c} : V) = {b,a,c} := insert_comm ..
theorem trFlip (a b c : C) : ({a,b,c} : V) = {a,c,b} := by rw [pair_comm b c]

theorem tally_hit {t : Face → V} {U : Family} {T : V} (h : tally t U T ≠ 0) :
    ∃ y ∈ U, t y = T := by
  by_contra! he
  exact h (sum_eq_zero fun y hy => if_neg (he y hy))

end
end Near508
