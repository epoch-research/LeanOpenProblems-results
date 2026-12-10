import Mathlib

/-! # Genuine `m * P * g` parents and collision checks -/

namespace Erdos970.F185

open Finset
open scoped BigOperators

/-- The two axes can change their types from box to box. `gval` can, for
example, be the product map of a dependent tuple of cell choices. -/
structure Box (P G : Type*) where
  m : ℕ
  ps : Finset P
  gs : Finset G
  pval : P → ℕ
  gval : G → ℕ

namespace Box
variable {P G : Type*} (b : Box P G)

def parent (p : P) (g : G) : ℕ := b.m * b.pval p * b.gval g

def leaves : Finset (P × G) := b.ps ×ˢ b.gs

def value (z : P × G) : ℕ := b.parent z.1 z.2

def parents : Finset ℕ := b.leaves.image b.value

/-- Two leaves of the SAME box cannot be different descriptions of one parent. -/
def LeafInjective : Prop := Set.InjOn b.value (b.leaves : Set (P × G))

theorem mem_parents {d : ℕ} : d ∈ b.parents ↔ ∃ p ∈ b.ps, ∃ g ∈ b.gs, b.parent p g = d := by
  constructor
  · intro hd
    rcases mem_image.mp hd with ⟨⟨p,g⟩, h, rfl⟩
    exact ⟨p, (mem_product.mp h).1, g, (mem_product.mp h).2, rfl⟩
  · rintro ⟨p,hp,g,hg,rfl⟩
    exact mem_image.mpr ⟨(p,g), mem_product.mpr ⟨hp,hg⟩, rfl⟩

theorem card_parents (h : b.LeafInjective) : b.parents.card = b.ps.card * b.gs.card :=
  (card_image_of_injOn h).trans (card_product ..)

theorem sum_parents {M : Type*} [AddCommMonoid M] (h : b.LeafInjective) (f : ℕ → M) :
    ∑ d ∈ b.parents, f d = ∑ p ∈ b.ps, ∑ g ∈ b.gs, f (b.parent p g) :=
  (sum_image h).trans (sum_product ..)

/-- A sufficient arithmetic collision check: cancel the fixed nonzero `m`;
a terminal prime cannot divide any lower cofactor. No coprimality with `m`
or primality of the entire cofactor is required. -/
theorem leafInjective_of_prime (hm : 0 < b.m)
    (hp : Set.InjOn b.pval ↑b.ps) (hg : Set.InjOn b.gval ↑b.gs)
    (prime : ∀ p ∈ b.ps, (b.pval p).Prime)
    (avoid : ∀ p ∈ b.ps, ∀ g ∈ b.gs, ¬ b.pval p ∣ b.gval g) : b.LeafInjective := by
  rintro ⟨p,g⟩ h₁ ⟨q,h⟩ h₂ heq
  obtain ⟨hp₁,hg₁⟩ := mem_product.mp h₁
  obtain ⟨hp₂,hg₂⟩ := mem_product.mp h₂
  have mulEq : b.pval p * b.gval g = b.pval q * b.gval h := Nat.eq_of_mul_eq_mul_left hm
    (by simpa only [value, parent, Nat.mul_assoc] using heq)
  have dvd' : b.pval p ∣ b.pval q * b.gval h := mulEq ▸ dvd_mul_right ..
  have hpp := (Nat.prime_dvd_prime_iff_eq (prime p hp₁) (prime q hp₂)).mp
    (((prime p hp₁).dvd_mul.mp dvd').resolve_right (avoid p hp₁ h hg₂))
  have eqp : p = q := hp hp₁ hp₂ hpp
  subst q
  exact Prod.ext rfl (hg hg₁ hg₂ (Nat.eq_of_mul_eq_mul_left (prime p hp₁).pos mulEq))

/-- All inclusive endpoints are allowed; no reciprocal of zero is used. -/
structure Dyadic (X : ℝ) : Prop where
  pos : 0 < X
  leaf : ∀ p ∈ b.ps, ∀ g ∈ b.gs, X ≤ (b.parent p g : ℝ) ∧ (b.parent p g : ℝ) ≤ 2 * X

theorem Dyadic.range {X : ℝ} {b : Box P G} (H : b.Dyadic X) :
    ∀ d ∈ b.parents, X ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2*X := by
  intro d hd
  obtain ⟨p,hp,g,hg,rfl⟩ := b.mem_parents.mp hd
  exact H.leaf p hp g hg

end Box
end Erdos970.F185
