import FormalConjecturesUtil
import Submission.BasicReductions

/-!
# Unconditional Divisor Submultiplicativity and Low-Divisor Product Bound

Proves `τ(a * b) ≤ τ(a) * τ(b)` unconditionally for all `a, b : ℕ` and deduces the product set
lower bound `A.card ^ 2 ≤ (A * A).card * D ^ 2` whenever all `a ∈ A` satisfy `τ(a) ≤ D`.
-/

open scoped Pointwise

namespace Erdos52

/-- Unconditional submultiplicativity of the divisor count function `τ(a * b) ≤ τ(a) * τ(b)`
via the explicit injection `d ↦ (gcd(d, a), d / gcd(d, a))`. -/
theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  let f : ℕ → ℕ × ℕ := fun d => (Nat.gcd d a, d / Nat.gcd d a)
  have h_sub : (a * b).divisors.image f ⊆ a.divisors ×ˢ b.divisors := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
    rw [Nat.mem_divisors] at hd
    rcases hd with ⟨hd_dvd, hab_ne⟩
    have ha_ne : a ≠ 0 := left_ne_zero_of_mul hab_ne
    have hb_ne : b ≠ 0 := right_ne_zero_of_mul hab_ne
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨⟨Nat.gcd_dvd_right d a, ha_ne⟩, ⟨?_, hb_ne⟩⟩
    have hd_gcd : d ∣ Nat.gcd d a * b := by
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (dvd_mul_right d b) hd_dvd
    have h_pos : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha_ne)
    exact (Nat.mul_dvd_mul_iff_left h_pos).mp
      (by rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)])
  have h_inj : Set.InjOn f ((a * b).divisors : Set ℕ) := by
    intro d1 _ d2 _ h12
    have h1 : (f d1).1 * (f d1).2 = d1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 a)
    have h2 : (f d2).1 * (f d2).2 = d2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d2 a)
    rw [← h1, ← h2, h12]
  calc
    (a * b).divisors.card = ((a * b).divisors.image f).card :=
      (Finset.card_image_of_injOn h_inj).symm
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_le_card h_sub
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

/-- For any finite set `A : Finset ℕ` of positive integers where every element has at most `D`
divisors, every product `z ∈ A * A` has at most `D^2` representations in `A ×ˢ A`. -/
lemma mul_fiber_le_of_divisors_le (A : Finset ℕ) (D : ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hD : ∀ a ∈ A, a.divisors.card ≤ D) :
    ∀ z ∈ A * A, ((A ×ˢ A).filter (fun p => p.1 * p.2 = z)).card ≤ D * D := by
  intro z hz
  rcases Finset.mem_mul.mp hz with ⟨a, ha, b, hb, rfl⟩
  have ha_pos : 0 < a := hpos a ha
  have hb_pos : 0 < b := hpos b hb
  have hab_ne : a * b ≠ 0 := Nat.mul_ne_zero ha_pos.ne' hb_pos.ne'
  have h_sub : ((A ×ˢ A).filter (fun p => p.1 * p.2 = a * b)).image Prod.fst ⊆
      (a * b).divisors := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨x1, x2⟩, hx_mem, rfl⟩
    have hx_eq : x1 * x2 = a * b := (Finset.mem_filter.mp hx_mem).2
    rw [Nat.mem_divisors]
    exact ⟨⟨x2, hx_eq.symm⟩, hab_ne⟩
  have h_inj : Set.InjOn Prod.fst (((A ×ˢ A).filter (fun p => p.1 * p.2 = a * b)) : Set (ℕ × ℕ)) := by
    intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 h_fst
    dsimp at h_fst
    subst h_fst
    have heq1 : x1 * y1 = a * b := (Finset.mem_filter.mp h1).2
    have heq2 : x1 * y2 = a * b := (Finset.mem_filter.mp h2).2
    have hx1_pos : 0 < x1 := hpos x1 (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
    have hy : y1 = y2 := Nat.eq_of_mul_eq_mul_left hx1_pos (heq1.trans heq2.symm)
    subst hy
    rfl
  calc
    ((A ×ˢ A).filter (fun p => p.1 * p.2 = a * b)).card
      = (((A ×ˢ A).filter (fun p => p.1 * p.2 = a * b)).image Prod.fst).card :=
        (Finset.card_image_of_injOn h_inj).symm
    _ ≤ (a * b).divisors.card := Finset.card_le_card h_sub
    _ ≤ a.divisors.card * b.divisors.card := card_divisors_mul_le a b
    _ ≤ D * D := Nat.mul_le_mul (hD a ha) (hD b hb)

/-- The unconditional low-divisor product set theorem: if all `a ∈ A` are positive and have
`τ(a) ≤ D`, then `A.card ^ 2 ≤ (A * A).card * D ^ 2`. -/
theorem card_sq_le_card_mul_mul_divisors_sq (A : Finset ℕ) (D : ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hD : ∀ a ∈ A, a.divisors.card ≤ D) :
    A.card * A.card ≤ (A * A).card * (D * D) :=
  card_mul_le_card_mul_of_fiber_le A A (D * D) (mul_fiber_le_of_divisors_le A D hpos hD)

end Erdos52
