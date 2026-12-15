import Submission.BruckRyser
import Submission.Partial

/-! Nonvacuous split-form controls and projective-plane consequences. -/
open Matrix Module LinearMap Configuration
namespace LocalRecursion

section SplitControl
variable (p : ℕ) [Fact p.Prime]

/-- A split hyperbolic plane over the p-adic integers. -/
noncomputable def hyperbolic : Matrix (Fin 2) (Fin 2) ℤ_[p] := !![0, 1; 1, 0]

/-- Multiplying one hyperbolic basis vector by q is a q-similitude. -/
noncomputable def hyperbolicScale (q : ℤ_[p]) : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  !![q, 0; 0, 1]

lemma hyperbolic_unimodular : IsUnit (hyperbolic p).det := by
  rw [Matrix.det_fin_two]
  simp [hyperbolic]

lemma hyperbolic_similitude (q : ℤ_[p]) :
    (hyperbolicScale p q)ᵀ * hyperbolic p * hyperbolicScale p q = q • hyperbolic p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hyperbolic, hyperbolicScale, Matrix.mul_apply, Fin.sum_univ_two]

/-- For every prime, including 2, and every odd exponent, a genuine
unimodular split-form example satisfies the general theorem's hypotheses. -/
theorem split_control (k : ℕ) :
    ∃ W : Submodule (ZMod p) (Fin 2 → ZMod p),
      Module.finrank (ZMod p) W = 1 ∧
      ∀ x ∈ W, ∀ y ∈ W,
        Matrix.toBilin' ((hyperbolic p).map PadicInt.toZMod) x y = 0 := by
  let q : ℤ_[p] := (p : ℤ_[p]) ^ (2 * k + 1)
  have hq : q ≠ 0 := by
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hv : q.valuation = 2 * k + 1 := by
    simp [q, PadicInt.valuation_pow]
  apply exists_isotropic_half_of_odd_similitude p 1 k (by simp) q hq hv
    (hyperbolic p) (hyperbolicScale p q) (hyperbolic_unimodular p)
  exact hyperbolic_similitude p q
end SplitControl

/-- The nonsplit identity form in rank two admits no odd-valuation
similitude when p is 3 modulo 4. This illustrates the general theorem for a
Gram matrix different from the projective-plane zero-sum form. -/
theorem no_odd_identity_two (p k : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (n : ℤ_[p]) (hn : n ≠ 0) (hv : n.valuation = 2 * k + 1)
    (B : Matrix (Fin 2) (Fin 2) ℤ_[p])
    (hB : Bᵀ * (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) * B = n • 1) : False := by
  classical
  have hu : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℤ_[p]).det) := by simp
  obtain ⟨W, hW, hi⟩ := exists_isotropic_half_of_odd_similitude p 1 k (by simp) n hn hv
    (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) B hu hB
  let b : Basis (Fin 1) (ZMod p) W := Module.finBasisOfFinrankEq (ZMod p) W hW
  let x : Fin 2 → ZMod p := b 0
  have hx : x ≠ 0 := by
    intro h
    exact b.ne_zero 0 (Subtype.ext h)
  have hxW : x ∈ W := (b 0).property
  have he := hi x hxW x hxW
  have he' : x 0 * x 0 + x 1 * x 1 = 0 := by
    simpa [Matrix.toBilin'_apply, Fin.sum_univ_two, Matrix.one_apply] using he
  by_cases h0 : x 0 = 0
  · have h1sq : x 1 * x 1 = 0 := by simpa [h0] using he'
    have h1 : x 1 = 0 := mul_self_eq_zero.mp h1sq
    apply hx
    funext i
    fin_cases i <;> simp_all
  · have hneg : x 0 ^ 2 = -(x 1 ^ 2) := by
      simpa only [pow_two] using (eq_neg_of_add_eq_zero_left he')
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq h0 hneg) hp4

lemma val_three_two_mul_pow (e : ℕ) : padicValNat 3 (2 * 3 ^ e) = e := by
  let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [padicValNat.mul (by norm_num) (pow_ne_zero _ (by norm_num)),
    padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2), zero_add,
    padicValNat.prime_pow]

lemma valuation_54 : padicValNat 3 54 = 3 := by
  have h := val_three_two_mul_pow 3
  norm_num at h ⊢
  exact h

lemma valuation_486 : padicValNat 3 486 = 5 := by
  have h := val_three_two_mul_pow 5
  norm_num at h ⊢
  exact h

lemma two_mul_three_pow_odd_mod_four (k : ℕ) : (2 * 3 ^ (2 * k + 1)) % 4 = 2 := by
  have h : 3 ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_add, pow_mul]
    norm_num [Nat.mul_mod, Nat.pow_mod]
  simp [Nat.mul_mod, h]

section Plane
variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

/-- Infinitely many concrete orders are excluded, including valuations
1, 3, 5, ... at the prime 3. -/
theorem order_ne_two_mul_three_pow_odd (k : ℕ) :
    ProjectivePlane.order P L ≠ 2 * 3 ^ (2 * k + 1) := by
  intro h
  apply no_plane_odd_valuation (P := P) (L := L) 3 (by norm_num) (by norm_num)
  · rw [h]; exact Or.inr (two_mul_three_pow_odd_mod_four k)
  · rw [h, val_three_two_mul_pow]
    exact ⟨k, by omega⟩

/-- The order 54 is excluded, although its 3-valuation is 3, not 1. -/
theorem order_ne_54 : ProjectivePlane.order P L ≠ 54 := by
  have h := order_ne_two_mul_three_pow_odd (P := P) (L := L) 1
  norm_num at h ⊢
  exact h

/-- The order 486 is excluded, although its 3-valuation is 5, not 1. -/
theorem order_ne_486 : ProjectivePlane.order P L ≠ 486 := by
  have h := order_ne_two_mul_three_pow_odd (P := P) (L := L) 2
  norm_num at h ⊢
  exact h
end Plane

/-- Ten satisfies the Bruck--Ryser arithmetic condition but is not a prime
power. This is not a claim that a plane of order ten exists. -/
theorem ten_passes_bruck_ryser :
    (10 % 4 = 1 ∨ 10 % 4 = 2) ∧ (∃ x y : ℕ, 10 = x ^ 2 + y ^ 2) ∧
      ¬ IsPrimePow 10 := by
  refine ⟨Or.inr (by norm_num), ⟨1, 3, by norm_num⟩, ?_⟩
  decide

/-- The result applies to an actually realizable projective plane of order 5. -/
theorem realized_order_five : ∃ x y : ℕ, 5 = x ^ 2 + y ^ 2 := by
  have hp : IsPrimePow 5 := Nat.Prime.isPrimePow (by norm_num)
  obtain ⟨P, L, mem, fp, fl, pp, hord⟩ := Erdos723Partial.prime_power_realizable 5 hp
  have hmod : pp.order % 4 = 1 ∨ pp.order % 4 = 2 := by rw [hord]; norm_num
  obtain ⟨x, y, h⟩ := sum_two_squares_spec_interface mem fp fl pp hmod
  exact ⟨x, y, hord.symm.trans h⟩

/-- The result also applies at the even positive 3-adic valuation of order 9. -/
theorem realized_order_nine : ∃ x y : ℕ, 9 = x ^ 2 + y ^ 2 := by
  have hp : IsPrimePow 9 := (isPrimePow_nat_iff 9).mpr
    ⟨3, 2, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨P, L, mem, fp, fl, pp, hord⟩ := Erdos723Partial.prime_power_realizable 9 hp
  have hmod : pp.order % 4 = 1 ∨ pp.order % 4 = 2 := by rw [hord]; norm_num
  obtain ⟨x, y, h⟩ := sum_two_squares_spec_interface mem fp fl pp hmod
  exact ⟨x, y, hord.symm.trans h⟩

end LocalRecursion
