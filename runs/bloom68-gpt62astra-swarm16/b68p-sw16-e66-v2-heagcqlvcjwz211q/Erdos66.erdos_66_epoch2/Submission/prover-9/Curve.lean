import FormalConjecturesUtil

/-! # Finite-field sum counts for scaled parabola graphs -/

namespace Erdos66.Aux

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The ordered sum count of the graphs `y=x²/a` and `y=x²/b` at `(u,v)`,
viewing each representation as specified by its first abscissa. -/
def curveCount (a b u v : F) : ℕ :=
  (univ.filter (fun x : F ↦ x ^ 2 / a + (u-x) ^ 2 / b = v)).card

theorem curveCount_eq (hF : ringChar F ≠ 2) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a + b ≠ 0) (u v : F) :
    (curveCount a b u v : ℤ) =
      1 + (quadraticChar F a * quadraticChar F b) * quadraticChar F ((a+b)*v - u^2) := by
  let d := a * b * ((a+b)*v - u^2)
  have eqn (x : F) : x ^ 2 / a + (u - x) ^ 2 / b = v ↔ ((a+b) * x - a*u) ^ 2 = d := by
    have ident : ((a+b)*x-a*u)^2 - d = (a*b*(a+b)) * (x^2 / a + (u-x)^2 / b - v) := by
      dsimp [d]
      field_simp
      ring
    rw [←sub_eq_zero (a := (_+_ : F)) (b := v), ←sub_eq_zero (a := (_^2 : F)) (b := d), ident]
    simp [ha,hb,hab]
  have cardEq : curveCount a b u v = {x : F | x^2 = d}.toFinset.card := by
    apply card_equiv ((Equiv.mulLeft₀ (a+b) hab).trans (Equiv.subRight (a*u)))
    intro x
    simpa [curveCount] using eqn x
  rw [cardEq, quadraticChar_card_sqrts hF d]
  simp only [d, map_mul]
  ring

/-- Sum of signed label pairs with given label sum. -/
noncomputable def signedCoeff (s t : Finset F) (k : F) : ℤ :=
  ∑ p ∈ s ×ˢ t with p.1+p.2 = k, quadraticChar F p.1 * quadraticChar F p.2

/-- The representation count of two labelled unions of curves is uniformly
controlled by a signed label convolution (counting with graph multiplicity). -/
theorem curve_family_bound (hF : ringChar F ≠ 2) (s t : Finset F)
    (hs : 0 ∉ s) (ht : 0 ∉ t) (hst : ∀ a ∈ s, ∀ b ∈ t, a+b ≠ 0) (u v : F) :
    |(∑ p ∈ s ×ˢ t, (curveCount p.1 p.2 u v : ℤ)) - s.card * t.card|
      ≤ ∑ k : F, |signedCoeff s t k| := by
  let d (k : F) := quadraticChar F (k*v-u^2)
  let e (p : F × F) := quadraticChar F p.1 * quadraticChar F p.2
  let h (p : F × F) := p.1+p.2
  have hsum : (∑ p ∈ s ×ˢ t, (curveCount p.1 p.2 u v : ℤ))
       = ∑ p ∈ s ×ˢ t, (1 + e p * d (h p)) := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    apply curveCount_eq hF _ _ (hst _ ha _ hb)
    · rintro he
      exact hs (he ▸ ha)
    · rintro he
      exact ht (he ▸ hb)
  rw [hsum, sum_add_distrib]
  simp only [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, mul_one, add_sub_cancel_left]
  rw [← sum_fiberwise (s ×ˢ t) h (fun p ↦ e p * d (h p))]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k hk ↦ ?_))
  have eqterm : (∑ p ∈ s ×ˢ t with h p = k, e p * d (h p)) = signedCoeff s t k * d k := by
    rw [signedCoeff, sum_mul]
    exact sum_congr rfl (fun _ hp ↦ by dsimp only [h,e]; rw [(mem_filter.mp hp).2])
  rw [eqterm, abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rcases eq_or_ne (k*v-u^2) 0 with hh | hh
  · simp [d,hh]
  · change |quadraticChar F (k*v-u^2)| ≤ 1
    rcases quadraticChar_dichotomy hh with hh'|hh' <;> rw [hh'] <;> norm_num

end Erdos66.Aux
