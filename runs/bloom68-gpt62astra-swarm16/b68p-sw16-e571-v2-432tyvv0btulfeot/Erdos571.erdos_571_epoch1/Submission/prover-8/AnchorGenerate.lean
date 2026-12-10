import FormalConjecturesUtil

/-! # Rational exponents from anchored subdivisions

The step on the excess exponent is `β ↦ 1/(k+1-β)` for each natural `k≥1`.
For a target `p/q` between zero and one we choose `k = (q-1)/p` and recurse on
`((k+1)*p-q)/p`. This also handles unit fractions (the new numerator is zero).
-/

namespace Erdos571.Anchor

theorem generate {P : ℚ → Prop} (h0 : P 0)
    (hstep : ∀ k : ℕ, 1 ≤ k → ∀ β : ℚ, 0 ≤ β → β < 1 → P β → P (1 / ((k : ℚ) + 1 - β)))
    (γ : ℚ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : P γ := by
  have gen (p q : ℕ) (hpq : p < q) : P ((p : ℚ) / q) := by
    induction p using Nat.strong_induction_on generalizing q with
    | h p ih =>
      by_cases hp0 : p = 0
      · simpa [hp0] using h0
      have hp : 0 < p := Nat.pos_of_ne_zero hp0
      let k := (q - 1) / p
      let a := (k + 1) * p - q
      have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hp).2 (by simpa using (show p ≤ q-1 by omega))
      have hprod : k * p ≤ q-1 := Nat.div_mul_le_self _ _
      have hbig : q ≤ (k+1)*p := by
        have hh := Nat.mod_lt (q-1) hp
        have hd : k*p + (q-1)%p = q-1 := Nat.div_add_mod' ..
        rw [Nat.add_mul, one_mul]; omega
      have ha : a < p := by dsimp [a]; rw [Nat.add_mul, one_mul]; omega
      have he : a + q = (k+1)*p := Nat.sub_add_cancel hbig
      have hrat : (a:ℚ) + q = (k+1)*p := by exact_mod_cast he
      have hsp : (0 : ℚ) < p := by exact_mod_cast hp
      have hsq : (0 : ℚ) < q := by exact_mod_cast (lt_trans hp hpq)
      have hal : (a:ℚ)/p < 1 := (div_lt_one hsp).2 (by exact_mod_cast ha)
      have H := hstep k hk ((a:ℚ)/p) (by positivity) hal (ih a ha p ha)
      have hid : 1 / ((k:ℚ)+1 - (a:ℚ)/p) = (p:ℚ)/q := by
        have hd : (k:ℚ)+1-(a:ℚ)/p = q/p := by
          field_simp; linarith
        rw [hd]; field_simp
      rwa [hid] at H
  have hγn := (Rat.num_nonneg.mpr hγ₀)
  let a := γ.num.toNat
  have hn : (a : ℚ) = γ.num := by exact_mod_cast Int.toNat_of_nonneg hγn
  have he : (a:ℚ) / γ.den = γ := by rw [hn, Rat.num_div_den]
  have hden : (0:ℚ) < γ.den := by exact_mod_cast γ.den_pos
  have ha : a < γ.den := by exact_mod_cast (div_lt_one hden).mp (he ▸ hγ₁)
  simpa only [he] using gen a γ.den ha

/-- Count identity in the `k=ℓ+1` indexing convention: each edge contributes `ℓ`
new nonroot vertices, `ℓ+1` new edges, and every old nonroot contributes a spoke. -/
theorem excess_subdivision_eq (a b ℓ : ℕ) (hb : 0 < b) :
    1 - ((a : ℚ) + ℓ * b) / ((ℓ + 1) * (b:ℚ) + a) =
      1 / (((ℓ : ℚ)+1)+1 - (1 - (a:ℚ)/b)) := by
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  have hden : (0:ℚ) < ((ℓ:ℚ)+1) * b + a := by positivity
  have hr : (ℓ:ℚ)+1+1 - (1 - (a:ℚ)/b) = (((ℓ:ℚ)+1)*b+a)/b := by field_simp; ring
  rw [hr]
  field_simp
  ring

end Erdos571.Anchor
