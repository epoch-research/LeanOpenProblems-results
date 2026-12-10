import FormalConjecturesUtil

/-! # Negative continued fraction recursion for the excess exponent -/

namespace Erdos571

/-- Starting from zero and repeatedly applying the anchored length-`k` transform
`x ↦ 1 / (k + 1 - x)`, `k ≥ 1`, gives every rational in `[0,1)`. -/
theorem anchorFraction_induction {P : ℚ → Prop} (zero : P 0)
    (step : ∀ x : ℚ, 0 ≤ x → x < 1 → P x → ∀ k : ℕ, 0 < k → P (1 / (k + 1 - x)))
    (x : ℚ) (hx : 0 ≤ x) (hx' : x < 1) : P x := by
  have hfrac (q : ℕ) : ∀ p : ℕ, p < q → P ((p : ℚ) / q) := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro p hp
      rcases Nat.eq_zero_or_pos p with rfl|hpp
      · simpa using zero
      let k := (q-1)/p
      let s := (q-1)%p + 1
      have hk : 0 < k := Nat.div_pos (by omega) hpp
      have hqs : q = p*k + s := by
        have := Nat.div_add_mod (q-1) p
        dsimp only [k, s]; omega
      have hs : s ≤ p := by
        have := Nat.mod_lt (q-1) hpp; dsimp only [s]; omega
      have hsp : 0 < s := Nat.succ_pos _
      have hy : p-s < p := by omega
      have hyp : (0 : ℚ) < (p:ℚ) := by exact_mod_cast hpp
      have hyq : (p-s : ℕ)/ (p : ℚ) < 1 := (div_lt_one hyp).mpr (by exact_mod_cast hy)
      have he : (p:ℚ) / q = 1 / ((k : ℚ)+1 - (p-s : ℕ) / (p:ℚ)) := by
        have eq' : (q:ℚ) = (p:ℚ) * k + s := by exact_mod_cast hqs
        have hqpos : (0:ℚ) < q := by exact_mod_cast hpp.trans hp
        have hd : 0 < (k:ℚ)+1 - (p-s : ℕ) / (p:ℚ) := by
          linarith [show 0 ≤ (k:ℚ) by positivity]
        rw [div_eq_div_iff hqpos.ne' hd.ne', Nat.cast_sub hs]
        field_simp [hyp.ne']; nlinarith
      rw [he]
      exact step _ (by positivity) hyq (ih p hp (p-s) hy) k hk
  have hcast : (x.num.toNat : ℚ) = (x.num:ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  have he : (x.num.toNat : ℚ) / x.den = x := by rw [hcast, Rat.num_div_den]
  have hd : (0:ℚ) < x.den := by exact_mod_cast x.pos
  have hh := (div_lt_one hd).mp (he.trans_lt hx')
  rw [← he]; exact hfrac x.den x.num.toNat (by exact_mod_cast hh)

/-- The effect of inserting `m` internal vertices per edge and one direct anchor per free vertex. -/
lemma anchored_excess_eq {a b : ℕ} (m : ℕ) (hb : 0 < b) :
    1 - (((a + b*m : ℕ) : ℚ) / ((a + b*(m+1) : ℕ) : ℚ)) =
      1 / (((m : ℚ) + 1) + 1 - (1 - (a:ℚ)/b)) := by
  push_cast
  have hbp : (0:ℚ) < b := by exact_mod_cast hb
  have hb' : (0:ℚ) < (a:ℚ) + b * (m+1) := by positivity
  rw [show ((m:ℚ)+1)+1-(1-(a:ℚ)/b) = (a + (b:ℚ)*(m+1)) / b by
    field_simp [hbp.ne']; ring, one_div_div]
  field_simp [hb'.ne']; ring

end Erdos571
