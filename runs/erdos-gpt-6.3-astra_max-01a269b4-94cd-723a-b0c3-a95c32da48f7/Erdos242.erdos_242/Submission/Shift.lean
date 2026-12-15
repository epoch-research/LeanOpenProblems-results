import Submission.Continuant

/-!
# Shifted divisors for Erdős 242

A nonresidue divisor `q` of `p + n` or of `n*p + 1` suffices provided
`q + 1` is a multiple of `n`. In either case we exhibit a continuant of length three.
-/

open scoped NumberTheorySymbols

namespace Erdos242.Sol

variable {p n q : ℕ}

/-- A nonresidue divisor `q` of `p + n` with `n ∣ q + 1`. -/
theorem of_shift (hp : p.Prime) (hp8 : p % 8 = 1) (hd : q ∣ p + n) (hc : n ∣ q + 1)
    (hj : J((q : ℤ) | p) = -1) : Sol p := by
  obtain ⟨z,hz⟩ := hd
  obtain ⟨y,hy⟩ := hc
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at hy)
  have hy' : 0 < y := Nat.pos_of_ne_zero (by intro h; simp [h] at hy)
  have hz' : 0 < z := Nat.pos_of_ne_zero (by intro h; simp [h] at hz; omega)
  refine of_short hp hp8 hn hy' hz' ?_ ?_
  · rw [← hy, add_mul, ← hz, one_mul]
  have hcop : (z : ℤ).gcd p = 1 := by
    rw [Int.gcd_natCast_natCast]
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have h₁ : p ∣ n := (Nat.dvd_add_right (dvd_refl p)).mp (hz.symm ▸ dvd_mul_of_dvd_right h q)
    have h₂ : p ∣ q+1 := hy.symm ▸ dvd_mul_of_dvd_left h₁ y
    have h₃ : J((q : ℤ) | p) = J(-1 | p) := by
      apply jacobiSym.mod_left'
      change (q : ℤ) ≡ -1 [ZMOD (p : ℤ)]
      apply Int.modEq_iff_dvd.mpr
      rw [show -1 - (q : ℤ) = -(q + 1 : ℤ) by ring, dvd_neg]
      exact_mod_cast h₂
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₄_nat_one_mod_four (by omega : p % 4 = 1)] at h₃
    omega
  have H : J((n : ℤ)*z | p) = J((q : ℤ)*z^2 | p) := by
    apply jacobiSym.mod_left'
    change (n : ℤ)*z ≡ (q : ℤ)*z^2 [ZMOD (p : ℤ)]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨z, ?_⟩
    have h : (p : ℤ) + n = q*z := by exact_mod_cast hz
    linear_combination -z * h
  rw [H, jacobiSym.mul_left, jacobiSym.sq_one' hcop, hj, mul_one]

/-- The multiplicative shift version, by changing the additive shift to `(q+1)/n`. -/
theorem of_dual_shift (hp : p.Prime) (hp8 : p % 8 = 1) (hd : q ∣ n*p + 1) (hc : n ∣ q + 1)
    (hj : J((q : ℤ) | p) = -1) : Sol p := by
  obtain ⟨r,hr⟩ := hd
  obtain ⟨z,hz⟩ := hc
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at hz)
  have h : n ∣ r+1 := by
    apply (Nat.dvd_add_right (dvd_mul_right n p)).mp
    rw [add_comm r, ← add_assoc, hr, show q*r + r = (q+1)*r by ring, hz]
    exact dvd_mul_of_dvd_left (dvd_mul_right n z) r
  obtain ⟨x,hx⟩ := h
  refine of_shift hp hp8 (n := z) ⟨x, ?_⟩ ⟨n, hz.trans (mul_comm _ _)⟩ hj
  apply Nat.eq_of_mul_eq_mul_left hn
  rw [mul_add, ← hz, show n*(q*x) = q*(n*x) by ring, ← hx, mul_add, ← hr]
  ring

private theorem shift_of_remainder {r : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    (hq : Odd q) (hr : p % q = r) (hd : q ∣ p + n) (hc : n ∣ q + 1)
    (hj : J((r : ℤ) | q) = -1) : Sol p := by
  apply of_shift hp hp8 hd hc
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' hq (by omega : p % 4 = 1),
    jacobiSym.mod_left, ← Int.natCast_emod, hr, hj]

/-- The possible residues of a prime counterexample modulo 840. -/
def Remaining (p : ℕ) : Prop :=
  p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨ p % 840 = 289 ∨
    p % 840 = 361 ∨ p % 840 = 529

private theorem classes : ∀ k : Fin 35,
    (24*k.val + 1) % 5 ≠ 0 → (24*k.val + 1) % 5 ≠ 2 → (24*k.val + 1) % 5 ≠ 3 →
    (24*k.val + 1) % 7 ≠ 0 → (24*k.val + 1) % 7 ≠ 3 → (24*k.val + 1) % 7 ≠ 5 →
    (24*k.val + 1) % 7 ≠ 6 → Remaining (24*k.val + 1) := by
  unfold Remaining
  decide

/-- Reduction to six prime progressions by using 5 and 7 as shifted divisors. -/
theorem of_remaining (h : ∀ p : ℕ, p.Prime → Remaining p → Sol p)
    (n : ℕ) (hn : 2 < n) : Sol n := by
  apply of_prime_case _ n hn
  intro p hp h24
  have h8 : p % 8 = 1 := by omega
  by_cases h52 : p % 5 = 2
  · exact shift_of_remainder (n := 3) hp h8 (by norm_num) h52 (by omega)
      (by decide) (by norm_num)
  by_cases h53 : p % 5 = 3
  · exact shift_of_remainder (n := 2) hp h8 (by norm_num) h53 (by omega)
      (by decide) (by norm_num)
  by_cases h73 : p % 7 = 3
  · exact shift_of_remainder (n := 4) hp h8 (by norm_num) h73 (by omega)
      (by decide) (by norm_num)
  by_cases h75 : p % 7 = 5
  · exact shift_of_remainder (n := 2) hp h8 (by norm_num) h75 (by omega)
      (by decide) (by norm_num)
  by_cases h76 : p % 7 = 6
  · exact shift_of_remainder (n := 1) hp h8 (by norm_num) h76 (by omega)
      (by decide) (by norm_num)
  have h50 : p % 5 ≠ 0 := fun h0 ↦
    (hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h0)).elim (by decide) (by omega)
  have h70 : p % 7 ≠ 0 := fun h0 ↦
    (hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h0)).elim (by decide) (by omega)
  apply h p hp
  let k : Fin 35 := ⟨p % 840 / 24, by omega⟩
  have hk : 24*k.val + 1 = p % 840 := by dsimp [k]; omega
  have H := classes k
  rw [hk] at H
  unfold Remaining at H ⊢
  rw [Nat.mod_mod, Nat.mod_mod_of_dvd p (by decide : 5 ∣ 840),
    Nat.mod_mod_of_dvd p (by decide : 7 ∣ 840)] at H
  exact H h50 h52 h53 h70 h73 h75 h76

end Erdos242.Sol
