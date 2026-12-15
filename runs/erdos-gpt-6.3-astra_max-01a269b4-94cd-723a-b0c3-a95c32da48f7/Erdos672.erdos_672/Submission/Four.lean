import Submission.Index
import Submission.Lucas

/-! A necessary condition on the common difference from small rectangles of terms. -/

namespace Erdos672

variable {n d p q : ℕ}

private theorem odd_pow_four {a : ℕ} (ha : Odd a) (hp : Odd p) : a ^ p ≡ a [MOD 4] := by
  obtain ⟨b, rfl⟩ := hp
  have ha2 : a ^ 2 ≡ 1 [MOD 4] := by
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ha) with h | h
    · exact (show a ≡ 1 [MOD 4] from h).pow 2
    · exact ((show a ≡ 3 [MOD 4] from h).pow 2).trans (by decide)
  rw [pow_succ, pow_mul]
  simpa using (ha2.pow b).mul_right a

/-- Subtracting the two products on a rectangle of indices yields a
small multiple of a square. Repetitions among the two inner terms are allowed. -/
theorem rectangle_dvd {u v x y : ℕ} (hp : p.Prime) (hpp : 2 < p)
    (hd : 0 < d) (huv : 0 < u * v) (hsmall : u * v < p)
    (hc : Nat.Coprime x y) (ho : Odd y) (he : 4 ∣ u * v * d ^ 2)
    (hx : (n + u * d) * (n + v * d) = x ^ p) (hy : n * (n + (u + v) * d) = y ^ p) :
    p ∣ d := by
  have heq : x ^ p = y ^ p + u * v * d ^ 2 := by
    rw [← hx, ← hy]; ring
  have hlt : y < x := (Nat.pow_lt_pow_iff_left hp.ne_zero).mp (by
    rw [heq]; exact Nat.lt_add_of_pos_right (Nat.mul_pos huv (Nat.pow_pos hd)))
  have hmod : x ^ p ≡ y ^ p [MOD 4] := by
    rw [heq]; exact Nat.add_modEq_left_iff.mpr he
  have hxodd : Odd x := by
    apply (Nat.odd_pow_iff hp.ne_zero).mp
    have h := Nat.odd_iff.mp (ho.pow (n := p))
    rw [Nat.ModEq] at hmod
    rw [Nat.odd_iff]
    omega
  have hpodd := hp.odd_of_ne_two hpp.ne'
  have hxy := (odd_pow_four hxodd hpodd).symm.trans (hmod.trans (odd_pow_four ho hpodd))
  exact lucas_obstruction hp hpp hlt ho.pos hc ho hxy huv hsmall
    (by rw [heq, Nat.add_sub_cancel_left])

private theorem four_coprime (hco : n.Coprime d) (he : Even d) :
    ((n + d) * (n + 2 * d)).Coprime (n * (n + 3 * d)) := by
  have h2 := even_iff_two_dvd.mp he
  have h1 := (Nat.coprime_add_self_left).mpr hco
  have h3 := (Nat.coprime_add_mul_right_left n d 2).mpr hco
  have he1 := h1.of_dvd_right h2
  have he0 := hco.of_dvd_right h2
  apply Nat.Coprime.mul_left
  · apply Nat.Coprime.mul_right
    · exact (Nat.coprime_self_add_right.mpr hco).symm
    · rw [show n + 3 * d = n + d + 2 * d by ring]
      exact Nat.coprime_self_add_right.mpr (he1.mul_right h1)
  · apply Nat.Coprime.mul_right
    · exact (Nat.coprime_self_add_right.mpr (he0.mul_right hco)).symm
    · rw [show n + 3 * d = n + 2 * d + d by ring]
      exact Nat.coprime_self_add_right.mpr h3

/-- At length four and even step the middle and outer products, and indeed
each middle term, are powers. -/
theorem four_split (hco : n.Coprime d) (he : Even d) (heq : apProd n d 4 = q ^ p) :
    ∃ b c y : ℕ, n + d = b ^ p ∧ n + 2 * d = c ^ p ∧ n * (n + 3 * d) = y ^ p := by
  have h := four_coprime hco he
  have h12 : (n + d).Coprime (n + 2 * d) := by
    rw [show n + 2 * d = n + d + d by ring]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_add_self_left.mpr hco)
  have hmul : (n + d) * (n + 2 * d) * (n * (n + 3 * d)) = q ^ p := by
    rw [← heq, apProd_four]; ring
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h.gcd_eq_one) hmul
  rw [mul_comm] at hmul hx
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h.symm.gcd_eq_one) hmul
  obtain ⟨c, hc⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h12.symm.gcd_eq_one) hx
  rw [mul_comm] at hx
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h12.gcd_eq_one) hx
  exact ⟨b, c, y, hb, hc, hy⟩

/-- The step of a four-term progression giving an odd-prime power with
even step must be divisible by the *square* of the exponent. -/
theorem four_dvd (hp : p.Prime) (hpp : 2 < p) (hd : 0 < d) (hco : n.Coprime d)
    (he : Even d) (heq : apProd n d 4 = q ^ p) : p ^ 2 ∣ d := by
  obtain ⟨b, c, y, hb, hc, hy⟩ := four_split hco he heq
  have hx : (n + d) * (n + 2 * d) = (b * c) ^ p := by rw [hb, hc, mul_pow]
  have hcop := four_coprime hco he
  rw [hx, hy, Nat.coprime_pow_left_iff hp.pos, Nat.coprime_pow_right_iff hp.pos] at hcop
  have hyodd : Odd y := by
    apply (Nat.odd_pow_iff hp.ne_zero).mp
    rw [← hy]
    have hodd := Nat.coprime_two_right.mp (hco.of_dvd_right (even_iff_two_dvd.mp he))
    exact hodd.mul (hodd.add_even (he.mul_left 3))
  have hdd : p ∣ d := by
    refine rectangle_dvd (n := n) (u := 1) (v := 2) hp hpp hd (by decide) (by simpa using hpp)
      hcop hyodd ?_ (by simpa using hx) (by simpa using hy)
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp he) 2) _
  exact sq_dvd_step hp (x := c) (y := b) (by omega) hdd

end Erdos672
