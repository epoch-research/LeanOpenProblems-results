import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Algebra.GCDMonoid.Basic

/-!
# A Lucas sequence obstruction

For odd, coprime `x` and `y` that agree modulo four, the Jacobi symbol of
`U_m` against `U_n` equals that of `m` against `n` for odd indices. We use
this to rule out a square `U_p` and then study its prime factors.
-/

namespace Erdos672
namespace Lucas

open scoped NumberTheorySymbols

variable {x y m n d : ℕ}

/-- The divided difference of `x^n` and `y^n`, defined without division. -/
private def U (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => x * U x y n + y ^ n

private theorem pow_eq (h : y ≤ x) (n : ℕ) :
    x ^ n = y ^ n + (x - y) * U x y n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  induction n with
  | zero => simp [U]
  | succ n ih => rw [pow_succ, ih, U, pow_succ]; ring

private theorem U_add (x y m n : ℕ) :
    U x y (m + n) = x ^ n * U x y m + y ^ m * U x y n := by
  induction n with
  | zero => simp [U]
  | succ n ih => rw [Nat.add_succ, U, ih, U, pow_succ, pow_add]; ring

private theorem le_U (hx : 0 < x) (hy : 0 < y) (n : ℕ) : n ≤ U x y n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [U]
    exact Nat.add_le_add (ih.trans (Nat.le_mul_of_pos_left _ hx)) (Nat.one_le_pow _ _ hy)

private theorem U_succ_mod_x (x y n : ℕ) : U x y (n + 1) ≡ y ^ n [MOD x] := by
  rw [U]
  exact Nat.ModEq.modulus_mul_add

private theorem U_succ_mod_y (x y n : ℕ) : U x y (n + 1) ≡ x ^ n [MOD y] := by
  rw [add_comm, U_add]
  simp [U]

private theorem U_coprime_x (hco : Nat.Coprime x y) (hn : 0 < n) :
    Nat.Coprime (U x y n) x := by
  cases n with
  | zero => omega
  | succ n => exact (U_succ_mod_x x y n).gcd_eq.trans (hco.symm.pow_left n).gcd_eq_one

private theorem U_coprime_y (hco : Nat.Coprime x y) (hn : 0 < n) :
    Nat.Coprime (U x y n) y := by
  cases n with
  | zero => omega
  | succ n => exact (U_succ_mod_y x y n).gcd_eq.trans (hco.pow_left n).gcd_eq_one

private theorem U_succ_modEq (h : x ≡ y [MOD d]) (n : ℕ) :
    U x y (n + 1) ≡ (n + 1) * y ^ n [MOD d] := by
  induction n with
  | zero => simp [U, Nat.ModEq]
  | succ n ih =>
    rw [U]
    refine ((h.mul ih).add (Nat.ModEq.refl _)).trans ?_
    rw [show y * ((n + 1) * y ^ n) + y ^ (n + 1) = (n + 1 + 1) * y ^ (n + 1) by ring]

private theorem U_mod_four (hy : Odd y) (h : x ≡ y [MOD 4]) (hn : Odd n) :
    U x y n ≡ n [MOD 4] := by
  have hy2 : y ^ 2 ≡ 1 [MOD 4] := by
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hy) with h1 | h3
    · exact (show y ≡ 1 [MOD 4] from h1).pow 2
    · exact ((show y ≡ 3 [MOD 4] from h3).pow 2).trans (by decide)
  obtain ⟨k, rfl⟩ := hn
  have hpow : y ^ (2 * k) ≡ 1 [MOD 4] := by
    rw [pow_mul]; simpa using hy2.pow k
  exact (U_succ_modEq h (2 * k)).trans (by simpa only [mul_one] using hpow.mul_left (2 * k + 1))

private theorem odd_of_mod_four (h : x ≡ y [MOD 4]) (hy : Odd y) : Odd x := by
  rw [Nat.ModEq] at h
  rw [Nat.odd_iff] at hy ⊢
  omega

private theorem U_dvd_double (x y n : ℕ) : U x y n ∣ U x y (2 * n) := by
  rw [two_mul, U_add]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)

/-- A shift of the index by twice the modulus index introduces a square. -/
private theorem U_shift (x y m n : ℕ) :
    U x y (m + 2 * n) ≡ x ^ (2 * n) * U x y m [MOD U x y n] := by
  rw [U_add]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right (U_dvd_double x y n) _)

private theorem jacobi_congr (h : x ≡ y [MOD n]) : J(x | n) = J(y | n) :=
  jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h)

private theorem jacobi_neg (hn : Odd n) (h : n ∣ x + y) :
    J(x | n) = ZMod.χ₄ n * J(y | n) := by
  have h' := (Int.natCast_modEq_iff.mpr h.modEq_zero_nat).sub_right y
  simp only [Nat.cast_add, Nat.cast_zero, add_sub_cancel_right, zero_sub] at h'
  exact (jacobiSym.mod_left' h').trans (jacobiSym.neg _ hn)

private theorem jacobi_even_pow (h : Nat.Coprime x n) (k : ℕ) :
    J(↑(x ^ (2 * k)) | n) = 1 := by
  rw [Nat.cast_pow, pow_mul, jacobiSym.pow_left,
    jacobiSym.sq_one' ((Int.gcd_natCast_natCast x n).trans h.gcd_eq_one), one_pow]

private theorem jacobi_odd_pow (h : Nat.Coprime x n) (hm : Odd m) :
    J(↑(x ^ m) | n) = J(x | n) := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_succ, Nat.cast_mul, jacobiSym.mul_left, jacobi_even_pow h, one_mul]

/-- Both base symbols have the same reciprocity sign and become squares on switching. -/
private theorem jacobi_bases (hco : Nat.Coprime x y) (hy : Odd y) (h : x ≡ y [MOD 4])
    (hn : Odd n) : J(x | U x y n) = J(y | U x y n) := by
  have hx := odd_of_mod_four h hy
  have hu := odd_of_mod_four (U_mod_four hy h hn) hn
  rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hx) (Nat.odd_iff.mp hu),
    ← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hy) (Nat.odd_iff.mp hu),
    show x % 4 = y % 4 from h]
  obtain ⟨k, rfl⟩ := hn
  rw [jacobi_congr (U_succ_mod_x x y (2 * k)), jacobi_congr (U_succ_mod_y x y (2 * k)),
    jacobi_even_pow hco.symm, jacobi_even_pow hco]

private theorem jacobi_shift (hco : Nat.Coprime x y) (hn : Odd n) (m : ℕ) :
    J(U x y (m + 2 * n) | U x y n) = J(U x y m | U x y n) := by
  rw [jacobi_congr (U_shift x y m n), Nat.cast_mul, jacobiSym.mul_left,
    jacobi_even_pow (U_coprime_x hco hn.pos).symm, one_mul]

/-- Reflection about `n` changes the symbol by exactly the factor for negation mod `n`. -/
private theorem jacobi_reflect (hco : Nat.Coprime x y) (hy : Odd y) (h : x ≡ y [MOD 4])
    (hm : Odd m) (hn : Odd n) {r : ℕ} (hr : Odd r) (he : m + r = 2 * n) :
    J(U x y m | U x y n) = ZMod.χ₄ n * J(U x y r | U x y n) := by
  have hd : U x y n ∣ x ^ r * U x y m + y ^ m * U x y r := by
    rw [← U_add, he]
    exact U_dvd_double x y n
  have hu := U_mod_four hy h hn
  have hχ : ZMod.χ₄ (U x y n) = ZMod.χ₄ n := by
    rw [ZMod.χ₄_nat_mod_four, ZMod.χ₄_nat_mod_four n, show U x y n % 4 = n % 4 from hu]
  have hx := (U_coprime_x hco hn.pos).symm
  have hy' := (U_coprime_y hco hn.pos).symm
  have hj := jacobi_neg (odd_of_mod_four hu hn) hd
  rw [Nat.cast_mul, Nat.cast_mul, jacobiSym.mul_left, jacobiSym.mul_left, hχ,
    jacobi_odd_pow hx hr, jacobi_odd_pow hy' hm, jacobi_bases hco hy h hn] at hj
  apply mul_left_cancel₀ (jacobiSym.ne_zero ((Int.gcd_natCast_natCast y _).trans hy'.gcd_eq_one))
  rw [hj, mul_left_comm]

private theorem jacobi_self (hn : 1 < n) : J(n | n) = 0 := by
  rw [jacobiSym.mod_left, Int.emod_self, jacobiSym.zero_left hn]

/-- Signed Euclidean algorithm on odd indices. Swapping a smaller numerator
with the denominator decreases `m + 2*n`; otherwise we subtract `2*n` or
reflect about `n`, staying among the odd positive integers. -/
private theorem jacobi_U (hx : 0 < x) (hy0 : 0 < y) (hco : Nat.Coprime x y) (hy : Odd y)
    (h : x ≡ y [MOD 4]) {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    J(U x y m | U x y n) = J(m | n) := by
  have hn0 := hn.pos
  obtain hlt | he | hgt := lt_trichotomy m n
  · have hm4 := U_mod_four hy h hm
    have hn4 := U_mod_four hy h hn
    have hum := Nat.odd_iff.mp (odd_of_mod_four hm4 hm)
    have hun := Nat.odd_iff.mp (odd_of_mod_four hn4 hn)
    rw [← jacobiSym.quadratic_reciprocity_if hum hun,
      ← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hm) (Nat.odd_iff.mp hn),
      show U x y m % 4 = m % 4 from hm4, show U x y n % 4 = n % 4 from hn4,
      jacobi_U hx hy0 hco hy h hn hm]
  · subst m
    by_cases h1 : n = 1
    · simp [h1, U]
    have hn1 : 1 < n := by omega
    rw [jacobi_self hn1, jacobi_self (hn1.trans_le (le_U hx hy0 n))]
  · by_cases ht : 2 * n ≤ m
    · have hr : Odd (m - 2 * n) := by
        rw [Nat.odd_iff] at hm ⊢
        omega
      rw [← Nat.sub_add_cancel ht, jacobi_shift hco hn, jacobi_U hx hy0 hco hy h hr hn]
      exact (jacobi_congr (Nat.add_modEq_left_iff.mpr (dvd_mul_left n 2))).symm
    · have hr : Odd (2 * n - m) := by
        rw [Nat.odd_iff] at hm ⊢
        omega
      have he : m + (2 * n - m) = 2 * n := by omega
      have hd : n ∣ m + (2 * n - m) := he.symm ▸ dvd_mul_left n 2
      rw [jacobi_reflect hco hy h hm hn hr he, jacobi_U hx hy0 hco hy h hr hn, jacobi_neg hn hd]
termination_by m + 2 * n
decreasing_by all_goals omega

variable {p q : ℕ}

private theorem odd_nonresidue (hp : Nat.Prime p) (hp2 : 2 < p) :
    ∃ n : ℕ, Odd n ∧ J(n | p) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; exact hp2.ne')
  have hj : J(a.val | p) = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff',
      ZMod.natCast_zmod_val]
    exact ha
  rcases Nat.even_or_odd a.val with he | ho
  · refine ⟨a.val + p, he.add_odd (hp.odd_of_ne_two hp2.ne'), ?_⟩
    exact (jacobi_congr Nat.add_modEq_right).trans hj
  · exact ⟨a.val, ho, hj⟩

private theorem U_ne_square (hp : Nat.Prime p) (hp2 : 2 < p) (hx : 0 < x) (hy0 : 0 < y)
    (hco : Nat.Coprime x y) (hy : Odd y) (h : x ≡ y [MOD 4]) (z : ℕ) : U x y p ≠ z ^ 2 := by
  obtain ⟨n, hn, hj⟩ := odd_nonresidue hp hp2
  have hu := (jacobi_U hx hy0 hco hy h hn (hp.odd_of_ne_two hp2.ne')).trans hj
  intro hz
  rw [hz, jacobiSym.pow_right] at hu
  exact (by decide : ¬(0 : ℤ) ≤ -1) (hu ▸ sq_nonneg _)

/-- A prime dividing `U_p` either equals `p` or is larger than `p` and
cannot divide `x - y`. In the latter case the order argument excludes `q = 2`. -/
private theorem prime_factor (hp : Nat.Prime p) (hq : Nat.Prime q) (hxy : y < x)
    (hco : Nat.Coprime x y) (hd : q ∣ U x y p) : q = p ∨ (p < q ∧ ¬q ∣ x - y) := by
  have hy := hq.coprime_iff_not_dvd.mp ((U_coprime_y hco hp.pos).of_dvd_left hd)
  by_cases hqd : q ∣ x - y
  · left
    have h : x ≡ y [MOD q] := ((Nat.modEq_iff_dvd' hxy.le).mpr hqd).symm
    have hu : U x y p ≡ p * y ^ (p - 1) [MOD q] := by
      simpa only [Nat.sub_add_cancel hp.one_le] using U_succ_modEq h (p - 1)
    have hd' : q ∣ p * y ^ (p - 1) := (hu.dvd_iff (dvd_refl q)).mp hd
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp
      ((hq.dvd_mul.mp hd').resolve_right fun h' => hy (hq.dvd_of_dvd_pow h'))
  · refine Or.inr ⟨?_, hqd⟩
    let : Fact p.Prime := ⟨hp⟩
    let : Fact q.Prime := ⟨hq⟩
    have hx := hq.coprime_iff_not_dvd.mp ((U_coprime_x hco hp.pos).of_dvd_left hd)
    have hx0 : (x : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff x q).mp hx
    have hy0 : (y : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff y q).mp hy
    have hne : (x : ZMod q) ≠ y := fun he =>
      hqd (((ZMod.natCast_eq_natCast_iff x y q).mp he).symm.dvd')
    have he : (x : ZMod q) ^ p = (y : ZMod q) ^ p := by
      rw [← Nat.cast_pow, pow_eq hxy.le, Nat.cast_add, Nat.cast_mul,
        (ZMod.natCast_eq_zero_iff _ _).mpr hd, mul_zero, add_zero, Nat.cast_pow]
    have ho : orderOf ((x : ZMod q) / y) = p := by
      apply orderOf_eq_prime
      · rw [div_pow, he, div_self (pow_ne_zero _ hy0)]
      · exact mt (div_eq_one_iff_eq hy0).mp hne
    have hdq := ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx0 hy0)
    rw [ho] at hdq
    exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hdq)
      (Nat.sub_lt hq.pos Nat.zero_lt_one)

end Lucas

open Lucas in
/-- Under the Lucas hypotheses on `x` and `y`, if the difference of their `p`th powers
is a small positive multiple of a square, the odd prime `p` divides the square root. -/
theorem lucas_obstruction {x y z c p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) (hxy : y < x)
    (hy : 0 < y) (hco : Nat.Coprime x y) (hyodd : Odd y) (hm : x ≡ y [MOD 4])
    (hc : 0 < c) (hcsmall : c < p) (heq : x ^ p - y ^ p = c * z ^ 2) : p ∣ z := by
  rw [pow_eq hxy.le p, Nat.add_sub_cancel_left] at heq
  by_contra hpz
  have hpU : ¬p ∣ U x y p := by
    intro hd
    have hd' : p ∣ c * z ^ 2 := heq ▸ dvd_mul_of_dvd_right hd (x - y)
    exact hpz (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd').resolve_left
      (Nat.not_dvd_of_pos_of_lt hc hcsmall)))
  have hcop : Nat.Coprime (U x y p) ((x - y) * c) := by
    apply Nat.coprime_of_dvd
    intro q hq hd hqc
    obtain ⟨hlt, hdif⟩ := (prime_factor hp hq hxy hco hd).resolve_left (fun h => hpU (h ▸ hd))
    exact Nat.not_dvd_of_pos_of_lt hc (hcsmall.trans hlt) ((hq.dvd_mul.mp hqc).resolve_left hdif)
  -- Multiplying by `c` makes the full product a square with coprime factors.
  have he : U x y p * ((x - y) * c) = (c * z) ^ 2 := by
    calc
      _ = (x - y) * U x y p * c := by ring
      _ = _ := by rw [heq]; ring
  obtain ⟨w, hw⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) he
  exact U_ne_square hp hp2 (hy.trans hxy) hy hco hyodd hm w hw


open Lucas in
/-- At a prime dividing the difference of two `p`-th powers, the difference
is automatically divisible by the square of that prime if it is `p` itself. -/
theorem sq_dvd_step {x y z p : ℕ} (hp : p.Prime) (h : x ^ p = y ^ p + z)
    (hd : p ∣ z) : p ^ 2 ∣ z := by
  have hle : y ≤ x := by
    by_contra! hlt
    exact (Nat.pow_lt_pow_left hlt hp.ne_zero).not_ge (h ▸ Nat.le_add_right _ _)
  have hpmod (n : ℕ) : n ^ p ≡ n [MOD p] := by
    let : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.pow_card]
  have hxy : x ≡ y [MOD p] := by
    apply (hpmod x).symm.trans
    rw [h]
    exact (Nat.add_modEq_left_iff.mpr hd).trans (hpmod y)
  have hu : U x y p ≡ p * y ^ (p - 1) [MOD p] := by
    simpa only [Nat.sub_add_cancel hp.one_le] using U_succ_modEq hxy (p - 1)
  have he := Nat.add_left_cancel (h.symm.trans (pow_eq hle p))
  rw [he, sq]
  exact mul_dvd_mul ((Nat.modEq_iff_dvd' hle).mp hxy.symm)
    ((hu.dvd_iff (dvd_refl _)).mpr (dvd_mul_right _ _))

end Erdos672
