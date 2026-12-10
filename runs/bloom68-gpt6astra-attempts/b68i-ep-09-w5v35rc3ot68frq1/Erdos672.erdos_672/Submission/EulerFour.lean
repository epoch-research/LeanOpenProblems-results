import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic
import Submission.APProduct

/-!
# Euler's four-term square-product theorem

An elementary infinite descent based on Alf van der Poorten,
*Fermat's Four Squares Theorem*, arXiv:0712.3850.

The theorem rules out square products of four positive terms in arithmetic progression,
without requiring the first term and the difference to be coprime.
-/

namespace EulerFour

lemma three_dvd_four_sq_add_sq {a d : ℕ} (h : 3 ∣ 4 * a ^ 2 + d ^ 2) :
    3 ∣ a ∧ 3 ∣ d := by
  have hm := Nat.mod_eq_zero_of_dvd h
  have ha : a % 3 < 3 := Nat.mod_lt _ (by decide)
  have hd : d % 3 < 3 := Nat.mod_lt _ (by decide)
  have ht : a % 3 = 0 ∧ d % 3 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod a, Nat.pow_mod d] at hm
    interval_cases h₁ : a % 3 <;> interval_cases h₂ : d % 3 <;>
      norm_num at hm
    all_goals simp_all
  exact ⟨Nat.dvd_of_mod_eq_zero ht.1, Nat.dvd_of_mod_eq_zero ht.2⟩

lemma auxiliary_coprime {a d : ℕ} (hcop : a.Coprime d) (hodd : d % 2 = 1) :
    (4 * a ^ 2 + d ^ 2).Coprime (16 * a ^ 2 + d ^ 2) := by
  by_contra h
  obtain ⟨p, hp, hpX, hpY⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hpnotA : ¬p ∣ a := by
    intro hpa
    have hpd2 : p ∣ d ^ 2 := by
      apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_pow hpa (by decide : (2 : ℕ) ≠ 0)) 4)).mpr
      simpa [add_comm] using hpX
    have hpd := hp.dvd_of_dvd_pow hpd2
    have : p ∣ 1 := by simpa [hcop.gcd_eq_one] using Nat.dvd_gcd hpa hpd
    exact hp.not_dvd_one this
  have hp12a : p ∣ 12 * a ^ 2 := by
    apply (Nat.dvd_add_iff_left hpX).mpr
    convert hpY using 1
    ring
  have hp12 : p ∣ 12 := (hp.dvd_mul.mp hp12a).resolve_right
    (fun h => hpnotA (hp.dvd_of_dvd_pow h))
  have hp23 : p = 2 ∨ p = 3 := by
    have hpFac : p ∣ 2 ^ 2 * 3 := by norm_num; exact hp12
    rcases hp.dvd_mul.mp hpFac with h4 | h3
    · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp
        (hp.dvd_of_dvd_pow h4)).resolve_left hp.ne_one)
    · exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3).resolve_left hp.ne_one)
  rcases hp23 with rfl | rfl
  · have hd2 : 2 ∣ d ^ 2 := by
      apply (Nat.dvd_add_iff_left (by omega : 2 ∣ 4 * a ^ 2)).mpr
      simpa [add_comm] using hpX
    have := Nat.mod_eq_zero_of_dvd (Nat.prime_two.dvd_of_dvd_pow hd2)
    omega
  · exact hpnotA (three_dvd_four_sq_add_sq hpX).1

lemma coprime_square_ratio {b c X Y : ℕ} (hc : 0 < c) (hbc : b.Coprime c)
    (hXY : X.Coprime Y) (heq : b ^ 2 * X = c ^ 2 * Y) :
    X = c ^ 2 ∧ Y = b ^ 2 := by
  have hcX : c ^ 2 ∣ X := (hbc.symm.pow 2 2).dvd_of_dvd_mul_left
    (by rw [heq]; exact dvd_mul_right _ _)
  obtain ⟨k, hk⟩ := hcX
  have hY : Y = b ^ 2 * k := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hc 2)
    rw [← heq, hk]
    ring
  have hk1 : k = 1 := Nat.dvd_one.mp (by
    rw [← hXY.gcd_eq_one]
    apply Nat.dvd_gcd
    · rw [hk]; exact dvd_mul_left _ _
    · rw [hY]; exact dvd_mul_left _ _)
  simp [hk1] at hk hY
  exact ⟨hk, hY⟩

lemma primitive_even_leg {d y z : ℕ} (hy : 0 < y) (hd : d % 2 = 1)
    (hcop : d.Coprime y) (heq : d ^ 2 + y ^ 2 = z ^ 2) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ v % 2 = 1 ∧ (2 * u).Coprime v ∧
      y = 4 * u * v ∧
      ((d : ℤ) = 4 * (u : ℤ) ^ 2 - (v : ℤ) ^ 2 ∨
       (d : ℤ) = -(4 * (u : ℤ) ^ 2 - (v : ℤ) ^ 2)) := by
  have hz : 0 < z := by nlinarith
  have htrip : PythagoreanTriple (d : ℤ) (y : ℤ) (z : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (by nlinarith [heq] : d * d + y * y = z * z)
  obtain ⟨m, n, hdeq, hyeq, _, hmn, hpar, _⟩ :=
    htrip.coprime_classification'
      (by simpa only [Int.gcd_natCast_natCast] using hcop.gcd_eq_one)
      (by exact_mod_cast hd) (by exact_mod_cast hz)
  have hprod : y = 2 * m.natAbs * n.natAbs := by
    have hh := congrArg Int.natAbs hyeq
    norm_num only [Int.natAbs_mul, Int.natAbs_natCast, show (2 : ℤ).natAbs = 2 from rfl] at hh
    exact hh
  have hmp : 0 < m.natAbs := by
    by_contra! hh
    have : m.natAbs = 0 := by omega
    simp [this] at hprod
    omega
  have hnp : 0 < n.natAbs := by
    by_contra! hh
    have : n.natAbs = 0 := by omega
    simp [this] at hprod
    omega
  have hcp : m.natAbs.Coprime n.natAbs := hmn
  have hdiff : (d : ℤ) = (m.natAbs : ℤ) ^ 2 - (n.natAbs : ℤ) ^ 2 := by
    simpa only [Int.natAbs_sq] using hdeq
  rcases hpar with ⟨hm0, hn1⟩ | ⟨hm1, hn0⟩
  · have hm0' : m.natAbs % 2 = 0 := by rw [Int.natAbs_emod_two, hm0]; rfl
    have hn1' : n.natAbs % 2 = 1 := by rw [Int.natAbs_emod_two, hn1]; rfl
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hm0'
    refine ⟨u, n.natAbs, ?_, hnp, hn1', ?_, ?_, Or.inl ?_⟩
    · omega
    · simpa only [hu] using hcp
    · rw [hu] at hprod; nlinarith only [hprod]
    · rw [hu, Nat.cast_mul, Nat.cast_ofNat] at hdiff
      nlinarith only [hdiff]
  · have hm1' : m.natAbs % 2 = 1 := by rw [Int.natAbs_emod_two, hm1]; rfl
    have hn0' : n.natAbs % 2 = 0 := by rw [Int.natAbs_emod_two, hn0]; rfl
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hn0'
    refine ⟨u, m.natAbs, ?_, hmp, hm1', ?_, ?_, Or.inr ?_⟩
    · omega
    · simpa only [hu] using hcp.symm
    · rw [hu] at hprod; nlinarith only [hprod]
    · rw [hu, Nat.cast_mul, Nat.cast_ofNat] at hdiff
      nlinarith only [hdiff]

lemma odd_sq_mod_four {v : ℕ} (hv : v % 2 = 1) : (v : ℤ) ^ 2 % 4 = 1 := by
  have hv' : (v : ℤ) % 2 = 1 := by exact_mod_cast hv
  have hbound := Int.emod_nonneg (v : ℤ) (by decide : (4 : ℤ) ≠ 0)
  have hbound' := Int.emod_lt_of_pos (v : ℤ) (by decide : (0 : ℤ) < 4)
  have hcases : (v : ℤ) % 4 = 1 ∨ (v : ℤ) % 4 = 3 := by omega
  rw [sq, Int.mul_emod]
  rcases hcases with h | h <;> norm_num [h]

lemma align_signs {d x y : ℤ} (hx : d = x ∨ d = -x) (hy : d = y ∨ d = -y)
    (hx4 : x % 4 = 3) (hy4 : y % 4 = 3) : x = y := by omega

lemma cross_factorization {u v w s : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hw : 0 < w) (_hs : 0 < s) (heq : u * v = w * s) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ b.Coprime c ∧
      u = a * b ∧ w = a * c ∧ v = c * d ∧ s = b * d := by
  obtain ⟨a, b, c, ha, hbc, hu', hw'⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left w hu)
  have hb : 0 < b := by
    by_contra! hh
    have hb0 : b = 0 := by omega
    simp [hb0] at hu'
    omega
  have hc : 0 < c := by
    by_contra! hh
    have hc0 : c = 0 := by omega
    simp [hc0] at hw'
    omega
  have hrel : b * v = c * s := by
    apply Nat.eq_of_mul_eq_mul_right ha
    rw [hu', hw'] at heq
    nlinarith only [heq]
  have hcV : c ∣ v := hbc.symm.dvd_of_dvd_mul_left
    (by rw [hrel]; exact dvd_mul_right _ _)
  obtain ⟨d, hv'⟩ := hcV
  have hd : 0 < d := by
    by_contra! hh
    have hd0 : d = 0 := by omega
    simp [hd0] at hv'
    omega
  have hs' : s = b * d := by
    apply Nat.eq_of_mul_eq_mul_left hc
    rw [← hrel, hv']
    ring
  exact ⟨a, b, c, d, ha, hb, hc, hd, hbc, by simpa [mul_comm] using hu', by simpa [mul_comm] using hw', hv', hs'⟩

/-- One strictly decreasing step in Euler's elementary descent. -/
lemma descent_step {A D B C : ℕ} (hA : 0 < A) (_hD : 0 < D)
    (hcop : A.Coprime D) (hodd : D % 2 = 1)
    (hB : D ^ 2 + 4 * A ^ 2 = B ^ 2) (hC : D ^ 2 + 16 * A ^ 2 = C ^ 2) :
    ∃ a d b c : ℕ, 0 < a ∧ a < A ∧ 0 < d ∧ a.Coprime d ∧ d % 2 = 1 ∧
      d ^ 2 + 4 * a ^ 2 = b ^ 2 ∧ d ^ 2 + 16 * a ^ 2 = c ^ 2 := by
  have hc2 : D.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)
  have hc4 : D.Coprime 4 := by simpa using hc2.pow_right 2
  obtain ⟨u, v, hu, hv, hvodd, huv, hprod1, hsign1⟩ :=
    primitive_even_leg (by omega : 0 < 2 * A) hodd
      (hc2.mul_right hcop.symm) (by nlinarith only [hB] : D ^ 2 + (2 * A) ^ 2 = B ^ 2)
  obtain ⟨r, s, hr, hs, hsodd, hrs, hprod2, hsign2⟩ :=
    primitive_even_leg (by omega : 0 < 4 * A) hodd
      (hc4.mul_right hcop.symm) (by nlinarith only [hC] : D ^ 2 + (4 * A) ^ 2 = C ^ 2)
  have hAuv : A = 2 * u * v := by nlinarith only [hprod1]
  have hArs : A = r * s := by nlinarith only [hprod2]
  have hrmod : r % 2 = 0 := by
    have hm := congrArg (fun t : ℕ => t % 2) (hArs.symm.trans hAuv)
    simpa [Nat.mul_mod, hsodd] using hm
  obtain ⟨w, rfl⟩ := Nat.dvd_of_mod_eq_zero hrmod
  have hw : 0 < w := by omega
  have hcross : u * v = w * s := by nlinarith only [hAuv, hArs]
  have hsign2' : (D : ℤ) = 16 * (w : ℤ) ^ 2 - (s : ℤ) ^ 2 ∨
      (D : ℤ) = -(16 * (w : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
    convert hsign2 using 2 <;> push_cast <;> ring
  have hFmod : (4 * (u : ℤ) ^ 2 - (v : ℤ) ^ 2) % 4 = 3 := by
    rw [Int.sub_emod, Int.mul_emod_right, odd_sq_mod_four hvodd]
    norm_num
  have hGmod : (16 * (w : ℤ) ^ 2 - (s : ℤ) ^ 2) % 4 = 3 := by
    rw [Int.sub_emod, Int.mul_emod, odd_sq_mod_four hsodd]
    norm_num
  have hsign := align_signs hsign1 hsign2' hFmod hGmod
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hbc, hu', hw', hv', hs'⟩ :=
    cross_factorization hu hv hw hs hcross
  have had : a.Coprime d := (huv.of_dvd_left (show a ∣ 2 * u from
    ⟨2 * b, by rw [hu']; ring⟩)).of_dvd_right ⟨c, by rw [hv']; ring⟩
  have hdodd : d % 2 = 1 := Nat.odd_iff.mp
    ((Nat.odd_iff.mpr hvodd).of_dvd_nat ⟨c, by rw [hv']; ring⟩)
  have heq : b ^ 2 * (4 * a ^ 2 + d ^ 2) = c ^ 2 * (16 * a ^ 2 + d ^ 2) := by
    have hsign' := hsign
    rw [hu', hw', hv', hs'] at hsign'
    push_cast at hsign'
    exact_mod_cast (by nlinarith only [hsign'] :
      (b : ℤ) ^ 2 * (4 * (a : ℤ) ^ 2 + (d : ℤ) ^ 2) =
        (c : ℤ) ^ 2 * (16 * (a : ℤ) ^ 2 + (d : ℤ) ^ 2))
  obtain ⟨hnewB, hnewC⟩ := coprime_square_ratio hc hbc (auxiliary_coprime had hdodd) heq
  have halt : a < A := by
    have hAabcd : A = 2 * a * (b * c * d) := by rw [hAuv, hu', hv']; ring
    have hp : 0 < b * c * d := by positivity
    have hprod : 1 ≤ b * c * d := hp
    nlinarith only [hAabcd, hprod, ha]
  exact ⟨a, d, c, b, ha, halt, hd, had, hdodd,
    by simpa [add_comm] using hnewB, by simpa [add_comm] using hnewC⟩

/-- The positive integer on which we descend is `A`, not a rational height. -/
theorem no_primitive_pair : ∀ A D B C : ℕ, 0 < A → 0 < D →
    A.Coprime D → D % 2 = 1 →
    D ^ 2 + 4 * A ^ 2 = B ^ 2 → D ^ 2 + 16 * A ^ 2 = C ^ 2 → False := by
  intro A
  induction A using Nat.strong_induction_on with
  | h A ih =>
    intro D B C hA hD hcop hodd hB hC
    obtain ⟨a, d, b, c, ha, halt, hd, had, hdodd, hb, hc⟩ :=
      descent_step hA hD hcop hodd hB hC
    exact ih a halt d b c ha hd had hdodd hb hc

lemma primitive_parity {x y z : ℕ} (hcop : x.Coprime y)
    (h : x ^ 2 + y ^ 2 = z ^ 2) :
    (x % 2 = 0 ∧ y % 2 = 1) ∨ (x % 2 = 1 ∧ y % 2 = 0) := by
  have htrip : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (by nlinarith only [h] : x * x + y * y = z * z)
  have hp := htrip.even_odd_of_coprime
    (by simpa only [Int.gcd_natCast_natCast] using hcop.gcd_eq_one)
  exact_mod_cast hp

lemma no_primitive_double_triple {x y u v : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hcop : x.Coprime y) (hu : x ^ 2 + y ^ 2 = u ^ 2)
    (hv : x ^ 2 + 4 * y ^ 2 = v ^ 2) : False := by
  rcases primitive_parity hcop hu with ⟨hx0, hy1⟩ | ⟨hx1, hy0⟩
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hx0
    have hv2 : 2 ∣ v := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ v ^ 2 from
      ⟨2 * (k ^ 2 + y ^ 2), by rw [← hv]; ring⟩)
    obtain ⟨l, rfl⟩ := hv2
    have hsmall : k ^ 2 + y ^ 2 = l ^ 2 := by nlinarith only [hv]
    have hkcop : k.Coprime y := hcop.of_dvd_left ⟨2, by ring⟩
    have hk0 : k % 2 = 0 := by
      have hp := primitive_parity hkcop hsmall
      omega
    obtain ⟨A, rfl⟩ := Nat.dvd_of_mod_eq_zero hk0
    exact no_primitive_pair A y l u (by omega) hy
      (hkcop.of_dvd_left ⟨2, by ring⟩) hy1
      (by nlinarith only [hsmall]) (by nlinarith only [hu])
  · obtain ⟨A, rfl⟩ := Nat.dvd_of_mod_eq_zero hy0
    exact no_primitive_pair A x u v (by omega) hx
      (hcop.symm.of_dvd_left ⟨2, by ring⟩) hx1
      (by nlinarith only [hu]) (by nlinarith only [hv])

/-- There are no positive integer legs that give right triangles both before
and after doubling the second leg. No coprimality assumption is needed. -/
theorem no_double_triple {x y u v : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hu : x ^ 2 + y ^ 2 = u ^ 2) (hv : x ^ 2 + 4 * y ^ 2 = v ^ 2) : False := by
  obtain ⟨g, x₀, y₀, hg, hcop, hx', hy'⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left y hx)
  have hgu : g ∣ u := (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    ⟨x₀ ^ 2 + y₀ ^ 2, by rw [← hu, hx', hy']; ring⟩
  have hgv : g ∣ v := (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    ⟨x₀ ^ 2 + 4 * y₀ ^ 2, by rw [← hv, hx', hy']; ring⟩
  obtain ⟨u₀, rfl⟩ := hgu
  obtain ⟨v₀, rfl⟩ := hgv
  have hx₀ : 0 < x₀ := by
    by_contra! hh
    have hx0 : x₀ = 0 := by omega
    simp [hx0] at hx'
    omega
  have hy₀ : 0 < y₀ := by
    by_contra! hh
    have hy0 : y₀ = 0 := by omega
    simp [hy0] at hy'
    omega
  have hu₀ : x₀ ^ 2 + y₀ ^ 2 = u₀ ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
    rw [hx', hy'] at hu
    nlinarith only [hu]
  have hv₀ : x₀ ^ 2 + 4 * y₀ ^ 2 = v₀ ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
    rw [hx', hy'] at hv
    nlinarith only [hv]
  exact no_primitive_double_triple hx₀ hy₀ hcop hu₀ hv₀

/-- Euler's theorem on the product of four positive terms in arithmetic
progression. In particular, there is no gcd hypothesis. -/
theorem four_term_product_ne_square {n d q : ℕ} (hn : 0 < n) (hd : 0 < d) :
    n * (n + d) * (n + 2 * d) * (n + 3 * d) ≠ q ^ 2 := by
  intro heq
  have hp : 0 < n * (n + d) * (n + 2 * d) * (n + 3 * d) := by positivity
  have hq : 0 < q := by nlinarith only [heq, hp]
  apply no_double_triple (x := 2 * q) (y := d * (2 * n + 3 * d))
    (u := 2 * n ^ 2 + 6 * n * d + 3 * d ^ 2)
    (v := 2 * n ^ 2 + 6 * n * d + 6 * d ^ 2) (by positivity) (by positivity)
  · nlinarith only [heq]
  · nlinarith only [heq]

theorem four_term_product_not_isSquare {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ¬IsSquare (n * (n + d) * (n + 2 * d) * (n + 3 * d)) := by
  rintro ⟨q, hq⟩
  exact four_term_product_ne_square hn hd (by simpa only [sq] using hq)

end EulerFour

namespace Erdos672

/-- Euler's theorem in the range-product formulation. -/
theorem apProduct_four_ne_square {n d q : ℕ} (hn : 0 < n) (hd : 0 < d) :
    apProduct n d 4 ≠ q ^ 2 := by
  simpa [apProduct, Finset.prod_range_succ] using
    EulerFour.four_term_product_ne_square (q := q) hn hd

/-- The four-term product cannot be a perfect power with an even exponent. -/
theorem apProduct_four_ne_even_power {n d q l : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hl : Even l) : apProduct n d 4 ≠ q ^ l := by
  obtain ⟨m, rfl⟩ := hl
  intro h
  apply apProduct_four_ne_square (q := q ^ m) hn hd
  simpa only [pow_add, pow_two] using h

end Erdos672
