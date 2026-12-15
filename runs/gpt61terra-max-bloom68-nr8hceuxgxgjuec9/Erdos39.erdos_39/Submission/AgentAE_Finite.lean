import FormalConjecturesUtil
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Finite Sidon sets from rounded real prime logarithms.
This file is independent of `Submission.Spec`. The two-sum assertion includes
repeated summands. It is only a finite theorem, not a proof of Erdős 39.
-/

namespace AgentAE

/-- Distinct positive integers below a common ceiling have logarithms
separated by at least the reciprocal of that ceiling. -/
lemma log_nat_separation {n m R : ℕ} (hn : 0 < n) (hnm : n < m) (hmR : m ≤ R) :
    (1 : ℝ) / R ≤ Real.log (m : ℝ) - Real.log (n : ℝ) := by
  have hm : 0 < m := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmleR : (m : ℝ) ≤ R := by exact_mod_cast hmR
  have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
  have hlog := Real.log_le_sub_one_of_pos (div_pos hnR hmR')
  rw [Real.log_div hnR.ne' hmR'.ne'] at hlog
  have hdiff : (1 : ℝ) / m ≤ 1 - (n : ℝ) / m := by
    rw [div_le_iff₀ hmR']
    field_simp
    linarith
  have hrecip : (1 : ℝ) / R ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hmR' hmleR
  linarith

/-- Equal sums of integer floors force the underlying real two-sums to
be less than two apart. This also permits arbitrary negative band offsets. -/
theorem floor_two_sum_gap {a b c d : ℝ}
    (heq : (⌊a⌋ : ℤ) + ⌊b⌋ = ⌊c⌋ + ⌊d⌋) : |a + b - c - d| < 2 := by
  have ha := Int.floor_le a
  have hb := Int.floor_le b
  have hc := Int.floor_le c
  have hd := Int.floor_le d
  have ha' := Int.lt_floor_add_one a
  have hb' := Int.lt_floor_add_one b
  have hc' := Int.lt_floor_add_one c
  have hd' := Int.lt_floor_add_one d
  have hcast : ((⌊a⌋ : ℤ) : ℝ) + ⌊b⌋ = ((⌊c⌋ : ℤ) : ℝ) + ⌊d⌋ := by
    exact_mod_cast heq
  apply abs_lt.mpr
  constructor <;> linarith

/-- Scale every prime by one shared precision. -/
noncomputable def fixedPrimeLog (Q p : ℕ) : ℕ :=
  ⌊(2 * (Q : ℝ) ^ 2) * Real.log (p : ℝ)⌋₊

lemma scaled_log_nonneg {Q p : ℕ} (hp : 0 < p) :
    0 ≤ (2 * (Q : ℝ) ^ 2) * Real.log (p : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  exact mul_nonneg (by positivity) (Real.log_nonneg hp1)

/-- A rounded two-sum collision on positive integers up to Q forces equality
of their products. This statement does not assume the inputs are prime. -/
theorem fixed_log_sum_forces_product {Q p q r s : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hpQ : p ≤ Q) (hqQ : q ≤ Q) (hrQ : r ≤ Q) (hsQ : s ≤ Q)
    (heq : fixedPrimeLog Q p + fixedPrimeLog Q q =
      fixedPrimeLog Q r + fixedPrimeLog Q s) : p * q = r * s := by
  let a := (2 * (Q : ℝ) ^ 2) * Real.log (p : ℝ)
  let b := (2 * (Q : ℝ) ^ 2) * Real.log (q : ℝ)
  let c := (2 * (Q : ℝ) ^ 2) * Real.log (r : ℝ)
  let d := (2 * (Q : ℝ) ^ 2) * Real.log (s : ℝ)
  have ha0 : 0 ≤ a := scaled_log_nonneg hp
  have hb0 : 0 ≤ b := scaled_log_nonneg hq
  have hc0 : 0 ≤ c := scaled_log_nonneg hr
  have hd0 : 0 ≤ d := scaled_log_nonneg hs
  have ha := Nat.floor_le ha0
  have hb := Nat.floor_le hb0
  have hc := Nat.floor_le hc0
  have hd := Nat.floor_le hd0
  have ha' := Nat.lt_floor_add_one a
  have hb' := Nat.lt_floor_add_one b
  have hc' := Nat.lt_floor_add_one c
  have hd' := Nat.lt_floor_add_one d
  have hcast : (⌊a⌋₊ : ℝ) + ⌊b⌋₊ = (⌊c⌋₊ : ℝ) + ⌊d⌋₊ := by
    exact_mod_cast heq
  have hsmall : -2 < a + b - c - d ∧ a + b - c - d < 2 := by
    constructor <;> linarith
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hlogpq : Real.log ((p * q : ℕ) : ℝ) = Real.log p + Real.log q := by
    rw [Nat.cast_mul, Real.log_mul hpR.ne' hqR.ne']
  have hlogrs : Real.log ((r * s : ℕ) : ℝ) = Real.log r + Real.log s := by
    rw [Nat.cast_mul, Real.log_mul hrR.ne' hsR.ne']
  have hrew : a + b - c - d =
      (2 * (Q : ℝ) ^ 2) * (Real.log ((p * q : ℕ) : ℝ) -
        Real.log ((r * s : ℕ) : ℝ)) := by
    simp only [a, b, c, d, hlogpq, hlogrs]
    ring
  rw [hrew] at hsmall
  have hQ : (0 : ℝ) < Q := by
    have : 0 < Q := lt_of_lt_of_le hp hpQ
    exact_mod_cast this
  have hQsq : (0 : ℝ) < (Q : ℝ) ^ 2 := sq_pos_of_pos hQ
  have hpqQ : p * q ≤ Q * Q := Nat.mul_le_mul hpQ hqQ
  have hrsQ : r * s ≤ Q * Q := Nat.mul_le_mul hrQ hsQ
  have hpqpos : 0 < p * q := Nat.mul_pos hp hq
  have hrspos : 0 < r * s := Nat.mul_pos hr hs
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hl := log_nat_separation hpqpos hlt hrsQ
    have hl' : (1 : ℝ) / ((Q : ℝ) ^ 2) ≤
        Real.log ((r * s : ℕ) : ℝ) - Real.log ((p * q : ℕ) : ℝ) := by
      simpa [Nat.cast_mul, pow_two] using hl
    have hmul := mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2 * (Q : ℝ) ^ 2 by positivity)
    have hid : (2 * (Q : ℝ) ^ 2) * (1 / ((Q : ℝ) ^ 2)) = 2 := by
      field_simp
    rw [hid] at hmul
    linarith [hsmall.1]
  · have hl := log_nat_separation hrspos hgt hpqQ
    have hl' : (1 : ℝ) / ((Q : ℝ) ^ 2) ≤
        Real.log ((p * q : ℕ) : ℝ) - Real.log ((r * s : ℕ) : ℝ) := by
      simpa [Nat.cast_mul, pow_two] using hl
    have hmul := mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2 * (Q : ℝ) ^ 2 by positivity)
    have hid : (2 * (Q : ℝ) ^ 2) * (1 / ((Q : ℝ) ^ 2)) = 2 := by
      field_simp
    rw [hid] at hmul
    linarith [hsmall.2]

/-- The finite set of rounded logarithms of all primes at most Q. -/
noncomputable def fixedPrimeLogSet (Q : ℕ) : Set ℕ :=
  {n | ∃ p : ℕ, p.Prime ∧ p ≤ Q ∧ fixedPrimeLog Q p = n}

/-- A single finite Sidon set; this makes no assertion about gluing stages. -/
theorem fixedPrimeLogSet_sidon (Q : ℕ) : IsSidon (fixedPrimeLogSet Q) := by
  intro a ha b hb c hc d hd heq
  obtain ⟨p, hp, hpQ, rfl⟩ := ha
  obtain ⟨q, hq, hqQ, rfl⟩ := hb
  obtain ⟨r, hr, hrQ, rfl⟩ := hc
  obtain ⟨s, hs, hsQ, rfl⟩ := hd
  have hprod : p * r = q * s :=
    fixed_log_sum_forces_product hp.pos hr.pos hq.pos hs.pos hpQ hrQ hqQ hsQ heq
  have hdvd : p ∣ q * s := hprod ▸ dvd_mul_right p r
  rcases (hp.dvd_mul).1 hdvd with hpq | hps
  · have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1 hpq
    subst q
    have hrs' : r = s := Nat.mul_left_cancel hp.pos hprod
    subst s
    exact Or.inl ⟨rfl, rfl⟩
  · have hps' : p = s := (Nat.prime_dvd_prime_iff_eq hp hs).1 hps
    subst s
    have hprod' : p * r = p * q := by simpa [Nat.mul_comm] using hprod
    have hrq' : r = q := Nat.mul_left_cancel hp.pos hprod'
    subst q
    exact Or.inr ⟨rfl, rfl⟩

/-- In fact the same code is injective on *all* positive integers at most Q. -/
theorem fixedPrimeLog_injective {Q p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpQ : p ≤ Q) (hqQ : q ≤ Q) (heq : fixedPrimeLog Q p = fixedPrimeLog Q q) :
    p = q := by
  apply Nat.mul_self_inj.mp
  apply fixed_log_sum_forces_product hp hp hq hq hpQ hpQ hqQ hqQ
  rw [heq]

/-- No cardinality is lost to rounding, in particular for the primes up to Q. -/
theorem fixedPrimeLog_card_image (Q : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 0 < p ∧ p ≤ Q) :
    (S.image (fixedPrimeLog Q)).card = S.card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq heq
  exact fixedPrimeLog_injective (hS p hp).1 (hS q hq).1 (hS p hp).2 (hS q hq).2 heq

/-- The guarded base-`4B` marker distinguishes one from two active digits. -/
theorem marker_digit_ranges {B x y : ℕ} (hx : x < B) (hy : y < B) :
    B ≤ B + x ∧ B + x < 2 * B ∧
      2 * B ≤ (B + x) + (B + y) ∧ (B + x) + (B + y) < 4 * B := by
  omega

/-- The local inequality behind the matched-carry probability bound. -/
theorem matched_carry_local (t : ℝ) : (1 : ℝ) / 2 ≤ t ^ 2 + (1 - t) ^ 2 := by
  nlinarith [sq_nonneg (2 * t - 1)]

#print axioms floor_two_sum_gap
#print axioms fixedPrimeLogSet_sidon
#print axioms fixedPrimeLog_card_image
#print axioms marker_digit_ranges
#print axioms matched_carry_local

end AgentAE
