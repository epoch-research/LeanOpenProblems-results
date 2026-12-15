import Submission.Spec

/-!
# Rational approximant sieves for Erdős problem 972

Elementary, machine-checked identities behind the rational-approximant strategy.
The accompanying analytic obstruction is stated separately; this file does not
settle the infinitude or disproof question.
-/

namespace Erdos972.ApproximantSieve

/-- The real floor of a nonnegative rational multiple is Euclidean division. -/
theorem rational_floor (a b p : ℕ) :
    ⌊((a : ℝ) / (b : ℝ)) * (p : ℝ)⌋₊ = (a * p) / b := by
  rw [div_mul_eq_mul_div, ← Nat.cast_mul, Nat.floor_div_natCast, Nat.floor_natCast]

/-- If `d` divides the numerator and is coprime to the denominator, detecting
`d` in the Euclidean remainder is exactly detecting `d` in the output. -/
theorem divisor_floor_iff_divisor_remainder (a b p d : ℕ)
    (ha : d ∣ a) (hb : d.Coprime b) :
    d ∣ ⌊((a : ℝ) / (b : ℝ)) * (p : ℝ)⌋₊ ↔ d ∣ (a * p) % b := by
  rw [rational_floor]
  have hap : d ∣ a * p := dvd_mul_of_dvd_left ha p
  have hsum : d ∣ b * ((a * p) / b) + (a * p) % b := by
    rw [Nat.div_add_mod]
    exact hap
  constructor
  · intro hq
    have hbq : d ∣ b * ((a * p) / b) := dvd_mul_of_dvd_right hq b
    exact (Nat.dvd_add_iff_right hbq).2 hsum
  · intro hr
    have hbq : d ∣ b * ((a * p) / b) := (Nat.dvd_add_iff_left hr).2 hsum
    exact hb.dvd_of_dvd_mul_left hbq

/-- When two rational approximants yield the same floor, their remainder
sieves for the same `d` are identical, not independent. -/
theorem synchronized_remainders_iff (a b c e p d : ℕ)
    (hda : d ∣ a) (hdb : d.Coprime b)
    (hdc : d ∣ c) (hde : d.Coprime e)
    (hfloor : ⌊((a : ℝ) / (b : ℝ)) * (p : ℝ)⌋₊ =
      ⌊((c : ℝ) / (e : ℝ)) * (p : ℝ)⌋₊) :
    d ∣ (a * p) % b ↔ d ∣ (c * p) % e := by
  rw [← divisor_floor_iff_divisor_remainder a b p d hda hdb,
      ← divisor_floor_iff_divisor_remainder c e p d hdc hde, hfloor]

/-- One-sided approximation from above preserves the floor even at zero
remainder, provided the perturbation at `p` is less than `1/b`. -/
theorem floor_stable_from_below (a b p : ℕ) (α : ℝ) (hb : 0 < b)
    (ha : (a : ℝ) / (b : ℝ) ≤ α)
    (hd : (α - (a : ℝ) / (b : ℝ)) * (p : ℝ) < 1 / (b : ℝ)) :
    ⌊α * (p : ℝ)⌋₊ = (a * p) / b := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hratio : (a : ℝ) / (b : ℝ) * (b : ℝ) = a := by
    field_simp
  have hdiv : (b : ℝ) * (((a * p) / b : ℕ) : ℝ) +
      (((a * p) % b : ℕ) : ℝ) = (a : ℝ) * (p : ℝ) := by
    exact_mod_cast Nat.div_add_mod (a * p) b
  have hrem : (((a * p) % b : ℕ) : ℝ) + 1 ≤ b := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.mod_lt (a * p) hb))
  have hrem0 : (0 : ℝ) ≤ (((a * p) % b : ℕ) : ℝ) := by positivity
  have hδ : (α - (a : ℝ) / (b : ℝ)) * (p : ℝ) * (b : ℝ) < 1 := by
    exact (lt_div_iff₀ hbr).mp hd
  have hα0 : (0 : ℝ) ≤ α := le_trans (by positivity) ha
  have hαp : 0 ≤ α * (p : ℝ) := mul_nonneg hα0 (by positivity)
  apply (Nat.floor_eq_iff hαp).2
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show (0 : ℝ) ≤ p by positivity)]

/-- A one-sided approximation with the displayed error preserves every floor
on a prescribed finite initial block. -/
theorem floors_stable_on_initial_block (a b H : ℕ) (α : ℝ) (hb : 0 < b)
    (ha : (a : ℝ) / (b : ℝ) ≤ α)
    (hd : α - (a : ℝ) / (b : ℝ) < (1 / (b : ℝ)) / ((H : ℝ) + 1)) :
    ∀ p ≤ H, ⌊α * (p : ℝ)⌋₊ = (a * p) / b := by
  intro p hp
  apply floor_stable_from_below a b p α hb ha
  have hp' : (p : ℝ) ≤ (H : ℝ) + 1 := by
    have hp'' : (p : ℝ) ≤ H := by exact_mod_cast hp
    linarith
  have hH : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  have hδ : (α - (a : ℝ) / (b : ℝ)) * ((H : ℝ) + 1) < 1 / (b : ℝ) :=
    (lt_div_iff₀ hH).mp hd
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr ha)) hδ

/-- For any noninteger reduced rational slope, arbitrarily large prime inputs
have remainder one. The corresponding output is coprime to the numerator, so
no divisor of the numerator can certify compositeness there. This uses
Dirichlet's theorem, not a prime-pair conjecture. -/
theorem arbitrarily_large_numerator_sieve_survivors (a b N : ℕ)
    (hb : 1 < b) (hab : a.Coprime b) :
    ∃ p > N, p.Prime ∧ (a * p) % b = 1 ∧ ((a * p) / b).Coprime a := by
  have hb0 : b ≠ 0 := by omega
  have : NeZero b := ⟨hb0⟩
  let t : ℕ := ((a : ZMod b)⁻¹).val
  have hat : a * t ≡ 1 [MOD b] := by
    apply (ZMod.natCast_eq_natCast_iff (a * t) 1 b).1
    simpa only [t, Nat.cast_one, Nat.cast_mul] using (ZMod.mul_val_inv hab)
  have ht : t.Coprime b := by
    apply Nat.coprime_of_mul_modEq_one a
    simpa only [mul_comm] using hat
  obtain ⟨p, hpN, hpp, hpt⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N hb0 ht
  have hrmod : a * p ≡ 1 [MOD b] := (hpt.mul_left a).trans hat
  have hr : (a * p) % b = 1 := by
    have heq : (a * p) % b = 1 % b := hrmod
    simpa [Nat.mod_eq_of_lt hb] using heq
  refine ⟨p, hpN, hpp, hr, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have hq : Nat.gcd ((a * p) / b) a ∣ (a * p) / b := Nat.gcd_dvd_left _ _
  have ha : Nat.gcd ((a * p) / b) a ∣ a := Nat.gcd_dvd_right _ _
  have hbq : Nat.gcd ((a * p) / b) a ∣ b * ((a * p) / b) :=
    dvd_mul_of_dvd_right hq b
  have hap : Nat.gcd ((a * p) / b) a ∣ a * p := dvd_mul_of_dvd_left ha p
  have hsum : b * ((a * p) / b) + 1 = a * p := by
    simpa only [hr] using Nat.div_add_mod (a * p) b
  exact (Nat.dvd_add_iff_right hbq).2 (hsum.symm ▸ hap)

/-- For a rational slope in `[1,2)`, every prescribed finite output sieve
has arbitrarily large prime-input survivors. Here `M` can be the product of all
auxiliary primes in any proposed covering: taking `p ≡ 1 (mod 2*b*M)` makes
the output congruent to `1 (mod 2*a*M)`. This is an elementary progression,
not an assumption that the output is prime. -/
theorem arbitrary_finite_sieve_survivors_one_to_two (a b M N : ℕ)
    (hb : 0 < b) (hM : 0 < M) (hlo : b ≤ a) (hhi : a < 2 * b) :
    ∃ p > N, p.Prime ∧ ∃ k : ℕ, p = 1 + 2 * b * M * k ∧
      ⌊((a : ℝ) / (b : ℝ)) * (p : ℝ)⌋₊ = 1 + 2 * a * M * k ∧
      (⌊((a : ℝ) / (b : ℝ)) * (p : ℝ)⌋₊).Coprime (2 * a * M) := by
  have hmod0 : 2 * b * M ≠ 0 := by positivity
  obtain ⟨p, hpp, hpN, hmod⟩ := Nat.exists_prime_gt_modEq_one N hmod0
  have ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add hpp.one_lt.le).1 hmod.symm
  have hfloor : ⌊((a : ℝ) / (b : ℝ)) * (p : ℝ)⌋₊ = 1 + 2 * a * M * k := by
    rw [rational_floor, hk]
    have hdiv : a / b = 1 := Nat.div_eq_of_lt_le (by simpa using hlo) (by simpa using hhi)
    rw [show a * (1 + 2 * b * M * k) = a + b * (2 * a * M * k) by ring,
      Nat.add_mul_div_left _ _ hb, hdiv]
  refine ⟨p, hpN, hpp, k, hk, hfloor, ?_⟩
  rw [hfloor, show 1 + 2 * a * M * k = 1 + k * (2 * a * M) by ring,
    Nat.coprime_add_mul_right_left]
  simp

/-- A finite, stable-block version: once the reference numerator and the
auxiliary divisor set are fixed, there is a finite horizon such that every
sufficiently close slope from above has an uncovered prime input in that block.
The theorem does not assert that the surviving output is prime. -/
theorem finite_stable_block_sieve_obstruction (a b M N : ℕ)
    (hb : 0 < b) (hM : 0 < M) (hlo : b ≤ a) (hhi : a < 2 * b) :
    ∃ H > N, ∀ α : ℝ, (a : ℝ) / (b : ℝ) ≤ α →
      α - (a : ℝ) / (b : ℝ) < (1 / (b : ℝ)) / ((H : ℝ) + 1) →
      ∃ p, N < p ∧ p ≤ H ∧ p.Prime ∧ (⌊α * (p : ℝ)⌋₊).Coprime (2 * a * M) := by
  obtain ⟨p, hpN, hp, k, hpk, hfloor, hcop⟩ :=
    arbitrary_finite_sieve_survivors_one_to_two a b M N hb hM hlo hhi
  refine ⟨p, hpN, ?_⟩
  intro α ha hd
  refine ⟨p, hpN, le_rfl, hp, ?_⟩
  have hstable := floors_stable_on_initial_block a b p α hb ha hd p le_rfl
  rw [hstable, ← rational_floor a b p]
  exact hcop

/-- An explicit irrational slope for the numerical test case `210/101`. -/
noncomputable def exampleAlpha : ℝ := (210 : ℝ) / 101 + Real.sqrt 2 / 1000000

/-- Its irrationality and its proximity to `210/101` are sufficient to
preserve all floors through 151. -/
theorem exampleAlpha_bounds :
    Irrational exampleAlpha ∧ (210 : ℝ) / 101 ≤ exampleAlpha ∧
      exampleAlpha - (210 : ℝ) / 101 < (1 / (101 : ℝ)) / (151 + 1) := by
  have hirr : Irrational (Real.sqrt 2 / ((1000000 : ℚ) : ℝ)) :=
    irrational_sqrt_two.div_ratCast (by norm_num)
  have hadd := hirr.ratCast_add ((210 : ℚ) / 101)
  have hirr' : Irrational exampleAlpha := by
    convert hadd using 1
    norm_num [exampleAlpha]
  have hsqrt0 : 0 < Real.sqrt 2 := by positivity
  have hsqrt2 : Real.sqrt 2 < 2 := by
    have hsquare : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  refine ⟨hirr', ?_, ?_⟩ <;> dsimp [exampleAlpha] <;> norm_num <;> linarith

/-- One surviving remainder yields a composite output `17²`, while another
yields the prime output 313. Thus survival is neither compositeness nor
primality, even for a fixed irrational slope. -/
theorem explicit_survivors :
    Irrational exampleAlpha ∧ 1 < exampleAlpha ∧
      (139 : ℕ).Prime ∧ (151 : ℕ).Prime ∧ (313 : ℕ).Prime ∧
      (210 * 139) % 101 = 1 ∧ (210 * 151) % 101 = 97 ∧
      ⌊exampleAlpha * (139 : ℝ)⌋₊ = 17 ^ 2 ∧
      ⌊exampleAlpha * (151 : ℝ)⌋₊ = 313 := by
  obtain ⟨hirr, hlo, hδ⟩ := exampleAlpha_bounds
  have hf := floors_stable_on_initial_block 210 101 151 exampleAlpha (by norm_num) hlo hδ
  have h139 := hf 139 (by norm_num)
  have h151 := hf 151 (by norm_num)
  have hα : 1 < exampleAlpha := by linarith [show (1 : ℝ) < 210 / 101 by norm_num]
  refine ⟨hirr, hα, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num at h139 ⊢
    exact h139
  · norm_num at h151
    exact h151

/-- The same concrete irrational slope witnesses one surviving composite output
and one actual element of the problem's prime set. -/
theorem explicit_primeSet_behavior :
    (151 : ℕ) ∈ Erdos972.primeSet exampleAlpha ∧
      (139 : ℕ) ∉ Erdos972.primeSet exampleAlpha := by
  obtain ⟨_, _, _, hp151, hp313, _, _, h139, h151⟩ := explicit_survivors
  constructor
  · change (151 : ℕ).Prime ∧ (⌊exampleAlpha * (151 : ℝ)⌋₊).Prime
    rw [h151]
    exact ⟨hp151, hp313⟩
  · rintro ⟨_, hq⟩
    norm_num only [Nat.cast_ofNat] at hq
    rw [h139] at hq
    norm_num at hq

/-- A second explicit irrational example, now with slope in `(1,2)`. -/
noncomputable def exampleAlphaOneToTwo : ℝ :=
  (210 : ℝ) / 149 + Real.sqrt 2 / 100000000

/-- Proximity of the second example preserves all floors through 1789. -/
theorem exampleAlphaOneToTwo_bounds :
    Irrational exampleAlphaOneToTwo ∧ 1 < exampleAlphaOneToTwo ∧
      exampleAlphaOneToTwo < 2 ∧ (210 : ℝ) / 149 ≤ exampleAlphaOneToTwo ∧
      exampleAlphaOneToTwo - (210 : ℝ) / 149 < (1 / (149 : ℝ)) / (1789 + 1) := by
  have hirr : Irrational (Real.sqrt 2 / ((100000000 : ℚ) : ℝ)) :=
    irrational_sqrt_two.div_ratCast (by norm_num)
  have hadd := hirr.ratCast_add ((210 : ℚ) / 149)
  have hirr' : Irrational exampleAlphaOneToTwo := by
    convert hadd using 1
    norm_num [exampleAlphaOneToTwo]
  have hsqrt0 : 0 < Real.sqrt 2 := by positivity
  have hsqrt2 : Real.sqrt 2 < 2 := by
    have hsquare : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  refine ⟨hirr', ?_, ?_, ?_, ?_⟩ <;> dsimp [exampleAlphaOneToTwo] <;> norm_num <;> linarith

/-- Two prime inputs in the same remainder class and in the explicit escaping
progression: one output is `41²`, the other is prime. Both outputs are coprime
to the numerator and to 2. -/
theorem same_remainder_prime_and_composite :
    Irrational exampleAlphaOneToTwo ∧ 1 < exampleAlphaOneToTwo ∧
      exampleAlphaOneToTwo < 2 ∧ (1193 : ℕ).Prime ∧ (1789 : ℕ).Prime ∧
      (2521 : ℕ).Prime ∧ (210 * 1193) % 149 = 61 ∧ (210 * 1789) % 149 = 61 ∧
      ⌊exampleAlphaOneToTwo * (1193 : ℝ)⌋₊ = 41 ^ 2 ∧
      ⌊exampleAlphaOneToTwo * (1789 : ℝ)⌋₊ = 2521 ∧
      (⌊exampleAlphaOneToTwo * (1193 : ℝ)⌋₊).Coprime 420 ∧
      (⌊exampleAlphaOneToTwo * (1789 : ℝ)⌋₊).Coprime 420 := by
  obtain ⟨hirr, hαlo, hαhi, hlo, hδ⟩ := exampleAlphaOneToTwo_bounds
  have hf := floors_stable_on_initial_block 210 149 1789 exampleAlphaOneToTwo
    (by norm_num) hlo hδ
  have h1193 := hf 1193 (by norm_num)
  have h1789 := hf 1789 (by norm_num)
  norm_num at h1193 h1789
  refine ⟨hirr, hαlo, hαhi, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, h1789, ?_, ?_⟩
  · norm_num
    exact h1193
  · rw [h1193]
    norm_num
  · rw [h1789]
    norm_num

set_option maxHeartbeats 800000 in
/-- Two approximants cannot be independent while both have half the universal
stability margin through `H` and denominators at most `H`: they must be the
same rational. This is a quantitative Farey-separation obstruction. -/
theorem stable_approximants_unique (a b c d H : ℕ) (α : ℝ)
    (hb : 0 < b) (hd : 0 < d) (hH : 0 < H) (hbH : b ≤ H) (hdH : d ≤ H)
    (h1 : |α - (a : ℝ) / (b : ℝ)| < 1 / (2 * (b : ℝ) * (H : ℝ)))
    (h2 : |α - (c : ℝ) / (d : ℝ)| < 1 / (2 * (d : ℝ) * (H : ℝ))) :
    (a : ℝ) / (b : ℝ) = (c : ℝ) / (d : ℝ) := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hbH' : (b : ℝ) ≤ H := by exact_mod_cast hbH
  have hdH' : (d : ℝ) ≤ H := by exact_mod_cast hdH
  have h1hi : (α - (a : ℝ) / b) * (2 * (b : ℝ) * H) < 1 :=
    (lt_div_iff₀ (by positivity)).mp (abs_lt.mp h1).2
  have h1lo : -(α - (a : ℝ) / b) * (2 * (b : ℝ) * H) < 1 :=
    (lt_div_iff₀ (by positivity)).mp (by linarith [(abs_lt.mp h1).1])
  have h2hi : (α - (c : ℝ) / d) * (2 * (d : ℝ) * H) < 1 :=
    (lt_div_iff₀ (by positivity)).mp (abs_lt.mp h2).2
  have h2lo : -(α - (c : ℝ) / d) * (2 * (d : ℝ) * H) < 1 :=
    (lt_div_iff₀ (by positivity)).mp (by linarith [(abs_lt.mp h2).1])
  have hid1 : (α - (a : ℝ) / b) * (2 * (b : ℝ) * H) =
      2 * H * (α * b - a) := by field_simp
  have hid2 : (α - (c : ℝ) / d) * (2 * (d : ℝ) * H) =
      2 * H * (α * d - c) := by field_simp
  rw [hid1] at h1hi
  rw [show -(α - (a : ℝ) / b) * (2 * (b : ℝ) * H) =
      -((α - (a : ℝ) / b) * (2 * (b : ℝ) * H)) by ring, hid1] at h1lo
  rw [hid2] at h2hi
  rw [show -(α - (c : ℝ) / d) * (2 * (d : ℝ) * H) =
      -((α - (c : ℝ) / d) * (2 * (d : ℝ) * H)) by ring, hid2] at h2lo
  have h1hd := mul_lt_mul_of_pos_right h1hi hdpos
  have h1ld := mul_lt_mul_of_pos_right h1lo hdpos
  have h2hb := mul_lt_mul_of_pos_right h2hi hbpos
  have h2lb := mul_lt_mul_of_pos_right h2lo hbpos
  have hlow : -1 < (a : ℝ) * d - (c : ℝ) * b := by
    by_contra hh
    have hmul := mul_le_mul_of_nonneg_left (show (a : ℝ) * d - (c : ℝ) * b ≤ -1 by linarith)
      (show 0 ≤ 2 * (H : ℝ) by positivity)
    nlinarith [h1hd, h2lb]
  have hhigh : (a : ℝ) * d - (c : ℝ) * b < 1 := by
    by_contra hh
    have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ (a : ℝ) * d - (c : ℝ) * b by linarith)
      (show 0 ≤ 2 * (H : ℝ) by positivity)
    nlinarith [h1ld, h2hb]
  have hcross : a * d = c * b := by
    by_contra hh
    rcases lt_or_gt_of_ne hh with hlt | hgt
    · have ht : (a : ℝ) * d + 1 ≤ (c : ℝ) * b := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · have ht : (c : ℝ) * b + 1 ≤ (a : ℝ) * d := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
  apply (div_eq_div_iff (ne_of_gt hbpos) (ne_of_gt hdpos)).2
  exact_mod_cast hcross

end Erdos972.ApproximantSieve

