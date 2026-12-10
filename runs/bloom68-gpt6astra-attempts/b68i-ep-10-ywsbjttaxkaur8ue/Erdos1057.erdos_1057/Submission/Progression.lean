import Submission.Carmichael

/-!
# Finite progression bounds for Carmichael multiples

All cutoffs `X`, divisors `d`, and moduli in this file are natural numbers.
`counted X` contains precisely the Carmichael numbers `n ≤ X`; `multiples X d`
also imposes `d ∣ n`. The integer bounds use natural-number division (floor).

A divisor of a Carmichael number is coprime to its Carmichael-function value.
Its cofactor lies in the inverse residue, not necessarily the identity residue.
Counting is by an injective *progression index*, never by reducing modulo the
modulus. The general bound retains its endpoint `+1`.

This file proves finite estimates only, and does not assert a counting asymptotic.
-/

namespace CarmichaelProgression

open scoped BigOperators

/-- Carmichael numbers at a natural cutoff, including the upper endpoint. -/
noncomputable def counted (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X + 1)).filter IsCarmichael

/-- The Carmichael numbers at cutoff `X` that are multiples of `d`. -/
noncomputable def multiples (X d : ℕ) : Finset ℕ := by
  classical
  exact (counted X).filter (fun n => d ∣ n)

@[simp] theorem mem_counted {n X : ℕ} :
    n ∈ counted X ↔ n ≤ X ∧ IsCarmichael n := by
  classical
  simp [counted]

@[simp] theorem mem_multiples {n X d : ℕ} :
    n ∈ multiples X d ↔ n ≤ X ∧ IsCarmichael n ∧ d ∣ n := by
  classical
  simp [multiples, and_assoc]

/-- Lambda is positive at every positive natural argument. -/
theorem carmichael_pos {d : ℕ} (hd : 0 < d) :
    0 < ArithmeticFunction.carmichael d :=
  Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient d)
    (Nat.totient_pos.mpr hd)

/-- Lambda of any divisor divides the predecessor of a Carmichael number. -/
theorem carmichael_dvd_sub_one_of_dvd {n d : ℕ}
    (hn : IsCarmichael n) (hd : d ∣ n) :
    ArithmeticFunction.carmichael d ∣ n - 1 :=
  (ArithmeticFunction.carmichael_dvd hd).trans
    ((CarmichaelCertificates.iff_carmichael_dvd n).mp hn).2.2

/-- The exact inverse-cofactor equation; no separate positivity assumption on
`d` is needed, since it divides the positive Carmichael number `n`. -/
theorem divisor_mul_cofactor_modEq_one {n d : ℕ}
    (hn : IsCarmichael n) (hd : d ∣ n) :
    d * (n / d) ≡ 1 [MOD ArithmeticFunction.carmichael d] := by
  rw [Nat.mul_div_cancel' hd]
  exact ((Nat.modEq_iff_dvd' (CarmichaelCertificates.gt_one hn).le).mpr
    (carmichael_dvd_sub_one_of_dvd hn hd)).symm

/-- In particular, `gcd(d, λ(d)) = 1` for every Carmichael divisor `d`. -/
theorem divisor_coprime_carmichael {n d : ℕ}
    (hn : IsCarmichael n) (hd : d ∣ n) :
    d.Coprime (ArithmeticFunction.carmichael d) :=
  Nat.coprime_of_mul_modEq_one (n / d) (divisor_mul_cofactor_modEq_one hn hd)

/-- Canonical inverse residue, represented by a natural number. It is an inverse
when `d.Coprime (ArithmeticFunction.carmichael d)`; otherwise no such claim is made. -/
noncomputable def inverseResidue (d : ℕ) : ℕ :=
  ((d : ZMod (ArithmeticFunction.carmichael d))⁻¹).val

/-- For `d > 0`, the canonical inverse representative is below `λ(d)`, even
for the modulus-one case. -/
theorem inverseResidue_lt {d : ℕ} (hd : 0 < d) :
    inverseResidue d < ArithmeticFunction.carmichael d := by
  let : NeZero (ArithmeticFunction.carmichael d) := ⟨(carmichael_pos hd).ne'⟩
  exact ZMod.val_lt _

/-- The canonical representative satisfies the inverse equation under coprimality. -/
theorem inverseResidue_spec {d : ℕ}
    (hc : d.Coprime (ArithmeticFunction.carmichael d)) :
    d * inverseResidue d ≡ 1 [MOD ArithmeticFunction.carmichael d] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_mul, Nat.cast_one, inverseResidue] using ZMod.mul_val_inv hc

/-- Every Carmichael multiple of `d` has its cofactor in the same inverse residue. -/
theorem cofactor_modEq_inverseResidue {n d : ℕ}
    (hn : IsCarmichael n) (hd : d ∣ n) :
    n / d ≡ inverseResidue d [MOD ArithmeticFunction.carmichael d] := by
  have hc := divisor_coprime_carmichael hn hd
  exact Nat.ModEq.cancel_left_of_coprime hc.symm
    ((divisor_mul_cofactor_modEq_one hn hd).trans (inverseResidue_spec hc).symm)

/-- The inverse representative is unique among representatives below `λ(d)`. -/
theorem inverseResidue_unique {d r : ℕ}
    (hc : d.Coprime (ArithmeticFunction.carmichael d)) (hd : 0 < d)
    (hr : r < ArithmeticFunction.carmichael d)
    (hinv : d * r ≡ 1 [MOD ArithmeticFunction.carmichael d]) :
    r = inverseResidue d := by
  exact (Nat.ModEq.cancel_left_of_coprime hc.symm
    (hinv.trans (inverseResidue_spec hc).symm)).eq_of_lt_of_lt hr (inverseResidue_lt hd)

/-- Two Carmichael multiples of a fixed divisor have congruent cofactors. -/
theorem cofactors_modEq {n m d : ℕ}
    (hn : IsCarmichael n) (hdn : d ∣ n)
    (hm : IsCarmichael m) (hdm : d ∣ m) :
    n / d ≡ m / d [MOD ArithmeticFunction.carmichael d] :=
  (cofactor_modEq_inverseResidue hn hdn).trans
    (cofactor_modEq_inverseResidue hm hdm).symm

/-- Equal progression indices imply equal Carmichael multiples. In contrast,
reducing the cofactor modulo lambda alone is not an injective counting map. -/
theorem progression_index_injective {n m d : ℕ}
    (hn : IsCarmichael n) (hdn : d ∣ n)
    (hm : IsCarmichael m) (hdm : d ∣ m)
    (hindex : n / (d * ArithmeticFunction.carmichael d) =
      m / (d * ArithmeticFunction.carmichael d)) : n = m := by
  have hmod : (n / d) % ArithmeticFunction.carmichael d =
      (m / d) % ArithmeticFunction.carmichael d := cofactors_modEq hn hdn hm hdm
  have hquot : (n / d) / ArithmeticFunction.carmichael d =
      (m / d) / ArithmeticFunction.carmichael d := by
    simpa only [Nat.div_div_eq_div_mul] using hindex
  have hcofactor : n / d = m / d := by
    have hn' := Nat.div_add_mod (n / d) (ArithmeticFunction.carmichael d)
    have hm' := Nat.div_add_mod (m / d) (ArithmeticFunction.carmichael d)
    rw [hquot, hmod] at hn'
    exact hn'.symm.trans hm'
  calc
    n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
    _ = d * (m / d) := congrArg (d * ·) hcofactor
    _ = m := Nat.mul_div_cancel' hdm

/-- Exact finite divisor bound with its endpoint term. The quotient on the right
is natural-number division. The `d > 0` assumption is explicit for use in sums. -/
theorem card_multiples_le (X : ℕ) {d : ℕ} (_hd : 0 < d) :
    (multiples X d).card ≤ 1 + X / (d * ArithmeticFunction.carmichael d) := by
  classical
  have h := Finset.card_le_card_of_injOn
    (s := multiples X d)
    (t := Finset.range (X / (d * ArithmeticFunction.carmichael d) + 1))
    (fun n => n / (d * ArithmeticFunction.carmichael d))
    (fun n hn => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_multiples.mp hn).1)))
    (fun n hn m hm heq => progression_index_injective
      (mem_multiples.mp hn).2.1 (mem_multiples.mp hn).2.2
      (mem_multiples.mp hm).2.1 (mem_multiples.mp hm).2.2 heq)
  simpa only [Finset.card_range, Nat.add_comm] using h

/-- Real-valued form, with an explicitly cast natural denominator. -/
theorem card_multiples_le_real (X : ℕ) {d : ℕ} (hd : 0 < d) :
    ((multiples X d).card : ℝ) ≤
      1 + (X : ℝ) / (d * ArithmeticFunction.carmichael d : ℕ) := by
  calc
    ((multiples X d).card : ℝ) ≤
        ((1 + X / (d * ArithmeticFunction.carmichael d) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_multiples_le X hd)
    _ ≤ 1 + (X : ℝ) / (d * ArithmeticFunction.carmichael d : ℕ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        add_le_add (le_refl (1 : ℝ))
          (Nat.cast_div_le (α := ℝ) (m := X)
            (n := d * ArithmeticFunction.carmichael d))

/-- A prime divisor cannot be the whole Carmichael number, so its cofactor
is strictly greater than one. This excludes the initial progression point. -/
theorem prime_cofactor_gt_one {n p : ℕ}
    (hn : IsCarmichael n) (hp : p.Prime) (hpn : p ∣ n) : 1 < n / p := by
  have hnpos : 0 < n := lt_trans Nat.zero_lt_one (CarmichaelCertificates.gt_one hn)
  have hmpos := Nat.div_pos (Nat.le_of_dvd hnpos hpn) hp.pos
  have hmne : n / p ≠ 1 := by
    intro hm
    have hnp : n = p := by
      calc
        n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
        _ = p := by rw [hm, mul_one]
    apply CarmichaelCertificates.not_prime hn
    rwa [hnp]
  omega

/-- For a prime divisor the inverse residue is the identity residue modulo
`p - 1`, including the modulus-one case `p = 2`. -/
theorem prime_cofactor_modEq_one {n p : ℕ}
    (hn : IsCarmichael n) (hp : p.Prime) (hpn : p ∣ n) :
    n / p ≡ 1 [MOD p - 1] := by
  have h := divisor_mul_cofactor_modEq_one hn hpn
  rw [CarmichaelCertificates.carmichael_prime hp] at h
  have hpmod : p ≡ 1 [MOD p - 1] :=
    ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr (dvd_refl (p - 1))).symm
  simpa only [one_mul] using (hpmod.mul_right (n / p)).symm.trans h

/-- The prime progression has a strictly positive integer index. -/
theorem prime_progression_index_pos {n p : ℕ}
    (hn : IsCarmichael n) (hp : p.Prime) (hpn : p ∣ n) :
    0 < (n / p - 1) / (p - 1) := by
  have hsub := Nat.sub_pos_of_lt (prime_cofactor_gt_one hn hp hpn)
  have hdvd := (prime_cofactor_modEq_one hn hp hpn).symm.dvd'
  exact Nat.div_pos (Nat.le_of_dvd hsub hdvd) (Nat.sub_pos_of_lt hp.one_lt)

/-- The positive prime progression index also recovers the original multiple. -/
theorem prime_progression_index_injective {n m p : ℕ}
    (hn : IsCarmichael n) (hpn : p ∣ n)
    (hm : IsCarmichael m) (hpm : p ∣ m) (hp : p.Prime)
    (hindex : (n / p - 1) / (p - 1) = (m / p - 1) / (p - 1)) : n = m := by
  have hsub : n / p - 1 = m / p - 1 := by
    calc
      n / p - 1 = (p - 1) * ((n / p - 1) / (p - 1)) :=
        (Nat.mul_div_cancel' (prime_cofactor_modEq_one hn hp hpn).symm.dvd').symm
      _ = (p - 1) * ((m / p - 1) / (p - 1)) := congrArg ((p - 1) * ·) hindex
      _ = m / p - 1 :=
        Nat.mul_div_cancel' (prime_cofactor_modEq_one hm hp hpm).symm.dvd'
  have hcofactor : n / p = m / p := by
    have := prime_cofactor_gt_one hn hp hpn
    have := prime_cofactor_gt_one hm hp hpm
    omega
  calc
    n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
    _ = p * (m / p) := congrArg (p * ·) hcofactor
    _ = m := Nat.mul_div_cancel' hpm

/-- The sharper exact integer bound for a prime divisor. Subtraction and
both divisions on the right are in `ℕ`, so the estimate also covers `X < p`. -/
theorem card_multiples_prime_le_exact (X : ℕ) {p : ℕ} (hp : p.Prime) :
    (multiples X p).card ≤ (X / p - 1) / (p - 1) := by
  classical
  have h := Finset.card_le_card_of_injOn
    (s := multiples X p) (t := Finset.Icc 1 ((X / p - 1) / (p - 1)))
    (fun n => (n / p - 1) / (p - 1))
    (fun n hn => Finset.mem_Icc.mpr
      ⟨Nat.succ_le_iff.mpr (prime_progression_index_pos
        (mem_multiples.mp hn).2.1 hp (mem_multiples.mp hn).2.2),
        Nat.div_le_div_right (Nat.sub_le_sub_right
          (Nat.div_le_div_right (mem_multiples.mp hn).1) 1)⟩)
    (fun n hn m hm heq => prime_progression_index_injective
      (mem_multiples.mp hn).2.1 (mem_multiples.mp hn).2.2
      (mem_multiples.mp hm).2.1 (mem_multiples.mp hm).2.2 hp heq)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel_right] using h

/-- Endpoint-free prime-divisor bound, in natural-number division. -/
theorem card_multiples_prime_le (X : ℕ) {p : ℕ} (hp : p.Prime) :
    (multiples X p).card ≤ X / (p * (p - 1)) := by
  calc
    (multiples X p).card ≤ (X / p - 1) / (p - 1) :=
      card_multiples_prime_le_exact X hp
    _ ≤ (X / p) / (p - 1) := Nat.div_le_div_right (Nat.sub_le _ _)
    _ = X / (p * (p - 1)) := Nat.div_div_eq_div_mul _ _ _

/-- Real prime-divisor bound without `+1`; the predecessor is formed in `ℕ`
before the whole denominator is cast to `ℝ`. -/
theorem card_multiples_prime_le_real (X : ℕ) {p : ℕ} (hp : p.Prime) :
    ((multiples X p).card : ℝ) ≤ (X : ℝ) / (p * (p - 1) : ℕ) :=
  (Nat.cast_le.mpr (card_multiples_prime_le X hp)).trans Nat.cast_div_le

/-- A finite divisor cover only overcounts. The selected divisor may depend on
`n`; neither uniqueness nor pairwise disjointness is required. -/
theorem card_le_sum_multiples_of_cover {X : ℕ} {S D : Finset ℕ}
    (hS : S ⊆ counted X) (hcover : ∀ n ∈ S, ∃ d ∈ D, d ∣ n) :
    S.card ≤ ∑ d ∈ D, (multiples X d).card := by
  classical
  have hsub : S ⊆ D.biUnion (multiples X) := by
    intro n hn
    obtain ⟨d, hd, hdn⟩ := hcover n hn
    have hn' := mem_counted.mp (hS hn)
    exact Finset.mem_biUnion.mpr ⟨d, hd, mem_multiples.mpr ⟨hn'.1, hn'.2, hdn⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Natural finite-cover bound: one endpoint per possible positive divisor. -/
theorem card_le_divisor_sum_of_cover {X : ℕ} {S D : Finset ℕ}
    (hS : S ⊆ counted X) (hcover : ∀ n ∈ S, ∃ d ∈ D, d ∣ n)
    (hD : ∀ d ∈ D, 0 < d) :
    S.card ≤ D.card + ∑ d ∈ D, X / (d * ArithmeticFunction.carmichael d) := by
  calc
    S.card ≤ ∑ d ∈ D, (multiples X d).card := card_le_sum_multiples_of_cover hS hcover
    _ ≤ ∑ d ∈ D, (1 + X / (d * ArithmeticFunction.carmichael d)) :=
      Finset.sum_le_sum (fun d hd => card_multiples_le X (hD d hd))
    _ = D.card + ∑ d ∈ D, X / (d * ArithmeticFunction.carmichael d) := by
      simp [Finset.sum_add_distrib]

/-- Real finite-cover bound, retaining the exact lambda weight for each divisor. -/
theorem card_le_divisor_sum_of_cover_real {X : ℕ} {S D : Finset ℕ}
    (hS : S ⊆ counted X) (hcover : ∀ n ∈ S, ∃ d ∈ D, d ∣ n)
    (hD : ∀ d ∈ D, 0 < d) :
    (S.card : ℝ) ≤ (D.card : ℝ) +
      ∑ d ∈ D, (X : ℝ) / (d * ArithmeticFunction.carmichael d : ℕ) := by
  calc
    (S.card : ℝ) ≤ ∑ d ∈ D, ((multiples X d).card : ℝ) := by
      exact_mod_cast card_le_sum_multiples_of_cover hS hcover
    _ ≤ ∑ d ∈ D, (1 + (X : ℝ) / (d * ArithmeticFunction.carmichael d : ℕ)) :=
      Finset.sum_le_sum (fun d hd => card_multiples_le_real X (hD d hd))
    _ = (D.card : ℝ) +
        ∑ d ∈ D, (X : ℝ) / (d * ArithmeticFunction.carmichael d : ℕ) := by
      simp [Finset.sum_add_distrib]

/-- Weighted cover estimate for a positive real threshold `Y`. The assumption
`Y ≤ λ(d)` is deliberately non-strict, so in particular it applies to `λ(d) > Y`.
All divisors in the cover are positive; the sum is over the finite set `D`.
This interface permits a greedy divisor selected separately for each `n ∈ S`. -/
theorem card_le_weighted_sum_of_cover {X : ℕ} {S D : Finset ℕ} {Y : ℝ}
    (hS : S ⊆ counted X) (hcover : ∀ n ∈ S, ∃ d ∈ D, d ∣ n)
    (hD : ∀ d ∈ D, 0 < d) (hY : 0 < Y)
    (hLambda : ∀ d ∈ D, Y ≤ (ArithmeticFunction.carmichael d : ℝ)) :
    (S.card : ℝ) ≤ (D.card : ℝ) + (X : ℝ) / Y * ∑ d ∈ D, (1 : ℝ) / d := by
  have hterm : ∀ d ∈ D,
      (X : ℝ) / (d * ArithmeticFunction.carmichael d : ℕ) ≤
        (X : ℝ) / Y * ((1 : ℝ) / d) := by
    intro d hd
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (hD d hd)
    calc
      (X : ℝ) / (d * ArithmeticFunction.carmichael d : ℕ) =
          (X : ℝ) / ((d : ℝ) * (ArithmeticFunction.carmichael d : ℝ)) := by
        rw [Nat.cast_mul]
      _ ≤ (X : ℝ) / ((d : ℝ) * Y) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg X) (mul_pos hdpos hY)
          (mul_le_mul_of_nonneg_left (hLambda d hd) hdpos.le)
      _ = (X : ℝ) / Y * ((1 : ℝ) / d) := by
        rw [mul_comm (d : ℝ) Y, div_mul_eq_div_mul_one_div]
  calc
    (S.card : ℝ) ≤ (D.card : ℝ) +
        ∑ d ∈ D, (X : ℝ) / (d * ArithmeticFunction.carmichael d : ℕ) :=
      card_le_divisor_sum_of_cover_real hS hcover hD
    _ ≤ (D.card : ℝ) + ∑ d ∈ D, (X : ℝ) / Y * ((1 : ℝ) / d) :=
      add_le_add (le_refl _) (Finset.sum_le_sum hterm)
    _ = (D.card : ℝ) + (X : ℝ) / Y * ∑ d ∈ D, (1 : ℝ) / d := by
      rw [Finset.mul_sum]

end CarmichaelProgression
