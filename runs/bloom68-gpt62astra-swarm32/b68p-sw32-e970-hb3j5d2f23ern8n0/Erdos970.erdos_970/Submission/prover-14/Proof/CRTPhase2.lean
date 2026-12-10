import FormalConjecturesUtil

/-! # CRT phases for two aligned markers

Write `N = v*d` and `c = h*(v*a_d-u)`. The modular phase is a standard positive-sign
additive character, reduced to its conductor `N / gcd(N, |c|)`. All row representatives
and frequencies are signed integers. The moduli and markers are natural numbers;
`[NeZero n]` means `n > 0` for such a parameter.
-/

namespace CRTPhase2

/-- The positive common factor `g` when `N > 0`. -/
def commonFactor (N : ℕ) (c : ℤ) : ℕ := N.gcd c.natAbs

/-- The reduced modulus `M`. -/
def conductor (N : ℕ) (c : ℤ) : ℕ := N / commonFactor N c

/-- The signed reduced numerator `b`. -/
def reducedNum (N : ℕ) (c : ℤ) : ℤ := c / (commonFactor N c : ℤ)

/-- The defect `Δ` of the fixed row `a_d`. -/
def delta (v : ℕ) (a_d u : ℤ) : ℤ := (v : ℤ) * a_d - u

lemma conductor_pos (N : ℕ) [NeZero N] (c : ℤ) : 0 < conductor N c :=
  Nat.div_gcd_pos_of_pos_left _ (Nat.pos_of_neZero N)

instance (N : ℕ) [NeZero N] (c : ℤ) : NeZero (conductor N c) :=
  ⟨(conductor_pos N c).ne'⟩

lemma conductor_mul_commonFactor (N : ℕ) (c : ℤ) :
    conductor N c * commonFactor N c = N :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left ..)

lemma reducedNum_mul_commonFactor (N : ℕ) (c : ℤ) :
    reducedNum N c * (commonFactor N c : ℤ) = c :=
  Int.ediv_mul_cancel (Int.gcd_dvd_right (N : ℤ) c)

lemma conductor_dvd (N : ℕ) (c : ℤ) : conductor N c ∣ N :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

/-- The signed numerator is a unit at the reduced modulus, even when that modulus is one. -/
theorem isUnit_reducedNum (N : ℕ) [NeZero N] (c : ℤ) :
    IsUnit (reducedNum N c : ZMod (conductor N c)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one]
  exact Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left (n := (N : ℤ)) (m := c) (NeZero.ne _)

lemma conductor_dvd_iff (N : ℕ) [NeZero N] (c : ℤ) (k : ℕ) :
    conductor N c ∣ k ↔ N ∣ c.natAbs * k :=
  (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left ..)
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_neZero N))).trans Nat.dvd_gcd_mul_iff_dvd_mul

lemma conductor_dvd_conductor {n N : ℕ} [NeZero n] [NeZero N] (hn : n ∣ N) (c : ℤ) :
    conductor n c ∣ conductor N c :=
  (conductor_dvd_iff ..).mpr <| hn.trans ((conductor_dvd_iff ..).mp (dvd_refl (conductor N c)))

lemma gcd_delta_eq_one {v : ℕ} {u : ℤ} (huv : IsCoprime u (v : ℤ)) (a_d : ℤ) :
    Int.gcd (v : ℤ) (delta v a_d u) = 1 := by
  simpa only [delta, Int.gcd_mul_left_sub_right] using Int.isCoprime_iff_gcd_eq_one.mp huv.symm

/-- In fact `v / gcd(v, |h|)` divides the conductor. -/
theorem div_gcd_dvd_conductor {v d : ℕ} [NeZero v] [NeZero d] {u : ℤ}
    (huv : IsCoprime u (v : ℤ)) (h a_d : ℤ) :
    v / v.gcd h.natAbs ∣ conductor (v * d) (h * delta v a_d u) := by
  have hg := Int.gcd_mul_left_right_of_gcd_eq_one (k := h) (gcd_delta_eq_one huv a_d)
  have hm : conductor v (h * delta v a_d u) = conductor v h := congrArg (v / ·) hg
  change conductor v h ∣ _
  rw [← hm]
  exact conductor_dvd_conductor (Nat.dvd_mul_right v d) _

/-- Real-valued lower bound (no rounding of `v / |h|`). -/
theorem conductor_lower_bound {v d : ℕ} [NeZero v] [NeZero d] {u h : ℤ}
    (huv : IsCoprime u (v : ℤ)) (hh : h ≠ 0) (a_d : ℤ) :
    (v : ℝ) / |(h : ℝ)| ≤ conductor (v * d) (h * delta v a_d u) := by
  have hM : conductor v h ≤ conductor (v * d) (h * delta v a_d u) :=
    Nat.le_of_dvd (conductor_pos _ _) (div_gcd_dvd_conductor huv h a_d)
  have hnat : v ≤ conductor (v * d) (h * delta v a_d u) * h.natAbs :=
    (conductor_mul_commonFactor v h).symm.le.trans
      (Nat.mul_le_mul hM (Nat.gcd_le_right v (Int.natAbs_pos.mpr hh)))
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hh))).mpr (by exact_mod_cast hnat)

open Complex
open scoped Real

/-- Reduction of a standard additive character along the quotient map `ℤ/N → ℤ/M`. -/
theorem stdAddChar_reduce (N : ℕ) [NeZero N] (c : ℤ) (x : ZMod N) :
    ZMod.stdAddChar ((c : ZMod N) * x) =
      ZMod.stdAddChar ((reducedNum N c : ZMod (conductor N c)) *
        ZMod.castHom (conductor_dvd N c) _ x) := by
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, ← Int.cast_mul, ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  apply congrArg exp
  push_cast
  apply (div_eq_div_iff (NeZero.ne (N : ℂ)) (NeZero.ne (conductor N c : ℂ))).mpr
  have hN : (conductor N c : ℂ) * (commonFactor N c : ℂ) = (N : ℂ) := by
    exact_mod_cast conductor_mul_commonFactor N c
  have hc : (reducedNum N c : ℂ) * (commonFactor N c : ℂ) = (c : ℂ) := by
    exact_mod_cast reducedNum_mul_commonFactor N c
  rw [← hN, ← hc]
  ring

/-- A unit marker's inverse reduces to its inverse at the smaller modulus. -/
theorem stdAddChar_reduce_inv (N : ℕ) [NeZero N] (c : ℤ) {s : ℕ} (hs : s.Coprime N) :
    ZMod.stdAddChar ((c : ZMod N) * (s : ZMod N)⁻¹) =
      ZMod.stdAddChar ((reducedNum N c : ZMod (conductor N c)) *
        (s : ZMod (conductor N c))⁻¹) := by
  let f := ZMod.castHom (conductor_dvd N c) (ZMod (conductor N c))
  have hi : (s : ZMod (conductor N c)) * f ((s : ZMod N)⁻¹) = 1 := by
    simpa only [map_mul, map_natCast, map_one] using congrArg f (ZMod.coe_mul_inv_eq_one _ hs)
  rw [stdAddChar_reduce, ← ZMod.inv_eq_of_mul_eq_one _ _ _ hi]

/-- Identifying the integer quotient `(v*a-u)/s` modulo the full modulus `v*d`. -/
theorem aligned_quotient_cast {v d s : ℕ} {a a_d u k : ℤ} (hs : s.Coprime (v * d))
    (hrow : a ≡ a_d [ZMOD (d : ℤ)]) (hk : (v : ℤ) * a - u = (s : ℤ) * k) :
    (k : ZMod (v * d)) = (delta v a_d u : ZMod (v * d)) * (s : ZMod (v * d))⁻¹ := by
  have hm : (s : ℤ) * k ≡ delta v a_d u [ZMOD (v * d : ℕ)] := by
    rw [← hk, Nat.cast_mul]
    exact (hrow.mul_left' (c := (v : ℤ))).sub_right u
  have hsk : (s : ZMod (v * d)) * k = (delta v a_d u : ZMod (v * d)) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff ..).mpr hm
  calc
    _ = (k : ZMod (v * d)) * ((s : ZMod (v * d)) * (s : ZMod (v * d))⁻¹) := by
      rw [ZMod.coe_mul_inv_eq_one _ hs, mul_one]
    _ = _ := by rw [← mul_assoc, mul_comm (k : ZMod (v * d)) (s : ZMod (v * d)), hsk]

private lemma exp_split_raw {v d s : ℕ} [NeZero v] [NeZero d] [NeZero s]
    {u a k : ℤ} (h : ℤ) (hk : (v : ℤ) * a - u = (s : ℤ) * k) :
    exp (2 * π * I * h * a / (d * s : ℕ)) =
      exp (2 * π * I * h * u / (v * d * s : ℕ)) *
        ZMod.stdAddChar ((h * k : ℤ) : ZMod (v * d)) := by
  have hk' : (v : ℂ) * (a : ℂ) = (s : ℂ) * (k : ℂ) + (u : ℂ) := by
    exact_mod_cast sub_eq_iff_eq_add.mp hk
  have hv := NeZero.ne (v : ℂ)
  have hd := NeZero.ne (d : ℂ)
  have hs := NeZero.ne (s : ℂ)
  rw [ZMod.stdAddChar_coe, ← exp_add]
  apply congrArg exp
  push_cast
  calc
    _ = 2 * π * I * h * ((v : ℂ) * a) / ((v : ℂ) * d * s) := by field_simp
    _ = _ := by rw [hk']; field_simp; ring

/-- Exact splitting for any aligned row. The marker congruences enter only through
`halign`; neither `h ≠ 0` nor primality of the markers is necessary for the identity. -/
theorem phase_split {v d p q : ℕ} [NeZero v] [NeZero d] [NeZero p] [NeZero q]
    {u a_d a h : ℤ} (hpq : (p * q).Coprime (v * d)) (hrow : a ≡ a_d [ZMOD (d : ℤ)])
    (halign : ((p * q : ℕ) : ℤ) ∣ (v : ℤ) * a - u) :
    let c := h * delta v a_d u
    let M := conductor (v * d) c
    exp (2 * π * I * h * a / (d * p * q : ℕ)) =
      exp (2 * π * I * h * u / (v * d * p * q : ℕ)) *
        ZMod.stdAddChar ((reducedNum (v * d) c : ZMod M) * ((p * q : ℕ) : ZMod M)⁻¹) := by
  obtain ⟨k, hk⟩ := halign
  have hkmod := aligned_quotient_cast hpq hrow hk
  have hnum : ((h * k : ℤ) : ZMod (v * d)) =
      ((h * delta v a_d u : ℤ) : ZMod (v * d)) * ((p * q : ℕ) : ZMod (v * d))⁻¹ := by
    simp only [Int.cast_mul, hkmod, mul_assoc]
  have he := exp_split_raw (v := v) (d := d) (s := p * q) h hk
  rw [hnum, stdAddChar_reduce_inv _ _ hpq] at he
  simpa only [Nat.mul_assoc] using he

/-- Both marker residues are units at the reduced modulus. -/
lemma marker_units {p q N : ℕ} (hpq : (p * q).Coprime N) (c : ℤ) :
    IsUnit (p : ZMod (conductor N c)) ∧ IsUnit (q : ZMod (conductor N c)) := by
  obtain ⟨hp, hq⟩ := Nat.coprime_mul_iff_left.mp
    (Nat.Coprime.of_dvd_right (conductor_dvd N c) hpq)
  exact ⟨(ZMod.isUnit_iff_coprime ..).mpr hp, (ZMod.isUnit_iff_coprime ..).mpr hq⟩

/-- The form `b * p⁻¹ * q⁻¹` with separate inverse markers, for a bilinear box sum. -/
theorem phase_split_separate {v d p q : ℕ} [NeZero v] [NeZero d] [NeZero p] [NeZero q]
    {u a_d a h : ℤ} (hpq : (p * q).Coprime (v * d)) (hrow : a ≡ a_d [ZMOD (d : ℤ)])
    (halign : ((p * q : ℕ) : ℤ) ∣ (v : ℤ) * a - u) :
    let c := h * delta v a_d u
    let M := conductor (v * d) c
    exp (2 * π * I * h * a / (d * p * q : ℕ)) =
      exp (2 * π * I * h * u / (v * d * p * q : ℕ)) *
        ZMod.stdAddChar
          ((reducedNum (v * d) c : ZMod M) * (p : ZMod M)⁻¹ * (q : ZMod M)⁻¹) := by
  let c := h * delta v a_d u
  let M := conductor (v * d) c
  have hu := marker_units hpq c
  have hi : ((p * q : ℕ) : ZMod M)⁻¹ = (p : ZMod M)⁻¹ * (q : ZMod M)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [Nat.cast_mul]
    calc
      _ = ((p : ZMod M) * (p : ZMod M)⁻¹) * ((q : ZMod M) * (q : ZMod M)⁻¹) := by ring
      _ = 1 := by rw [ZMod.mul_inv_of_unit _ hu.1, ZMod.mul_inv_of_unit _ hu.2, one_mul]
  simpa only [hi, mul_assoc] using phase_split (h := h) hpq hrow halign

/-- The real Fourier-character convention used by Mathlib, at a signed ratio. -/
lemma fourierChar_ratio (h a : ℤ) (n : ℕ) :
    (Real.fourierChar ((h : ℝ) * a / n) : ℂ) = exp (2 * π * I * h * a / n) := by
  rw [Real.fourierChar_apply]
  apply congrArg exp
  push_cast
  ring

/-- Positive-sign `Real.fourierChar` splitting, with separate inverses at the two markers. -/
theorem phase_split_fourierChar {v d p q : ℕ} [NeZero v] [NeZero d] [NeZero p] [NeZero q]
    {u a_d a h : ℤ} (hpq : (p * q).Coprime (v * d)) (hrow : a ≡ a_d [ZMOD (d : ℤ)])
    (halign : ((p * q : ℕ) : ℤ) ∣ (v : ℤ) * a - u) :
    let c := h * delta v a_d u
    let M := conductor (v * d) c
    (Real.fourierChar ((h : ℝ) * a / ((d : ℝ) * p * q)) : ℂ) =
      (Real.fourierChar ((h : ℝ) * u / ((v : ℝ) * d * p * q)) : ℂ) *
        ZMod.stdAddChar
          ((reducedNum (v * d) c : ZMod M) * (p : ZMod M)⁻¹ * (q : ZMod M)⁻¹) := by
  have he := phase_split_separate (h := h) hpq hrow halign
  dsimp only at he
  rw [← fourierChar_ratio, ← fourierChar_ratio] at he
  simpa only [Nat.cast_mul] using he

/-- A pair of coprime markers gives the product alignment used by `phase_split`
from the local alignments and the reductions of the chosen CRT representative. -/
lemma aligned_mul_dvd {v p q : ℕ} {u a a_p a_q : ℤ} (hpq : p.Coprime q)
    (hp : (v : ℤ) * a_p ≡ u [ZMOD (p : ℤ)]) (hq : (v : ℤ) * a_q ≡ u [ZMOD (q : ℤ)])
    (hap : a ≡ a_p [ZMOD (p : ℤ)]) (haq : a ≡ a_q [ZMOD (q : ℤ)]) :
    ((p * q : ℕ) : ℤ) ∣ (v : ℤ) * a - u := by
  rw [Nat.cast_mul]
  exact hpq.isCoprime.mul_dvd ((hap.mul_left (v : ℤ)).trans hp).symm.dvd
    ((haq.mul_left (v : ℤ)).trans hq).symm.dvd

/-- The modulus-one kernel is identically one. -/
lemma stdAddChar_mod_one (x : ZMod 1) : ZMod.stdAddChar x = 1 := by
  rw [Subsingleton.elim x 0, AddChar.map_zero_eq_one]

end CRTPhase2
