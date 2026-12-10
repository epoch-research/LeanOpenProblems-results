import FormalConjecturesUtil

/-!
# Gaussian rotations at the real place and at one integer modulus

For `d = gNorm b`, the integral numerator of the rotation by `b / bar b` is
`numRot b z = b² z`. On the sublattice `bar b * bar c * w`, the two rotations
by `b / bar b` and `c / bar c` clear their own denominators exactly. The same
identities can therefore be read over `ℝ` and modulo any `p` coprime to the
corresponding denominator. No primality or angle hypotheses are needed here.
-/

namespace E773.Grid1

/-- Gaussian multiplication in integer coordinates (not the pointwise product). -/
def gMult (b z : ℤ × ℤ) : ℤ × ℤ :=
  (b.1 * z.1 - b.2 * z.2, b.2 * z.1 + b.1 * z.2)

/-- Gaussian conjugation. -/
def gBar (z : ℤ × ℤ) : ℤ × ℤ := (z.1, -z.2)

/-- Squared Euclidean norm, valued in `ℤ` for use in congruences. -/
def gNorm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.2 ^ 2

theorem gMult_comm (a b : ℤ × ℤ) : gMult a b = gMult b a := by
  apply Prod.ext <;> dsimp [gMult] <;> ring

theorem gMult_assoc (a b c : ℤ × ℤ) : gMult (gMult a b) c = gMult a (gMult b c) := by
  apply Prod.ext <;> dsimp [gMult] <;> ring

theorem gMult_left_comm (a b c : ℤ × ℤ) : gMult a (gMult b c) = gMult b (gMult a c) := by
  rw [← gMult_assoc, gMult_comm a b, gMult_assoc]

@[simp] theorem gBar_gBar (b : ℤ × ℤ) : gBar (gBar b) = b := by simp [gBar]

theorem gBar_gMult (b c : ℤ × ℤ) : gBar (gMult b c) = gMult (gBar b) (gBar c) := by
  apply Prod.ext <;> dsimp [gMult, gBar] <;> ring

theorem gMult_gBar (b : ℤ × ℤ) : gMult b (gBar b) = (gNorm b, 0) := by
  apply Prod.ext <;> dsimp [gNorm, gMult, gBar] <;> ring

theorem gNorm_nonneg (z : ℤ × ℤ) : 0 ≤ gNorm z := add_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp] theorem gNorm_eq_zero_iff (z : ℤ × ℤ) : gNorm z = 0 ↔ z = 0 := by
  rcases z with ⟨x, y⟩
  simp [gNorm, add_eq_zero_iff_of_nonneg (sq_nonneg x) (sq_nonneg y)]

@[simp] theorem gNorm_gBar (b : ℤ × ℤ) : gNorm (gBar b) = gNorm b := by simp [gNorm, gBar]

@[simp] theorem gNorm_gMult (a b : ℤ × ℤ) : gNorm (gMult a b) = gNorm a * gNorm b := by
  dsimp [gMult, gNorm]
  ring

/-- Clearing the real rotation's denominator `gNorm b` gives the integral map `z ↦ b² z`. -/
def numRot (b z : ℤ × ℤ) : ℤ × ℤ := gMult (gMult b b) z

/-- Real part of `b²` before division by `gNorm b`. -/
def rotA (b : ℤ × ℤ) : ℤ := b.1 ^ 2 - b.2 ^ 2

/-- Imaginary part of `b²`. -/
def rotB (b : ℤ × ℤ) : ℤ := 2 * b.1 * b.2

theorem numRot_fst (b z : ℤ × ℤ) : (numRot b z).1 = rotA b * z.1 - rotB b * z.2 := by
  dsimp [numRot, gMult, rotA, rotB]
  ring

theorem numRot_snd (b z : ℤ × ℤ) : (numRot b z).2 = rotB b * z.1 + rotA b * z.2 := by
  dsimp [numRot, gMult, rotA, rotB]
  ring

theorem rotA_sq_add_rotB_sq (b : ℤ × ℤ) : rotA b ^ 2 + rotB b ^ 2 = gNorm b ^ 2 := by
  dsimp [rotA, rotB, gNorm]
  ring

theorem abs_rotA_le (b : ℤ × ℤ) : |rotA b| ≤ gNorm b :=
  abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (rotA_sq_add_rotB_sq b))
    (gNorm_nonneg b)

theorem abs_rotB_le (b : ℤ × ℤ) : |rotB b| ≤ gNorm b :=
  abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq (rotA_sq_add_rotB_sq b))
    (gNorm_nonneg b)

theorem gNorm_numRot (b z : ℤ × ℤ) : gNorm (numRot b z) = gNorm b ^ 2 * gNorm z := by
  simp [numRot, sq]

/-- The single-mean substitution, as an identity of integer pairs. -/
theorem numRot_single (b w : ℤ × ℤ) :
    numRot b (gMult (gBar b) w) = gNorm b • gMult b w := by
  apply Prod.ext <;> simp [numRot, gMult, gBar, gNorm] <;> ring

/-- At the common Gram point, the `b`-numerator is exactly divisible by `gNorm b`. -/
theorem numRot_pair_left (b c w : ℤ × ℤ) :
    numRot b (gMult (gBar b) (gMult (gBar c) w)) = gNorm b • gMult b (gMult (gBar c) w) :=
  numRot_single b _

/-- The `c`-numerator at the *same* point. -/
theorem numRot_pair_right (b c w : ℤ × ℤ) :
    numRot c (gMult (gBar b) (gMult (gBar c) w)) = gNorm c • gMult c (gMult (gBar b) w) := by
  rw [gMult_left_comm (gBar b) (gBar c), numRot_single]

/-- The radial variable is one genuine integer on both sides of the substitution. -/
theorem gNorm_gramPoint (b c w : ℤ × ℤ) :
    gNorm (gMult (gBar b) (gMult (gBar c) w)) = gNorm (gMult b (gBar c)) * gNorm w := by
  simp [mul_assoc]

/-- The natural embedding into the real coordinate plane. -/
def gToReal (z : ℤ × ℤ) : ℝ × ℝ := (z.1, z.2)

/-- First coordinate of the image of the real unit vector `(1, 0)`. -/
noncomputable def rotCos (b : ℤ × ℤ) : ℝ := (rotA b : ℝ) / gNorm b

/-- Second coordinate of the image of the real unit vector `(1, 0)`. -/
noncomputable def rotSin (b : ℤ × ℤ) : ℝ := (rotB b : ℝ) / gNorm b

/-- Matrix of `b / bar b` in the real coordinate plane, with columns the rotated basis. -/
noncomputable def rotMatrix (b : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![rotCos b, -rotSin b; rotSin b, rotCos b]

/-- The real rotation, in pair coordinates. -/
noncomputable def realRot (b : ℤ × ℤ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (rotCos b * v.1 - rotSin b * v.2, rotSin b * v.1 + rotCos b * v.2)

theorem rotMatrix_mulVec (b : ℤ × ℤ) (v : ℝ × ℝ) :
    (rotMatrix b).mulVec ![v.1, v.2] = ![(realRot b v).1, (realRot b v).2] := by
  ext i
  fin_cases i <;>
    simp [rotMatrix, realRot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

theorem rotCos_sq_add_rotSin_sq (b : ℤ × ℤ) (hb : gNorm b ≠ 0) :
    rotCos b ^ 2 + rotSin b ^ 2 = 1 := by
  have hd : (gNorm b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hsq : (rotA b : ℝ) ^ 2 + (rotB b : ℝ) ^ 2 = (gNorm b : ℝ) ^ 2 := by
    exact_mod_cast rotA_sq_add_rotB_sq b
  rw [rotCos, rotSin, div_pow, div_pow, ← add_div, hsq, div_self (pow_ne_zero _ hd)]

theorem abs_rotCos_le_one (b : ℤ × ℤ) : |rotCos b| ≤ 1 := by
  rw [rotCos, abs_div]
  refine div_le_one_of_le₀ ?_ (abs_nonneg _)
  exact_mod_cast (abs_rotA_le b).trans (le_abs_self _)

theorem abs_rotSin_le_one (b : ℤ × ℤ) : |rotSin b| ≤ 1 := by
  rw [rotSin, abs_div]
  refine div_le_one_of_le₀ ?_ (abs_nonneg _)
  exact_mod_cast (abs_rotB_le b).trans (le_abs_self _)

theorem rotMatrix_det (b : ℤ × ℤ) (hb : gNorm b ≠ 0) : (rotMatrix b).det = 1 := by
  rw [rotMatrix, Matrix.det_fin_two_of]
  nlinarith only [rotCos_sq_add_rotSin_sq b hb]

theorem rotMatrix_orthogonal (b : ℤ × ℤ) (hb : gNorm b ≠ 0) :
    (rotMatrix b).transpose * rotMatrix b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith only [rotCos_sq_add_rotSin_sq b hb]

theorem realRot_normSq (b : ℤ × ℤ) (hb : gNorm b ≠ 0) (v : ℝ × ℝ) :
    (realRot b v).1 ^ 2 + (realRot b v).2 ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  calc
    _ = (rotCos b ^ 2 + rotSin b ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by dsimp [realRot]; ring
    _ = _ := by rw [rotCos_sq_add_rotSin_sq b hb, one_mul]

/-- Both real coordinates at a lattice point are the integral numerators divided in `ℝ`. -/
theorem realRot_int (b z : ℤ × ℤ) : realRot b (gToReal z) =
    (((numRot b z).1 : ℝ) / gNorm b, ((numRot b z).2 : ℝ) / gNorm b) := by
  apply Prod.ext <;> simp [realRot, rotCos, rotSin, gToReal, numRot_fst, numRot_snd] <;> ring

theorem realRot_int_of_numRot_eq {b z v : ℤ × ℤ} (hb : gNorm b ≠ 0)
    (h : numRot b z = gNorm b • v) : realRot b (gToReal z) = gToReal v := by
  have hd : (gNorm b : ℝ) ≠ 0 := by exact_mod_cast hb
  rw [realRot_int, h]
  simp [gToReal, zsmul_eq_mul, hd]

theorem realRot_single (b w : ℤ × ℤ) (hb : gNorm b ≠ 0) :
    realRot b (gToReal (gMult (gBar b) w)) = gToReal (gMult b w) :=
  realRot_int_of_numRot_eq hb (numRot_single b w)

/-- Multiplication by an integer Gaussian number on an arbitrary real integration point. -/
noncomputable def gActReal (b : ℤ × ℤ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (b.1 * v.1 - b.2 * v.2, b.2 * v.1 + b.1 * v.2)

@[simp] theorem gActReal_gToReal (b z : ℤ × ℤ) : gActReal b (gToReal z) = gToReal (gMult b z) := by
  simp [gActReal, gToReal, gMult]

theorem gActReal_gMult (a b : ℤ × ℤ) (v : ℝ × ℝ) :
    gActReal (gMult a b) v = gActReal a (gActReal b v) := by
  apply Prod.ext <;> simp [gMult, gActReal] <;> ring

theorem gActReal_normSq (b : ℤ × ℤ) (v : ℝ × ℝ) :
    (gActReal b v).1 ^ 2 + (gActReal b v).2 ^ 2 = (gNorm b : ℝ) * (v.1 ^ 2 + v.2 ^ 2) := by
  simp [gActReal, gNorm]
  ring

theorem realRot_gActReal_bar (b : ℤ × ℤ) (v : ℝ × ℝ) (hb : gNorm b ≠ 0) :
    realRot b (gActReal (gBar b) v) = gActReal b v := by
  have hd : (gNorm b : ℝ) ≠ 0 := by exact_mod_cast hb
  apply Prod.ext <;> simp only [realRot, gActReal, gBar, rotCos, rotSin, Int.cast_neg] <;>
    field_simp [hd] <;> simp [rotA, rotB, gNorm] <;> ring

/-- Gram substitution at the real place, for any point of the integration plane. -/
theorem realRot_pair_real (b c : ℤ × ℤ) (v : ℝ × ℝ) (hb : gNorm b ≠ 0) (hc : gNorm c ≠ 0) :
    let z := gActReal (gBar b) (gActReal (gBar c) v)
    let a := gMult b (gBar c)
    realRot b z = gActReal a v ∧ realRot c z = gActReal (gBar a) v := by
  dsimp only
  constructor
  · rw [realRot_gActReal_bar b _ hb, gActReal_gMult]
  · rw [← gActReal_gMult, gMult_comm (gBar b) (gBar c), gActReal_gMult, realRot_gActReal_bar c _ hc,
      gBar_gMult, gBar_gBar, gMult_comm (gBar b) c, gActReal_gMult]

/-- Real Gram substitution with the outputs in the `a w`, `bar a w` convention. -/
theorem realRot_pair (b c w : ℤ × ℤ) (hb : gNorm b ≠ 0) (hc : gNorm c ≠ 0) :
    let z := gMult (gBar b) (gMult (gBar c) w)
    let a := gMult b (gBar c)
    realRot b (gToReal z) = gToReal (gMult a w) ∧
      realRot c (gToReal z) = gToReal (gMult (gBar a) w) := by
  simpa only [gActReal_gToReal] using realRot_pair_real b c (gToReal w) hb hc

/- Rotation modulo one integer. -/

/-- Coordinatewise integer congruence; the representatives need not be reduced. -/
def gModEq (p : ℤ) (z v : ℤ × ℤ) : Prop := z.1 ≡ v.1 [ZMOD p] ∧ z.2 ≡ v.2 [ZMOD p]

@[refl] theorem gModEq.refl (p : ℤ) (z : ℤ × ℤ) : gModEq p z z := ⟨.rfl, .rfl⟩

@[symm] theorem gModEq.symm {p : ℤ} {z v : ℤ × ℤ} (h : gModEq p z v) : gModEq p v z :=
  ⟨h.1.symm, h.2.symm⟩

@[trans] theorem gModEq.trans {p : ℤ} {z v w : ℤ × ℤ} (h : gModEq p z v) (h' : gModEq p v w) :
    gModEq p z w := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem gModEq.of_dvd {p q : ℤ} {z v : ℤ × ℤ} (h : gModEq q z v) (hpq : p ∣ q) :
    gModEq p z v := ⟨h.1.of_dvd hpq, h.2.of_dvd hpq⟩

theorem gModEq.gMult_left {p : ℤ} {z v : ℤ × ℤ} (h : gModEq p z v) (b : ℤ × ℤ) :
    gModEq p (gMult b z) (gMult b v) :=
  ⟨(h.1.mul_left _).sub (h.2.mul_left _), (h.1.mul_left _).add (h.2.mul_left _)⟩

theorem gModEq.zsmul {p a d : ℤ} {z v : ℤ × ℤ} (h : gModEq p z v) (hk : a ≡ d [ZMOD p]) :
    gModEq p (a • z) (d • v) := by
  constructor
  · simpa using hk.mul h.1
  · simpa using hk.mul h.2

theorem gModEq.norm {p : ℤ} {z v : ℤ × ℤ} (h : gModEq p z v) :
    gNorm z ≡ gNorm v [ZMOD p] := (h.1.pow 2).add (h.2.pow 2)

private theorem gModEq_smul_one {a p : ℤ} (ha : a ≡ 1 [ZMOD p]) (z : ℤ × ℤ) :
    gModEq p (a • z) z := by simpa only [one_smul] using (gModEq.refl p z).zsmul ha

/-- Deterministic Bézout inverse at a good modulus, zero otherwise. -/
def rotInv (b : ℤ × ℤ) (p : ℤ) : ℤ :=
  if IsCoprime (gNorm b) p then (gNorm b).gcdA p else 0

theorem rotInv_spec {b : ℤ × ℤ} {p : ℤ} (hp : IsCoprime (gNorm b) p) :
    gNorm b * rotInv b p ≡ 1 [ZMOD p] := by
  rw [rotInv, if_pos hp]
  apply Int.modEq_iff_add_fac.mpr
  exact ⟨(gNorm b).gcdB p, by
    simpa [Int.isCoprime_iff_gcd_eq_one.mp hp] using Int.gcd_eq_gcd_ab (gNorm b) p⟩

/-- Integer representatives of both rational rotation coordinates modulo `p`. -/
def rotResidue (b : ℤ × ℤ) (p : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (rotInv b p * (numRot b z).1, rotInv b p * (numRot b z).2)

theorem rotResidue_of_not_coprime {b : ℤ × ℤ} {p : ℤ} (hp : ¬ IsCoprime (gNorm b) p)
    (z : ℤ × ℤ) : rotResidue b p z = 0 := by simp [rotResidue, rotInv, hp]

theorem rotResidue_eq_smul (b : ℤ × ℤ) (p : ℤ) (z : ℤ × ℤ) :
    rotResidue b p z = rotInv b p • numRot b z := by
  apply Prod.ext <;> simp [rotResidue]

theorem rotResidue_congr (b : ℤ × ℤ) {p : ℤ} {z v : ℤ × ℤ} (h : gModEq p z v) :
    gModEq p (rotResidue b p z) (rotResidue b p v) := by
  simp only [rotResidue_eq_smul]
  exact (h.gMult_left (gMult b b)).zsmul .rfl

/-- Multiplying the residue lift by its denominator recovers the numerator modulo `p`. -/
theorem rotResidue_denom {b : ℤ × ℤ} {p : ℤ} (hp : IsCoprime (gNorm b) p) (z : ℤ × ℤ) :
    gModEq p (gNorm b • rotResidue b p z) (numRot b z) := by
  rw [rotResidue_eq_smul, smul_smul]
  exact gModEq_smul_one (rotInv_spec hp) _

/-- Exact characterization, independent of the chosen integer representatives. -/
theorem rotResidue_modEq_iff {b z v : ℤ × ℤ} {p : ℤ} (hp : IsCoprime (gNorm b) p) :
    gModEq p (rotResidue b p z) v ↔ gModEq p (numRot b z) (gNorm b • v) := by
  constructor
  · intro h
    exact (rotResidue_denom hp z).symm.trans (h.zsmul .rfl)
  · intro h
    rw [rotResidue_eq_smul]
    refine (h.zsmul (Int.ModEq.refl (rotInv b p))).trans ?_
    rw [smul_smul, mul_comm (rotInv b p)]
    exact gModEq_smul_one (rotInv_spec hp) _

theorem rotResidue_of_numRot_eq {b z v : ℤ × ℤ} {p : ℤ} (hp : IsCoprime (gNorm b) p)
    (h : numRot b z = gNorm b • v) : gModEq p (rotResidue b p z) v :=
  (rotResidue_modEq_iff hp).2 (h ▸ gModEq.refl p _)

/-- Compatibility on restriction from a good modulus to any divisor. -/
theorem rotResidue_restrict {b : ℤ × ℤ} {p q : ℤ} (hq : IsCoprime (gNorm b) q) (hpq : p ∣ q)
    (z : ℤ × ℤ) : gModEq p (rotResidue b p z) (rotResidue b q z) :=
  (rotResidue_modEq_iff (hq.of_isCoprime_of_dvd_right hpq)).2
    ((rotResidue_denom hq z).symm.of_dvd hpq)

theorem rotResidue_single (b w : ℤ × ℤ) {p : ℤ} (hb : IsCoprime (gNorm b) p) :
    gModEq p (rotResidue b p (gMult (gBar b) w)) (gMult b w) :=
  rotResidue_of_numRot_eq hb (numRot_single b w)

theorem rotResidue_pair_left (b c w : ℤ × ℤ) {p : ℤ} (hb : IsCoprime (gNorm b) p) :
    gModEq p (rotResidue b p (gMult (gBar b) (gMult (gBar c) w))) (gMult b (gMult (gBar c) w)) :=
  rotResidue_of_numRot_eq hb (numRot_pair_left b c w)

theorem rotResidue_pair_right (b c w : ℤ × ℤ) {p : ℤ} (hc : IsCoprime (gNorm c) p) :
    gModEq p (rotResidue c p (gMult (gBar b) (gMult (gBar c) w))) (gMult c (gMult (gBar b) w)) :=
  rotResidue_of_numRot_eq hc (numRot_pair_right b c w)

/-- No inverse hypothesis is needed for shift invariance of the residues. -/
theorem rotResidue_shift (b z : ℤ × ℤ) {p q : ℤ} (hpq : p ∣ q) (j : ℤ) :
    gModEq p (rotResidue b p (z.1 + q * j, z.2)) (rotResidue b p z) :=
  rotResidue_congr b ⟨Int.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hpq j), .rfl⟩

/-- Once reduced, the pair is literally unchanged (the *unreduced* lifts need only be congruent). -/
theorem rotResidue_shift_emod (b z : ℤ × ℤ) {p q : ℤ} (hpq : p ∣ q) (j : ℤ) :
    let s := rotResidue b p (z.1 + q * j, z.2)
    let t := rotResidue b p z
    (s.1 % p, s.2 % p) = (t.1 % p, t.2 % p) :=
  Prod.ext (rotResidue_shift b z hpq j).1.eq (rotResidue_shift b z hpq j).2.eq

theorem gNorm_zsmul (k : ℤ) (z : ℤ × ℤ) : gNorm (k • z) = k ^ 2 * gNorm z := by
  simp [gNorm]
  ring

/-- At good moduli the residue rotation preserves the radial integer modulo `p`. -/
theorem gNorm_rotResidue {b : ℤ × ℤ} {p : ℤ} (hp : IsCoprime (gNorm b) p) (z : ℤ × ℤ) :
    gNorm (rotResidue b p z) ≡ gNorm z [ZMOD p] := by
  rw [rotResidue_eq_smul, gNorm_zsmul, gNorm_numRot]
  have hi : rotInv b p * gNorm b ≡ 1 [ZMOD p] := mul_comm (gNorm b) _ ▸ rotInv_spec hp
  simpa [mul_pow, mul_assoc] using (hi.pow 2).mul_right (gNorm z)

/-- At good moduli conjugating `b` gives the inverse on residue classes. -/
theorem rotResidue_inverse {b : ℤ × ℤ} {p : ℤ} (hp : IsCoprime (gNorm b) p) (z : ℤ × ℤ) :
    gModEq p (rotResidue (gBar b) p (rotResidue b p z)) z := by
  have hn : numRot (gBar b) (rotResidue b p z) = (rotInv b p * gNorm b ^ 2) • z := by
    apply Prod.ext <;> simp [rotResidue, numRot, gMult, gBar, gNorm] <;> ring
  have hi : rotInv (gBar b) p = rotInv b p := by simp [rotInv]
  rw [rotResidue_eq_smul, hn, hi, smul_smul]
  apply gModEq_smul_one
  calc
    _ = (gNorm b * rotInv b p) ^ 2 := by ring
    _ ≡ 1 [ZMOD p] := by simpa using (rotInv_spec hp).pow 2

/- Transport only the rational phases. -/

/-- A `p`-torsion phase is constant on integer residue classes modulo `p`. -/
theorem zsmul_eq_of_modEq {G : Type*} [AddCommGroup G] {p x y : ℤ} {α : G}
    (hα : p • α = 0) (hxy : x ≡ y [ZMOD p]) : x • α = y • α := by
  obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp hxy
  simp [add_zsmul, mul_zsmul', hα]

theorem sq_zsmul_eq_of_modEq {G : Type*} [AddCommGroup G] {p x y : ℤ} {α : G}
    (hα : p • α = 0) (hxy : x ≡ y [ZMOD p]) : (x ^ 2) • α = (y ^ 2) • α :=
  zsmul_eq_of_modEq hα (hxy.pow 2)

/-- The three rational terms in the lifted atom-pair phase, with no smooth or radial term. -/
noncomputable def rotRatPhase (α β γ : AddCircle (1 : ℝ)) (z : ℤ × ℤ) : AddCircle (1 : ℝ) :=
  (z.1 ^ 2) • α + z.1 • β + z.2 • γ

theorem rotRatPhase_congr {α β γ : AddCircle (1 : ℝ)} {z v : ℤ × ℤ} {p : ℤ}
    (hα : p • α = 0) (hβ : p • β = 0) (hγ : p • γ = 0) (h : gModEq p z v) :
    rotRatPhase α β γ z = rotRatPhase α β γ v := by
  unfold rotRatPhase
  rw [sq_zsmul_eq_of_modEq hα h.1, zsmul_eq_of_modEq hβ h.1, zsmul_eq_of_modEq hγ h.2]

/-- Apply to any of the three exact numerator identities to transport the rational phase. -/
theorem rotRatPhase_of_numRot_eq {α β γ : AddCircle (1 : ℝ)} {b z v : ℤ × ℤ} {p : ℤ}
    (hp : IsCoprime (gNorm b) p) (h : numRot b z = gNorm b • v)
    (hα : p • α = 0) (hβ : p • β = 0) (hγ : p • γ = 0) :
    rotRatPhase α β γ (rotResidue b p z) = rotRatPhase α β γ v :=
  rotRatPhase_congr hα hβ hγ (rotResidue_of_numRot_eq hp h)

theorem rotRatPhase_shift (b z : ℤ × ℤ) {p q : ℤ} (hpq : p ∣ q) (j : ℤ)
    {α β γ : AddCircle (1 : ℝ)} (hα : p • α = 0) (hβ : p • β = 0) (hγ : p • γ = 0) :
    rotRatPhase α β γ (rotResidue b p (z.1 + q * j, z.2)) = rotRatPhase α β γ (rotResidue b p z) :=
  rotRatPhase_congr hα hβ hγ (rotResidue_shift b z hpq j)

end E773.Grid1
