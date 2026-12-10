import FormalConjecturesUtil

/-!
# Rational approximation on the additive unit circle

`torus_decompose_exact` realizes the residual `‖(q : ℤ) • t‖` by a real error,
without dividing a circle element. `torus_norm_le_mul_iff` converts between the
normalized residual and a major-arc witness at the *same* denominator.
`torus_chirp_split` evaluates the rational part on residues but leaves the real
error at the original integer argument. The two denominators need not agree.
-/

namespace E773.GramElim

local notation "𝕋" => AddCircle (1 : ℝ)

/-- Multiply a real lift before passing to the torus. -/
theorem torus_zsmul_coe (n : ℤ) (x : ℝ) : n • (x : 𝕋) = ↑((n : ℝ) * x) := by
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]

/-- Real polynomial lift of the ordinary scalar quadratic/linear chirp phase. -/
theorem torus_chirp_coe (x y : ℝ) (n : ℤ) :
    n ^ 2 • (x : 𝕋) + n • (y : 𝕋) = ↑((n : ℝ) ^ 2 * x + (n : ℝ) * y) := by
  rw [torus_zsmul_coe, torus_zsmul_coe, Int.cast_pow, AddCircle.coe_add]

/-- Integer shifts of a real lift vanish in the unit circle. -/
theorem torus_coe_int (a : ℤ) : (↑(a : ℝ) : 𝕋) = 0 :=
  (AddCircle.coe_eq_zero_iff 1).2 ⟨a, by simp [zsmul_eq_mul]⟩

/-- The quotient norm is bounded by the absolute value of any real lift. -/
theorem torus_norm_coe_le (x : ℝ) : ‖(x : 𝕋)‖ ≤ |x| :=
  (QuotientAddGroup.norm_mk_le_norm (m := x)).trans_eq (Real.norm_eq_abs x)

/-- For a prescribed real lift `x`, the lift equality can be taken in `ℝ`,
not just modulo one. The numerator rounds `q*x`, not `x`. -/
theorem torus_decompose_lift_exact {q : ℕ} (hq : 0 < q) (x : ℝ) :
    ∃ (a : ℤ) (g : ℝ), x = (a : ℝ) / q + g ∧ (q : ℝ) * |g| = ‖(q : ℤ) • (x : 𝕋)‖ := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  let a := round ((q : ℝ) * x)
  refine ⟨a, ((q : ℝ) * x - a) / q, ?_, ?_⟩
  · rw [← add_div, add_sub_cancel, mul_div_cancel_left₀ _ hq'.ne']
  · rw [abs_div, abs_of_nonneg hq'.le, mul_div_cancel₀ _ hq'.ne', torus_zsmul_coe,
      Int.cast_natCast, UnitAddCircle.norm_eq]

/-- Exact major-arc decomposition at a specified positive denominator. -/
theorem torus_decompose_exact {q : ℕ} (hq : 0 < q) (t : 𝕋) :
    ∃ (a : ℤ) (g : ℝ), t = ↑((a : ℝ) / q + g) ∧ (q : ℝ) * |g| = ‖(q : ℤ) • t‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨a, g, hx, hg⟩ := torus_decompose_lift_exact hq x
  exact ⟨a, g, congrArg ((↑) : ℝ → 𝕋) hx, hg⟩

/-- Convert a bound on the unnormalized residual to an error of size `E/q`. -/
theorem torus_decompose {q : ℕ} (hq : 0 < q) {t : 𝕋} {E : ℝ} (hE : ‖(q : ℤ) • t‖ ≤ E) :
    ∃ (a : ℤ) (g : ℝ), t = ↑((a : ℝ) / q + g) ∧ |g| ≤ E / q := by
  obtain ⟨a, g, ht, hg⟩ := torus_decompose_exact hq t
  refine ⟨a, g, ht, (le_div_iff₀ (Nat.cast_pos.mpr hq)).2 ?_⟩
  rwa [mul_comm, hg]

/-- Conversely, the numerator disappears after multiplication by `q`. -/
theorem torus_zsmul_decompose {q : ℕ} (hq : 0 < q) {t : 𝕋} {a : ℤ} {g : ℝ}
    (ht : t = ↑((a : ℝ) / q + g)) : (q : ℤ) • t = ↑((q : ℝ) * g) := by
  rw [ht, torus_zsmul_coe, Int.cast_natCast, mul_add, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'),
    AddCircle.coe_add, torus_coe_int, zero_add]

/-- Residual bound from any rational-plus-error witness, not necessarily the nearest one. -/
theorem torus_norm_le_of_decompose {q : ℕ} (hq : 0 < q) {t : 𝕋} {a : ℤ} {g : ℝ}
    (ht : t = ↑((a : ℝ) / q + g)) : ‖(q : ℤ) • t‖ ≤ (q : ℝ) * |g| := by
  rw [torus_zsmul_decompose hq ht]
  simpa only [abs_mul, abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q)] using torus_norm_coe_le ((q : ℝ) * g)

/-- Raw-residual criterion, in either direction, with no assumption on `E`. -/
theorem torus_norm_le_iff {q : ℕ} (hq : 0 < q) {t : 𝕋} {E : ℝ} :
    ‖(q : ℤ) • t‖ ≤ E ↔ ∃ (a : ℤ) (g : ℝ), t = ↑((a : ℝ) / q + g) ∧ |g| ≤ E / q := by
  refine ⟨torus_decompose hq, ?_⟩
  rintro ⟨a, g, ht, hg⟩
  apply (torus_norm_le_of_decompose hq ht).trans
  simpa only [mul_comm (q : ℝ)] using (le_div_iff₀ (Nat.cast_pos.mpr hq)).1 hg

/-- Normalized criterion: the real error budget is `ε` precisely when the
circle residual budget is `q * ε`. No extra loss from clearing denominators. -/
theorem torus_norm_le_mul_iff {q : ℕ} (hq : 0 < q) {t : 𝕋} {ε : ℝ} :
    ‖(q : ℤ) • t‖ ≤ (q : ℝ) * ε ↔ ∃ (a : ℤ) (g : ℝ), t = ↑((a : ℝ) / q + g) ∧ |g| ≤ ε := by
  rw [torus_norm_le_iff hq, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq.ne')]

/-- Variant for the positive integer denominators returned by Gram elimination. -/
theorem torus_norm_le_mul_iff_int {q : ℤ} (hq : 0 < q) {t : 𝕋} {ε : ℝ} :
    ‖q • t‖ ≤ (q : ℝ) * ε ↔ ∃ (a : ℤ) (g : ℝ), t = ↑((a : ℝ) / q + g) ∧ |g| ≤ ε := by
  lift q to ℕ using hq.le
  simpa only [Int.cast_natCast] using torus_norm_le_mul_iff (t := t) (ε := ε) (Nat.cast_pos.mp hq)

/-- Major-arc membership with a bounded denominator in residual or decomposition form. -/
theorem torus_major_iff {Q : ℕ} {ε : ℝ} {t : 𝕋} :
    (∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ‖(q : ℤ) • t‖ ≤ (q : ℝ) * ε) ↔
      ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ (a : ℤ) (g : ℝ), t = ↑((a : ℝ) / q + g) ∧ |g| ≤ ε := by
  constructor <;> rintro ⟨q, hq, hQ, h⟩
  · exact ⟨q, hq, hQ, (torus_norm_le_mul_iff hq).1 h⟩
  · exact ⟨q, hq, hQ, (torus_norm_le_mul_iff hq).2 h⟩

/-- Equality of rational phases with common positive denominator is exactly
congruence of their signed numerators. -/
theorem torus_div_eq_iff_modEq {q : ℕ} (hq : 0 < q) {a b : ℤ} :
    (↑((a : ℝ) / q) : 𝕋) = ↑((b : ℝ) / q) ↔ a ≡ b [ZMOD (q : ℤ)] := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [← ZMod.toAddCircle_intCast, ← ZMod.toAddCircle_intCast, ZMod.toAddCircle_inj,
    ZMod.intCast_eq_intCast_iff]

/-- One may insist that the numerator is the standard residue in `[0,q)`
without changing the real error or the exact residual. -/
theorem torus_decompose_residue_exact {q : ℕ} (hq : 0 < q) (t : 𝕋) :
    ∃ (a : ℤ) (g : ℝ), 0 ≤ a ∧ a < (q : ℤ) ∧ t = ↑((a : ℝ) / q + g) ∧
      (q : ℝ) * |g| = ‖(q : ℤ) • t‖ := by
  obtain ⟨a, g, ht, hg⟩ := torus_decompose_exact hq t
  have hq' : 0 < (q : ℤ) := Nat.cast_pos.mpr hq
  refine ⟨a % q, g, Int.emod_nonneg _ hq'.ne', Int.emod_lt_of_pos _ hq', ?_, hg⟩
  rw [ht, AddCircle.coe_add, AddCircle.coe_add, (torus_div_eq_iff_modEq hq).2 (Int.mod_modEq a q)]

/-- Integer scalar action on a rational phase multiplies its numerator in `ℤ`. -/
theorem torus_zsmul_div (n a : ℤ) (q : ℕ) :
    n • (↑((a : ℝ) / q) : 𝕋) = ↑(((n * a : ℤ) : ℝ) / q) := by
  rw [torus_zsmul_coe, Int.cast_mul, mul_div_assoc]

/-- Both the multiplier and numerator may be evaluated at arbitrary representatives. -/
theorem torus_zsmul_div_congr {q : ℕ} (hq : 0 < q) {n r a b : ℤ}
    (hn : n ≡ r [ZMOD (q : ℤ)]) (ha : a ≡ b [ZMOD (q : ℤ)]) :
    n • (↑((a : ℝ) / q) : 𝕋) = r • (↑((b : ℝ) / q) : 𝕋) := by
  rw [torus_zsmul_div, torus_zsmul_div, torus_div_eq_iff_modEq hq]
  exact hn.mul ha

/-- Only the rational part can be evaluated at a residue representative `r`.
The smooth lift retains the original signed multiplier `n`. -/
theorem torus_zsmul_split {q : ℕ} (hq : 0 < q) {a : ℤ} {g : ℝ} {t : 𝕋}
    (ht : t = ↑((a : ℝ) / q + g)) {n r : ℤ} (hn : n ≡ r [ZMOD (q : ℤ)]) :
    n • t = r • (↑((a : ℝ) / q) : 𝕋) + ↑((n : ℝ) * g) := by
  rw [ht, AddCircle.coe_add, smul_add, torus_zsmul_div_congr hq hn (Int.ModEq.refl a),
    torus_zsmul_coe n g]

/-- A mixed quadratic chirp splits into a rational phase on residue classes
and the real polynomial error at `n`. The two residues can be chosen independently. -/
theorem torus_chirp_split {q p : ℕ} (hq : 0 < q) (hp : 0 < p) {α β : 𝕋} {a b : ℤ} {g h : ℝ}
    (hα : α = ↑((a : ℝ) / q + g)) (hβ : β = ↑((b : ℝ) / p + h))
    {n r s : ℤ} (hr : n ≡ r [ZMOD (q : ℤ)]) (hs : n ≡ s [ZMOD (p : ℤ)]) :
    n ^ 2 • α + n • β = (r ^ 2 • (↑((a : ℝ) / q) : 𝕋) + s • (↑((b : ℝ) / p) : 𝕋)) +
      ↑((n : ℝ) ^ 2 * g + (n : ℝ) * h) := by
  rw [torus_zsmul_split hq hα (hr.pow 2), torus_zsmul_split hp hβ hs, Int.cast_pow, AddCircle.coe_add]
  abel

/-- Distance to the residue-class phase; the budget involves the size of `n`,
not the sizes of its chosen representatives. -/
theorem torus_chirp_error_le {q p : ℕ} (hq : 0 < q) (hp : 0 < p) {α β : 𝕋} {a b : ℤ} {g h : ℝ}
    (hα : α = ↑((a : ℝ) / q + g)) (hβ : β = ↑((b : ℝ) / p + h))
    {n r s : ℤ} (hr : n ≡ r [ZMOD (q : ℤ)]) (hs : n ≡ s [ZMOD (p : ℤ)]) :
    ‖n ^ 2 • α + n • β - (r ^ 2 • (↑((a : ℝ) / q) : 𝕋) + s • (↑((b : ℝ) / p) : 𝕋))‖ ≤
      (n : ℝ) ^ 2 * |g| + |(n : ℝ)| * |h| := by
  rw [torus_chirp_split hq hp hα hβ hr hs, add_sub_cancel_left]
  apply (torus_norm_coe_le _).trans
  calc
    _ ≤ |(n : ℝ) ^ 2 * g| + |(n : ℝ) * h| := abs_add_le ..
    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]

/-- Multiplicative form of `torus_chirp_split`, with the complex-valued
character used by `E773.chirp` (no import of `E773.Defs` required). -/
theorem torus_chirp_char_split {q p : ℕ} (hq : 0 < q) (hp : 0 < p) {α β : 𝕋} {a b : ℤ} {g h : ℝ}
    (hα : α = ↑((a : ℝ) / q + g)) (hβ : β = ↑((b : ℝ) / p + h))
    {n r s : ℤ} (hr : n ≡ r [ZMOD (q : ℤ)]) (hs : n ≡ s [ZMOD (p : ℤ)]) :
    (AddCircle.toCircle_addChar (n ^ 2 • α + n • β) : ℂ) =
      (AddCircle.toCircle_addChar (r ^ 2 • (↑((a : ℝ) / q) : 𝕋) + s • (↑((b : ℝ) / p) : 𝕋)) : ℂ) *
      (AddCircle.toCircle_addChar (↑((n : ℝ) ^ 2 * g + (n : ℝ) * h) : 𝕋) : ℂ) := by
  rw [torus_chirp_split hq hp hα hβ hr hs, AddChar.map_add_eq_mul, Circle.coe_mul]

end E773.GramElim
