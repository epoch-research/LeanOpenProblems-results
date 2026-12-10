import Submission.RawMask
import Submission.AntiSigns

/-!
# Root counts for the raw local mask

Completing the square identifies each fiber with the square roots of a single
field element. Along a fixed tag sum, the only character factors that vary
are the two prescribed Legendre signs.
-/

namespace Erdos66.RawMask

open Finset

/-- The coefficient belonging to a tag, reduced in the prime field. -/
abbrev tagSlope (p a : ℕ) {K : ℕ} (i : Fin K) : ZMod p := (a + i.val : ℕ)

/-- Completing the square without division by two. -/
theorem complete_square_iff {F : Type*} [Field F] {u v x X Y : F}
    (hu : u ≠ 0) (hv : v ≠ 0) (hU : u + v ≠ 0) :
    x ^ 2 / u + (X - x) ^ 2 / v = Y ↔
      ((u + v) * x - u * X) ^ 2 = u * v * ((u + v) * Y - X ^ 2) := by
  constructor
  · intro h
    field_simp [hu, hv] at h
    linear_combination (u + v) * h
  · intro h
    field_simp [hu, hv]
    apply mul_left_cancel₀ hU
    linear_combination h

variable {a K p : ℕ} [Fact p.Prime]

/-- No tag slope vanishes under the size hypotheses of `Seed`. -/
theorem tagSlope_ne_zero (ha : 0 < a) (hlarge : 2 * (a + K) < p) (i : Fin K) :
    tagSlope p a i ≠ 0 := by
  have hi := i.isLt
  exact mt (ZMod.natCast_eq_zero_iff _ _).1 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

/-- The sum of two tag slopes is positive and strictly below `p` before reduction. -/
theorem tagSlope_add_ne_zero (ha : 0 < a) (hlarge : 2 * (a + K) < p) (i j : Fin K) :
    tagSlope p a i + tagSlope p a j ≠ 0 := by
  have hi := i.isLt
  have hj := j.isLt
  rw [tagSlope, tagSlope, ← Nat.cast_add, ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- A first abscissa lies in the raw fiber exactly when its affine transform
is a square root of the indicated radicand. -/
theorem mem_roots_iff_sq (ha : 0 < a) (hlarge : 2 * (a + K) < p) (i j : Fin K)
    (X Y x : ZMod p) :
    x ∈ roots a i j X Y ↔
      ((tagSlope p a i + tagSlope p a j) * x - tagSlope p a i * X) ^ 2 =
        tagSlope p a i * tagSlope p a j * ((tagSlope p a i + tagSlope p a j) * Y - X ^ 2) := by
  rw [roots, mem_filter_univ]
  exact complete_square_iff (tagSlope_ne_zero ha hlarge i) (tagSlope_ne_zero ha hlarge j)
    (tagSlope_add_ne_zero ha hlarge i j)

/-- Exact fiber size, including the case of a zero radicand (one root). -/
theorem roots_card_eq (ha : 0 < a) (hlarge : 2 * (a + K) < p) (i j : Fin K)
    (X Y : ZMod p) :
    ((roots a i j X Y).card : ℤ) = quadraticChar (ZMod p)
      (tagSlope p a i * tagSlope p a j * ((tagSlope p a i + tagSlope p a j) * Y - X ^ 2)) + 1 := by
  let u := tagSlope p a i
  let v := tagSlope p a j
  let D := u * v * ((u + v) * Y - X ^ 2)
  have hcard : (roots a i j X Y).card = {z : ZMod p | z ^ 2 = D}.toFinset.card := by
    apply card_equiv ((Equiv.mulLeft₀ (u + v) (tagSlope_add_ne_zero ha hlarge i j)).trans
      (Equiv.subRight (u * X)))
    intro x
    rw [Set.mem_toFinset]
    exact mem_roots_iff_sq ha hlarge i j X Y x
  rw [hcard]
  exact quadraticChar_card_sqrts (by rw [ZMod.ringChar_zmod_n]; omega) D

private theorem abs_char_le_one (z : ZMod p) : |quadraticChar (ZMod p) z| ≤ 1 :=
  Int.abs_le_one_iff.2 (quadraticChar_isQuadratic _ _)

/-- The `few` bound for a raw local seed. -/
theorem roots_card_le (ha : 0 < a) (hlarge : 2 * (a + K) < p) (i j : Fin K)
    (X Y : ZMod p) : (roots a i j X Y).card ≤ 2 := by
  suffices h : ((roots a i j X Y).card : ℤ) ≤ 1 + 1 by exact_mod_cast h
  rw [roots_card_eq ha hlarge]
  exact add_le_add_left ((le_abs_self _).trans (abs_char_le_one _)) 1

/-- The ordered tag-pair sum is exactly the integer convolution in `antiSum`. -/
theorem sum_pairs_eq_antiSum (eps : Fin K → ℤ) (H : ℕ) :
    ∑ t ∈ pairs K H, eps t.1 * eps t.2 = antiSum eps H := by
  rw [pairs, sum_filter, Fintype.sum_prod_type, antiSum]
  apply sum_congr rfl
  intro i _
  by_cases h : i.val ≤ H ∧ H - i.val < K
  · let j : Fin K := ⟨H - i.val, h.2⟩
    have hpair (k : Fin K) : i.val + k.val = H ↔ k = j := by
      constructor
      · intro hk
        apply Fin.ext
        dsimp [j]
        omega
      · rintro rfl
        dsimp [j]
        omega
    simp only [hpair, sum_ite_eq', mem_univ, if_true, dif_pos h]
    rfl
  · have hn (k : Fin K) : i.val + k.val ≠ H := by have := k.isLt; omega
    simp only [hn, if_false, sum_const_zero, dif_neg h]

/-- At a fixed tag sum the discriminant contributes only one common character
factor to the root-count discrepancy. -/
theorem sum_roots_sub_one_eq (ha : 0 < a) (hlarge : 2 * (a + K) < p) (eps : Fin K → ℤ)
    (heps : ∀ i, legendreSym p (a + i.val : ℕ) = eps i) (H : ℕ) (X Y : ZMod p) :
    (∑ t ∈ pairs K H, (((roots a t.1 t.2 X Y).card : ℤ) - 1)) =
      quadraticChar (ZMod p) (((2 * a + H : ℕ) : ZMod p) * Y - X ^ 2) * antiSum eps H := by
  have chi (i : Fin K) : quadraticChar (ZMod p) (tagSlope p a i) = eps i := by
    simpa only [legendreSym, Int.cast_natCast, tagSlope] using heps i
  rw [← sum_pairs_eq_antiSum, mul_sum]
  apply sum_congr rfl
  intro ⟨i, j⟩ ht
  have hij : i.val + j.val = H := (mem_filter.mp ht).2
  have hU : tagSlope p a i + tagSlope p a j = ((2 * a + H : ℕ) : ZMod p) := by
    rw [tagSlope, tagSlope, ← Nat.cast_add]
    exact congrArg (fun n : ℕ => (n : ZMod p)) (by omega)
  change ((roots a i j X Y).card : ℤ) - 1 = _ * (eps i * eps j)
  rw [roots_card_eq ha hlarge, hU, map_mul, map_mul, chi i, chi j]
  ring

/-- Uniform discrepancy for `Seed.flat`, with no restriction on the target `H`. -/
theorem flat_from_signs (ha : 0 < a) (hlarge : 2 * (a + K) < p) (eps : Fin K → ℤ)
    (heps : ∀ i, legendreSym p (a + i.val : ℕ) = eps i) (H : ℕ) (X Y : ZMod p) :
    |(∑ t ∈ pairs K H, (((roots a t.1 t.2 X Y).card : ℝ) - 1))| ≤ (|antiSum eps H| : ℝ) := by
  have h : |(∑ t ∈ pairs K H, (((roots a t.1 t.2 X Y).card : ℤ) - 1))| ≤ |antiSum eps H| := by
    rw [sum_roots_sub_one_eq ha hlarge eps heps, abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_char_le_one _) (abs_nonneg (antiSum eps H))
  exact_mod_cast h

end Erdos66.RawMask
