import Submission.PC.Interface

/-!
# Equal-hash chords in an ordinary radix chart

All velocities below are compared by cross-multiplication in `ℤ`. In particular, no
inverse of a gap or of `R - B` is used. The chart identities are explicit hypotheses,
so that this module needs only the definitions of `PC.hash` and `PC.digit`.
-/

namespace PC
open Finset

/-- A zero radix sum with signed coefficients of absolute value strictly less than
its positive radix has all coefficients zero. -/
theorem signed_radix_eq_zero {R : ℤ} (hR : 0 < R) {t : ℕ} (e : ℕ → ℤ)
    (hb : ∀ i < t, |e i| < R) (hs : ∑ i ∈ range t, R ^ i * e i = 0) :
    ∀ i < t, e i = 0 := by
  induction t generalizing e with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ t ih =>
    let tail := ∑ i ∈ range t, R ^ i * e (i + 1)
    have hsplit : R * tail + e 0 = 0 := by
      rw [sum_range_succ'] at hs
      simpa only [tail, pow_zero, one_mul, pow_succ', mul_assoc, ← mul_sum] using hs
    -- Reduction modulo R: the constant coefficient is divisible by R, but smaller.
    have hdvd : R ∣ e 0 := ⟨-tail, by linear_combination hsplit⟩
    have he0 : e 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
      rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hR]
      exact hb 0 (Nat.zero_lt_succ t)
    have ht : tail = 0 := by
      rw [he0, add_zero] at hsplit
      exact (mul_eq_zero.mp hsplit).resolve_left hR.ne'
    have htail := ih (fun i => e (i + 1)) (fun i hi => hb (i + 1) (Nat.succ_lt_succ hi)) ht
    intro i hi
    cases i with
    | zero => exact he0
    | succ i => exact htail i (Nat.lt_of_succ_lt_succ hi)

/-- Dissociation at the hash radix, with the uniform `2*k²` bound on signed
coefficients. The conclusion concerns exactly the indices of the finite sum. -/
theorem radix_dissociation {k t R : ℕ} (hR : R = 4 * k ^ 2 + 1) (e : ℕ → ℤ)
    (hb : ∀ i < t, |e i| ≤ 2 * (k : ℤ) ^ 2)
    (hs : ∑ i ∈ range t, (R : ℤ) ^ i * e i = 0) : ∀ i < t, e i = 0 := by
  have hR' : (R : ℤ) = 4 * (k : ℤ) ^ 2 + 1 := by exact_mod_cast hR
  have hlarge : 2 * (k : ℤ) ^ 2 < (R : ℤ) := by nlinarith [sq_nonneg (k : ℤ)]
  exact signed_radix_eq_zero (by rw [hR']; positivity) e
    (fun i hi => lt_of_le_of_lt (hb i hi) hlarge) hs

/-- The determinant comparing the slopes of `f` on two chords of sample times. -/
private def chordDet {k : ℕ} (x y u v : Fin k) (f : ℕ → ℤ) : ℤ :=
  ((v.val : ℤ) - u.val) * (f y.val - f x.val) -
  ((y.val : ℤ) - x.val) * (f v.val - f u.val)

private theorem chordDet_bound {k : ℕ} (x y u v : Fin k) (f : ℕ → ℕ)
    (hf : ∀ j < k, f j ≤ j) :
    |chordDet x y u v (fun j => (f j : ℤ))| ≤ 2 * (k : ℤ) ^ 2 := by
  have diff (m n : ℕ) (hm : m ≤ k) (hn : n ≤ k) : |(m : ℤ) - n| ≤ (k : ℤ) := by
    apply abs_le.mpr
    omega
  have prod (a b c d : Fin k) :
      |((b.val : ℤ) - a.val) * ((f d.val : ℤ) - f c.val)| ≤ (k : ℤ) * k := by
    rw [abs_mul]
    exact mul_le_mul (diff _ _ b.isLt.le a.isLt.le)
      (diff _ _ ((hf _ d.isLt).trans d.isLt.le) ((hf _ c.isLt).trans c.isLt.le))
      (abs_nonneg _) (by positivity)
  unfold chordDet
  calc
    _ ≤ _ := abs_sub _ _
    _ ≤ (k : ℤ) * k + k * k := add_le_add (prod u v x y) (prod x y u v)
    _ = 2 * (k : ℤ) ^ 2 := by ring

private theorem chordDet_radix {k : ℕ} (x y u v : Fin k) (R : ℤ) (t : ℕ)
    (f : ℕ → ℕ → ℤ) :
    chordDet x y u v (fun j => ∑ i ∈ range t, R ^ i * f i j) =
      ∑ i ∈ range t, R ^ i * chordDet x y u v (f i) := by
  simp only [chordDet, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- Any two equal-hash chords in one chart have the same digit velocity, compared
in `ℤ` without division. The common hash value of the first pair need not equal
that of the second pair. The hypotheses use the full-range hash correction, so the
zero top carry need not be supplied again. The chord endpoints can be in any order. -/
theorem common_digit_velocity {k t B R a d : ℕ} (hR : R = 4 * k ^ 2 + 1) (hRB : R < B)
    (C : ℕ → ℕ → ℕ) (hC : ∀ i j, j < k → C i j ≤ j) (h0 : ∀ j < k, C 0 j = 0)
    (hhash : ∀ j < k, (hash B R t (a + j * d) : ℤ) =
      (hash B R t a : ℤ) + (j : ℤ) * hash B R t d +
        ((R : ℤ) - B) * (∑ i ∈ range t, (R : ℤ) ^ i * (C (i + 1) j : ℤ)))
    (hdigit : ∀ j < k, ∀ i < t, (digit B (a + j * d) i : ℤ) =
      (digit B a i : ℤ) + (j : ℤ) * digit B d i + (C i j : ℤ) - (B : ℤ) * C (i + 1) j)
    (x y u v : Fin k)
    (hxy : hash B R t (a + x.val * d) = hash B R t (a + y.val * d))
    (huv : hash B R t (a + u.val * d) = hash B R t (a + v.val * d)) :
    ∀ i < t, ((v.val : ℤ) - u.val) *
        ((digit B (a + y.val * d) i : ℤ) - digit B (a + x.val * d) i) =
      ((y.val : ℤ) - x.val) *
        ((digit B (a + v.val * d) i : ℤ) - digit B (a + u.val * d) i) := by
  let S (j : ℕ) : ℤ := ∑ i ∈ range t, (R : ℤ) ^ i * (C (i + 1) j : ℤ)
  -- The two hash differences vanish, and their raw linear slopes cancel.
  have hprod : ((R : ℤ) - B) * chordDet x y u v S = 0 := by
    have hz : chordDet x y u v (fun j => (hash B R t (a + j * d) : ℤ)) = 0 := by
      simp [chordDet, hxy, huv]
    dsimp only [chordDet, S] at hz ⊢
    rw [hhash _ y.isLt, hhash _ x.isLt, hhash _ v.isLt, hhash _ u.isLt] at hz
    linear_combination hz
  have hne : (R : ℤ) - B ≠ 0 := sub_ne_zero.mpr (ne_of_lt (by exact_mod_cast hRB))
  have hrad : (∑ i ∈ range t, (R : ℤ) ^ i *
      chordDet x y u v (fun j => (C (i + 1) j : ℤ))) = 0 := by
    rw [← chordDet_radix x y u v (R : ℤ) t (fun i j => (C (i + 1) j : ℤ))]
    exact (mul_eq_zero.mp hprod).resolve_left hne
  -- Each carry determinant is small, hence vanishes separately.
  have hout := radix_dissociation hR _ (fun i _ =>
    chordDet_bound x y u v (C (i + 1)) (hC (i + 1))) hrad
  intro i hi
  have hin : chordDet x y u v (fun j => (C i j : ℤ)) = 0 := by
    cases i with
    | zero => simp [chordDet, h0 _ x.isLt, h0 _ y.isLt, h0 _ u.isLt, h0 _ v.isLt]
    | succ i => exact hout i (by omega)
  have hnext := hout i hi
  unfold chordDet at hin hnext
  rw [hdigit _ y.isLt i hi, hdigit _ x.isLt i hi, hdigit _ v.isLt i hi, hdigit _ u.isLt i hi]
  linear_combination hin - (B : ℤ) * hnext

end PC
