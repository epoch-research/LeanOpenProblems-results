import Submission.FrameRectGoodMass
import Submission.FrameGCD

/-! # Weighted good rectangles for a primitive Pythagorean short box (f118 §2)

`frame_good_rectangle_le` uses the actual fourfold product law of `FrameLag.triplesOf`.
There are no rectangle, fixed-frame counting, or one-row sieve estimates among its
hypotheses. `frame_good_rectangle_maxTau` chooses the concrete divisor maximum. -/

noncomputable section
namespace Erdos773.FrameRectGood
open Finset FrameLag
open scoped BigOperators

/-- Three signed coefficients in f219/f118 order. -/
def signed (i : Fin 3) (u : Row) : ℤ := coeff i u.1 u.2

def mag (i : Fin 3) (u : Row) : ℕ := (signed i u).natAbs

/-- Product of the two *other* determinant magnitudes in this frame. -/
def period : Fin 3 → Row → ℕ
  | 0, u => mag 1 u * mag 2 u
  | 1, u => mag 0 u * mag 2 u
  | 2, u => mag 0 u * mag 1 u

/-- The determinant product is literally the signed-frame congruence sieve's key. -/
theorem mag_mul_period (i : Fin 3) (u : Row) : mag i u * period i u = FrameBox.key u := by
  have h : FrameBox.key u = mag 0 u * mag 1 u * mag 2 u := by
    simp [FrameBox.key, FrameCongruence.F, mag, signed, coeff, Int.natAbs_mul]
  rw [h]; fin_cases i
  · change mag 0 u * (mag 1 u * mag 2 u) = _; ac_rfl
  · change mag 1 u * (mag 0 u * mag 2 u) = _; ac_rfl
  · change mag 2 u * (mag 0 u * mag 1 u) = _; ac_rfl

theorem period_eq_key_div (i : Fin 3) (u : Row) (hd : 0 < mag i u) :
    period i u = FrameBox.key u / mag i u := by
  rw [← mag_mul_period i, Nat.mul_div_cancel_left _ hd]

/-- Input to the one-frame sieve: only the short box, primitive opposite-parity rows,
and actual row weights. `Kbox` is independent of the lag/length constant `K`. -/
structure Sieve (U : Finset Row) (p : Row → ℝ) (H M B : ℕ) (Kbox Crow : ℝ) : Prop where
  B_pos : 0 < B
  cutoff : B^4 ≤ M
  box : U ⊆ FrameBox.box H ×ˢ FrameBox.box H
  good : ∀ u ∈ U, FrameBox.Good u
  Kbox_one : 1 ≤ Kbox
  radius : (H:ℝ) ≤ Kbox*M
  Crow_nonneg : 0 ≤ Crow
  nonneg : ∀ u ∈ U, 0 ≤ p u
  subprob : ∑ u ∈ U, p u ≤ 1
  cap : ∀ u ∈ U, p u ≤ Crow/(M:ℝ)^2

variable {U : Finset Row} {A : Row → Finset ℤ} {p : Row → ℝ} {q : Row → ℤ → ℝ}
variable {H M B P : ℕ} {Kbox Crow K H₀ D N T : ℝ}

/-- On a nonempty divisibility fiber, `t` is bounded by a supported positive key.
Consequently the divisor envelope need not be extended to `M` when `M` is larger. -/
theorem Sieve.key_law (S : Sieve U p H M B Kbox Crow) {J : ℕ}
    (keys : ∀ u ∈ U, 0 < FrameBox.key u ∧ FrameBox.key u ≤ J) (hT : 0 ≤ T)
    (divcap : ∀ n : ℕ, n ≤ J → (n.divisors.card:ℝ) ≤ T) {t : ℕ} (ht : 0 < t) (htM : t ≤ M) :
    (t:ℝ) * ∑ u ∈ FrameBox.modRows U t, p u ≤ 9*Kbox^2*Crow*T^3 := by
  have hC := S.Crow_nonneg
  by_cases h : (FrameBox.modRows U t).Nonempty
  · obtain ⟨u,hu⟩ := h
    obtain ⟨hm,hdvd⟩ := mem_filter.mp hu
    have htJ := (Nat.le_of_dvd (keys u hm).1 hdvd).trans (keys u hm).2
    have hM : 0 < M := (pow_pos S.B_pos 4).trans_le S.cutoff
    exact (FrameBox.mul_modRows_mass U hM ht htM S.box S.good p S.Kbox_one S.radius hC S.cap).trans
      (by gcongr; exact divcap t htJ)
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty, mul_zero]; positivity

/-- Literal rectangle, six gcd tests and real table-period ratio on the original four draws. -/
abbrev frameMass (i : Fin 3) (U : Finset Row) (A : Row → Finset ℤ) (p : Row → ℝ)
    (q : Row → ℤ → ℝ) (B : ℕ) := fourMass (triplesOf U A) (joint p q) (lag i)
      (FrameBox.key ∘ row) (period i ∘ row) B

/-- f118 §2 with separated constants and no asymptotic notation. The universal `lengths`
conditions are applied to the fourth frozen row only. Zero lags are allowed. -/
theorem frame_good_rectangle_le (S : Sieve U p H M B Kbox Crow) (L : Conditional U A q K H₀)
    (i : Fin 3) (hK : 0 < K) (hH : 0 < H₀) (hD : 0 < D) (scale : D*H₀=N)
    (lengths : ∀ u ∈ U, D ≤ K*(mag i u) ∧ (mag i u:ℝ) ≤ K*H₀)
    (hd : ∀ u ∈ U, 0 < mag i u ∧ mag i u ≤ P) (hs : ∀ u ∈ U, 0 < period i u ∧ period i u ≤ P)
    (divcap : ∀ n : ℕ, n ≤ P^4 → (n.divisors.card:ℝ) ≤ T) :
    N * frameMass i U A p q B ≤ 27*K^8 * (T * (9*Kbox^2*Crow*T^3))^3 := by
  have hT : 0 ≤ T := (Nat.cast_nonneg _).trans (divcap 0 (Nat.zero_le _))
  have hC := S.Crow_nonneg
  have keyBound (u : Row) (hu : u ∈ U) : 0 < FrameBox.key u ∧ FrameBox.key u ≤ P^4 := by
    rw [← mag_mul_period i u]
    refine ⟨Nat.mul_pos (hd u hu).1 (hs u hu).1, ?_⟩
    calc
      _ ≤ P*P := Nat.mul_le_mul (hd u hu).2 (hs u hu).2
      _ = P^2 := (sq P).symm
      _ ≤ P^4 := Nat.pow_le_pow_right (lt_of_lt_of_le (hd u hu).1 (hd u hu).2) (by decide)
  exact rectMass_le_of_law (signed i) FrameBox.key (period i) L hK hH hD scale lengths S.B_pos
    S.cutoff (by positivity) hT hd hs (fun u _ ↦ mag_mul_period i u) S.nonneg S.subprob
    (fun _ ht hle ↦ S.key_law keyBound hT divcap ht hle) divcap

theorem divcap_maxTau {J n : ℕ} (h : n ≤ J) : (n.divisors.card:ℝ) ≤ (maxTau J:ℝ) := by
  by_cases hn : n=0
  · simp [hn]
  · exact_mod_cast (le_sup (s := Icc 1 J) (f := fun j : ℕ ↦ j.divisors.card)
      (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn,h⟩))

/-- The concrete finite maximum `T` through `P⁴` suffices, without a divisor hypothesis. -/
theorem frame_good_rectangle_maxTau (S : Sieve U p H M B Kbox Crow) (L : Conditional U A q K H₀)
    (i : Fin 3) (hK : 0 < K) (hH : 0 < H₀) (hD : 0 < D) (scale : D*H₀=N)
    (lengths : ∀ u ∈ U, D ≤ K*(mag i u) ∧ (mag i u:ℝ) ≤ K*H₀)
    (hd : ∀ u ∈ U, 0 < mag i u ∧ mag i u ≤ P) (hs : ∀ u ∈ U, 0 < period i u ∧ period i u ≤ P) :
    let T : ℝ := maxTau (P^4)
    N * frameMass i U A p q B ≤ 27*K^8 * (T * (9*Kbox^2*Crow*T^3))^3 :=
  frame_good_rectangle_le S L i hK hH hD scale lengths hd hs (fun _ ↦ divcap_maxTau)

end Erdos773.FrameRectGood
