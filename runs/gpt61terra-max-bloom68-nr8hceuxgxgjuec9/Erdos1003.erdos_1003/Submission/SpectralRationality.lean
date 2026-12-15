import Submission.SpectralProducts

/-!
# Arithmetic separation for Fermat products

The lacunarity of Fermat factors forces the square of a product with both
infinitely many selected and omitted factors to be irrational. The proof uses
exact denominators of prefixes and a uniform tail estimate; no conjectures
about the primality of Fermat numbers are assumed.
-/

namespace Erdos1003.Spectral

open scoped Nat Topology
open Finset Filter

/-- An element of a positive natural product is at most that product. -/
lemma fermatDenominator_ge_factor {s : ℕ → Bool} {i j : ℕ}
    (hij : i < j) (hs : s i = true) : Nat.fermatNumber i ≤ fermatDenominator s j := by
  have hle := Finset.single_le_prod' (s := Finset.range j)
    (f := fun k => if s k then Nat.fermatNumber k else 1) (by
      intro k hk
      by_cases hh : s k = true
      · simp [hh]
        have := Nat.two_lt_fermatNumber k
        omega
      · simp [Bool.eq_false_of_not_eq_true hh]) (Finset.mem_range.mpr hij)
  simpa [fermatDenominator, hs] using hle

/-- A selected factor at or beyond the cutoff makes the limit strictly smaller
than that prefix. -/
lemma fermatLimit_lt_partial_of_selected_after {s : ℕ → Bool} {j i : ℕ}
    (hji : j ≤ i) (hs : s i = true) : fermatLimit s < fermatPartial s j := by
  have hlim : fermatLimit s ≤ fermatPartial s (i+1) := fermatLimit_le_partial s (i+1)
  have hstep : fermatPartial s (i+1) < fermatPartial s i := by
    rw [fermatPartial_succ, hs]
    simpa using mul_lt_mul_of_pos_left (fermatFactor_lt_one i) (fermatPartial_pos s i)
  exact (hlim.trans_lt hstep).trans_le ((fermatPartial_antitone s) hji)

/-- The absolute error in the square of a prefix is at most twice the usual
tail error. -/
lemma fermatLimit_square_error (s : ℕ → Bool) (j : ℕ) :
    fermatPartial s j ^ 2 - fermatLimit s ^ 2 ≤ 2 / (fermatPower j : ℝ) := by
  have ht := fermatLimit_tail_bound s j
  have hp := fermatPartial_le_one s j
  have hl := fermatLimit_le_one s
  have hpos := fermatLimit_pos s
  have htpos : (0:ℝ) < fermatPower j := by have := fermatPower_ge_two j; linarith
  have hm : (fermatPartial s j - fermatLimit s) *
      (fermatPartial s j + fermatLimit s) ≤ (1 / (fermatPower j : ℝ)) * 2 := by
    apply mul_le_mul ht.2 (by linarith) (by linarith) (by positivity)
  simp only [div_eq_mul_inv] at hm ⊢
  nlinarith

/-- Turning a rational square approximation into the elementary integer
separation contradiction. -/
lemma rational_square_separation {a b A B H t : ℕ}
    (hb : 0 < b) (hB : 0 < B) (ht : 0 < t)
    (hHB : H*B < t) (hH : 2*b < H^2)
    (hstrict : (a : ℝ) / b < ((A : ℝ) / B)^2)
    (hupper : ((A : ℝ) / B)^2 - (a : ℝ) / b ≤ 2 / (t : ℝ)^2) : False := by
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hBR : (0:ℝ) < B := by exact_mod_cast hB
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have hbne : (b : ℝ) ≠ 0 := ne_of_gt hbR
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBR
  have htne : (t : ℝ) ≠ 0 := ne_of_gt htR
  have hstrictmul := mul_lt_mul_of_pos_right hstrict (show (0:ℝ) < (b:ℝ)*(B:ℝ)^2 by positivity)
  have hstrictR : (a:ℝ)*(B:ℝ)^2 < (b:ℝ)*(A:ℝ)^2 := by
    convert hstrictmul using 1 <;> (try field_simp [hbne, hBne, htne]) <;> (try ring)
    all_goals first | rfl | simp
  have hstrictN : a*B^2 < b*A^2 := by exact_mod_cast hstrictR
  have huppmul := mul_le_mul_of_nonneg_right hupper
    (show (0:ℝ) ≤ (b:ℝ)*(B:ℝ)^2*(t:ℝ)^2 by positivity)
  have huppR : ((b:ℝ)*(A:ℝ)^2 - (a:ℝ)*(B:ℝ)^2) * (t:ℝ)^2 ≤
      2*(b:ℝ)*(B:ℝ)^2 := by
    convert huppmul using 1 <;> (try field_simp [hbne, hBne, htne]) <;> (try ring)
    all_goals first | rfl | simp
  have hsub : ((b*A^2 - a*B^2 : ℕ) : ℝ) =
      (b:ℝ)*(A:ℝ)^2 - (a:ℝ)*(B:ℝ)^2 := by
    rw [Nat.cast_sub hstrictN.le]
    push_cast
    rfl
  have huppN : (b*A^2 - a*B^2)*t^2 ≤ 2*b*B^2 := by
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hsub]
    exact huppR
  exact square_denominator_separation a b A B H t hB hHB hH hstrictN huppN

/-- If both selected and omitted Fermat indices are unbounded, the square of
the associated limit cannot equal any nonnegative rational number. -/
theorem fermatLimit_square_not_nat_ratio (s : ℕ → Bool)
    (hselected : ∀ j, ∃ i, j ≤ i ∧ s i = true)
    (homitted : ∀ j, ∃ i, j ≤ i ∧ s i = false)
    {a b : ℕ} (hb : 0 < b) :
    fermatLimit s ^ 2 ≠ (a : ℝ) / b := by
  intro heq
  obtain ⟨i, hi, hsi⟩ := homitted (2*b+1)
  obtain ⟨j, hj, hsj⟩ := homitted (i+1)
  let H := fermatDenominator (fun k => !(s k)) j
  let B := fermatDenominator s (j+1)
  let A := fermatNumerator s (j+1)
  let t := fermatPower j
  have hiF : i ≤ Nat.fermatNumber i := Nat.fermatNumber_strictMono.id_le i
  have hHi : Nat.fermatNumber i ≤ H := by
    apply fermatDenominator_ge_factor (show i < j by omega)
    simp [hsi]
  have hHlarge : 2*b < H := by omega
  have hH : 2*b < H^2 := by nlinarith
  have hBpos : 0 < B := fermatDenominator_pos s (j+1)
  have hBsame : B = fermatDenominator s j := by
    simp [B, fermatDenominator, Finset.prod_range_succ, hsj]
  have hHB : H*B < t := by
    rw [hBsame]
    have he := fermatDenominator_complement_balance s j
    dsimp [H, t]
    nlinarith
  have ht : 0 < t := fermatPower_pos_nat j
  obtain ⟨u, hu, hsu⟩ := hselected (j+1)
  have hlt : fermatLimit s < fermatPartial s (j+1) :=
    fermatLimit_lt_partial_of_selected_after hu hsu
  have hsquare : fermatLimit s ^ 2 < fermatPartial s (j+1) ^ 2 := by
    nlinarith [fermatLimit_pos s, fermatPartial_pos s (j+1)]
  have hstrict : (a:ℝ)/b < ((A:ℝ)/B)^2 := by
    rw [← heq, ← fermatPartial_eq_num_div_den]
    exact hsquare
  have herr := fermatLimit_square_error s (j+1)
  have htcast : (fermatPower (j+1) : ℝ) = (t:ℝ)^2 := by
    simp [t, fermatPower_succ]
  rw [htcast, heq, fermatPartial_eq_num_div_den] at herr
  have hupper : ((A:ℝ)/B)^2 - (a:ℝ)/b ≤ 2/(t:ℝ)^2 := by
    simpa [A, B] using herr
  exact rational_square_separation hb hBpos ht hHB hH hstrict hupper

/-- Every nonnegative rational real has a representation by natural numerator
and positive natural denominator. -/
lemma nonneg_rat_cast_nat_ratio {q : ℚ} (hq : 0 ≤ q) :
    ∃ a b : ℕ, 0 < b ∧ (q : ℝ) = (a : ℝ) / b := by
  refine ⟨q.num.natAbs, q.den, q.den_pos, ?_⟩
  rw [Rat.cast_def]
  have hnum : (q.num.natAbs : ℤ) = q.num :=
    Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)
  have hnumR : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
    have hcast := congrArg (fun z : ℤ => (z : ℝ)) hnum
    simpa only [Int.cast_natCast] using hcast
  rw [hnumR]

/-- A Fermat product with infinitely many present and missing factors has an
irrational square (and hence is itself irrational). -/
theorem fermatLimit_square_irrational (s : ℕ → Bool)
    (hselected : ∀ j, ∃ i, j ≤ i ∧ s i = true)
    (homitted : ∀ j, ∃ i, j ≤ i ∧ s i = false) :
    Irrational (fermatLimit s ^ 2) := by
  rintro ⟨q, hq⟩
  have hqn : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp (by rw [hq]; positivity)
  obtain ⟨a, b, hb, hab⟩ := nonneg_rat_cast_nat_ratio hqn
  exact fermatLimit_square_not_nat_ratio s hselected homitted hb (hq.symm.trans hab)

/-- Complete rationality classification for squares of selected Fermat products. -/
theorem fermatLimit_square_rational_iff_eventually_constant (s : ℕ → Bool) :
    (∃ q : ℚ, (q : ℝ) = fermatLimit s ^ 2) ↔
      (∃ J, ∀ i ≥ J, s i = true) ∨ (∃ J, ∀ i ≥ J, s i = false) := by
  constructor
  · intro hrat
    by_contra hnot
    have hselected : ∀ j, ∃ i, j ≤ i ∧ s i = true := by
      intro j
      by_contra hn
      push_neg at hn
      apply hnot
      right
      refine ⟨j, ?_⟩
      intro i hi
      exact Bool.eq_false_of_not_eq_true (hn i hi)
    have homitted : ∀ j, ∃ i, j ≤ i ∧ s i = false := by
      intro j
      by_contra hn
      push_neg at hn
      apply hnot
      left
      refine ⟨j, ?_⟩
      intro i hi
      by_cases hh : s i = true
      · exact hh
      · exact False.elim (hn i hi (Bool.eq_false_of_not_eq_true hh))
    exact (fermatLimit_square_irrational s hselected homitted) hrat
  · rintro (⟨J, h⟩ | ⟨J, h⟩)
    · obtain ⟨q, hq⟩ := fermatLimit_rational_of_eventually_true h
      refine ⟨q^2, ?_⟩
      simp [hq]
    · obtain ⟨q, hq⟩ := fermatLimit_rational_of_eventually_false h
      refine ⟨q^2, ?_⟩
      simp [hq]

end Erdos1003.Spectral
