import Submission.SpectralRatHeight

/-!
# A height obstruction for limiting Fermat-prime products

When the ratio of two such products is rational, its rational height is
zero, at least four, or at most minus four. The known composite sixth Fermat
number is responsible for the gap around height one.
-/

namespace Erdos1003.Spectral

open scoped Nat Topology
open Finset Filter
open Erdos1003.Partial

lemma fermatTail_eq_of_eventually_equal {s t : ℕ → Bool} {J : ℕ}
    (h : ∀ i ≥ J, s i = t i) : fermatTail s J = fermatTail t J := by
  funext i
  by_cases hi : i < J
  · simp [fermatTail, hi]
  · have hji : J ≤ i := Nat.le_of_not_gt hi
    simp [fermatTail, hi, h i hji]

/-- Equal signed tails cancel exactly, even if each tail has infinite support. -/
theorem fermatLimit_div_eq_partial_of_eventually_equal {s t : ℕ → Bool} {J : ℕ}
    (h : ∀ i ≥ J, s i = t i) :
    fermatLimit s / fermatLimit t = fermatPartial s J / fermatPartial t J := by
  have ht : fermatTail s J = fermatTail t J := fermatTail_eq_of_eventually_equal h
  apply (div_eq_div_iff (ne_of_gt (fermatLimit_pos t))
    (ne_of_gt (fermatPartial_pos t J))).mpr
  rw [← fermatLimit_tail_split s J, ← fermatLimit_tail_split t J, ht]
  ring

lemma fermatLimit_false : fermatLimit (fun _ => false) = 1 := by
  have h : ∀ i ≥ 0, (fun _ : ℕ => false) i = false := by simp
  rw [fermatLimit_eq_partial_of_eventually_false h]
  simp [fermatPartial]

/-- When all later signs are positive, the full infinite product supplies the
exact factor one half and the finite full prefix corrects for earlier indices. -/
theorem fermatLimit_pos_tail_formula {s t : ℕ → Bool} {J : ℕ}
    (h : ∀ i ≥ J, s i = true ∧ t i = false) :
    (fermatLimit s / fermatLimit t) * fermatFull J =
      (1/2 : ℝ) * (fermatPartial s J / fermatPartial t J) := by
  have hs : fermatTail s J = fermatTail (fun _ => true) J := by
    apply fermatTail_eq_of_eventually_equal
    intro i hi
    exact (h i hi).1
  have ht : fermatTail t J = (fun _ => false) := by
    funext i
    by_cases hi : i < J
    · simp [fermatTail, hi]
    · have hji : J ≤ i := Nat.le_of_not_gt hi
      simp [fermatTail, hi, (h i hji).2]
  have hS : fermatLimit s = fermatPartial s J * fermatLimit (fermatTail (fun _ => true) J) := by
    rw [← fermatLimit_tail_split s J, hs]
  have hT : fermatLimit t = fermatPartial t J := by
    rw [← fermatLimit_tail_split t J, ht, fermatLimit_false, mul_one]
  have hF : fermatFull J * fermatLimit (fermatTail (fun _ => true) J) = (1/2 : ℝ) := by
    have hh := fermatLimit_tail_split (fun _ => true) J
    rw [fermatFull_limit] at hh
    have hpartial : fermatPartial (fun _ => true) J = fermatFull J := by
      simp [fermatPartial, fermatFull]
    rw [hpartial] at hh
    exact hh
  rw [hS, hT, ← hF]
  field_simp [ne_of_gt (fermatPartial_pos t J)]
  <;> ring

/-- If the signed difference is eventually zero, its rational height is zero. -/
theorem fermatPrime_zero_tail_height {s t : ℕ → Bool} {J : ℕ}
    (hs : ∀ i, s i = true → Nat.Prime (Nat.fermatNumber i))
    (ht : ∀ i, t i = true → Nat.Prime (Nat.fermatNumber i))
    (hevent : ∀ i ≥ J, s i = t i)
    {q : ℚ} (hq : (q:ℝ) = fermatLimit s / fermatLimit t) :
    ratHeight q = 0 := by
  have hqQ : q = fermatPartialQ s J / fermatPartialQ t J := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [hq, fermatPartialQ_cast, fermatPartialQ_cast]
    exact fermatLimit_div_eq_partial_of_eventually_equal hevent
  rw [hqQ, ratHeight_div (fermatPartialQ_pos s J) (fermatPartialQ_pos t J),
    ratHeight_fermatPartialQ s hs, ratHeight_fermatPartialQ t ht]
  rfl

/-- If the signed difference is eventually positive, the omitted composite
Fermat factor forces rational height at least four. -/
theorem fermatPrime_positive_tail_height {s t : ℕ → Bool} {J : ℕ}
    (hs : ∀ i, s i = true → Nat.Prime (Nat.fermatNumber i))
    (ht : ∀ i, t i = true → Nat.Prime (Nat.fermatNumber i))
    (hevent : ∀ i ≥ J, s i = true ∧ t i = false)
    {q : ℚ} (hq : (q:ℝ) = fermatLimit s / fermatLimit t) :
    4 ≤ ratHeight q := by
  have hqpos : 0 < q := by
    apply (Rat.cast_pos (K := ℝ)).mp
    rw [hq]
    exact div_pos (fermatLimit_pos s) (fermatLimit_pos t)
  have hJ5 : 5 < J := by
    by_contra hn
    have hJ : J ≤ 5 := by omega
    have hs5 := (hevent 5 hJ).1
    exact fermat_five_not_prime (hs 5 hs5)
  have hidentity : q * fermatFullQ J =
      (1/2 : ℚ) * (fermatPartialQ s J / fermatPartialQ t J) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [hq, fermatFullQ_cast, fermatPartialQ_cast, fermatPartialQ_cast]
    exact fermatLimit_pos_tail_formula hevent
  have hh := congrArg ratHeight hidentity
  rw [ratHeight_mul hqpos (fermatFullQ_pos J),
    ratHeight_mul (by norm_num : 0 < (1/2:ℚ))
      (div_pos (fermatPartialQ_pos s J) (fermatPartialQ_pos t J)),
    ratHeight_half,
    ratHeight_div (fermatPartialQ_pos s J) (fermatPartialQ_pos t J),
    ratHeight_fermatPartialQ s hs, ratHeight_fermatPartialQ t ht] at hh
  have hdefect := ratHeight_fermatFullQ_le_neg_three hJ5
  omega

/-- Rational heights of ratios of Fermat-prime products have a three-way gap.
In particular, height one is impossible. -/
theorem fermatPrime_ratio_height_trichotomy {s t : ℕ → Bool}
    (hs : ∀ i, s i = true → Nat.Prime (Nat.fermatNumber i))
    (ht : ∀ i, t i = true → Nat.Prime (Nat.fermatNumber i))
    {q : ℚ} (hq : (q:ℝ) = fermatLimit s / fermatLimit t) :
    ratHeight q = 0 ∨ 4 ≤ ratHeight q ∨ ratHeight q ≤ -4 := by
  have hqpos : 0 < q := by
    apply (Rat.cast_pos (K := ℝ)).mp
    rw [hq]
    exact div_pos (fermatLimit_pos s) (fermatLimit_pos t)
  have hsign := (fermat_ratio_rational_iff_eventual_sign s t).mp ⟨q, hq⟩
  rcases hsign with ⟨J, hJ⟩ | ⟨J, hJ⟩ | ⟨J, hJ⟩
  · exact Or.inl (fermatPrime_zero_tail_height hs ht hJ hq)
  · exact Or.inr (Or.inl (fermatPrime_positive_tail_height hs ht hJ hq))
  · have hswap : ∀ i ≥ J, t i = true ∧ s i = false := by
      intro i hi
      exact ⟨(hJ i hi).2, (hJ i hi).1⟩
    have hinv : ((q⁻¹ : ℚ) : ℝ) = fermatLimit t / fermatLimit s := by
      rw [Rat.cast_inv, hq, inv_div]
    have hbound := fermatPrime_positive_tail_height ht hs hswap hinv
    rw [ratHeight_inv hqpos] at hbound
    exact Or.inr (Or.inr (by omega))

theorem fermatPrime_ratio_height_ne_one {s t : ℕ → Bool}
    (hs : ∀ i, s i = true → Nat.Prime (Nat.fermatNumber i))
    (ht : ∀ i, t i = true → Nat.Prime (Nat.fermatNumber i))
    {q : ℚ} (hq : (q:ℝ) = fermatLimit s / fermatLimit t) :
    ratHeight q ≠ 1 := by
  have h := fermatPrime_ratio_height_trichotomy hs ht hq
  omega

end Erdos1003.Spectral
