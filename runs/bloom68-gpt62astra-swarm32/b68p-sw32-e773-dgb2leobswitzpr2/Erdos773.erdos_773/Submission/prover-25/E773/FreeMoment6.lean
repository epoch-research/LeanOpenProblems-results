import Submission.E773.Defs

/-! The retained free-slot second moment of the integer Wigner packet extraction.
Only the second moment of the input (not an `L∞` bound) is needed once zero lags are removed. -/

namespace E773.FreeMoment6
open Finset
noncomputable section

/-- Relative to the single time denominator `N`, not `2*N+1`. -/
def lagMass (N : ℕ) (f : RF) (h : ℤ) : ℝ :=
  l2sq N (fun n => f (n+h) * f n)

lemma lagMass_nonneg (N : ℕ) (f : RF) (h : ℤ) : 0 ≤ lagMass N f h := by
  simp only [lagMass, l2sq, mean]
  positivity

lemma translate_sq_sum_le (N : ℕ) (f : RF) (hs : supp (box N) f) (G : Finset ℤ) (n : ℤ) :
    ∑ h ∈ G, (f (n+h))^2 ≤ ∑ m ∈ box N, (f m)^2 := by
  classical
  let S := G.image (fun h => n+h)
  calc
    ∑ h ∈ G, (f (n+h))^2 = ∑ m ∈ S, (f m)^2 := by
      apply (sum_image (s := G) (g := fun h => n+h) (f := fun m => (f m)^2) ?_).symm
      intro x hx y hy he
      exact add_left_cancel he
    _ = ∑ m ∈ S ∩ box N, (f m)^2 := by
      symm
      apply sum_subset inter_subset_left
      intro m hm hnot
      have : m ∉ box N := fun hbox => hnot (mem_inter.mpr ⟨hm,hbox⟩)
      simp [hs m this]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; positivity)

/-- For every finite set of integer shifts, the mass of all the derivatives is at most
`N * (l2sq N f)^2`. This bound is unaffected by very large individual values of `f`. -/
theorem sum_lagMass_le (N : ℕ) (f : RF) (hs : supp (box N) f) (G : Finset ℤ) :
    ∑ h ∈ G, lagMass N f h ≤ (N:ℝ) * (l2sq N f)^2 := by
  classical
  simp only [lagMass, l2sq, mean, mul_pow, ← sum_div]
  rw [sum_comm]
  have he : ∑ n ∈ box N, ∑ h ∈ G, (f (n+h))^2 * (f n)^2 ≤
      (∑ m ∈ box N, (f m)^2)^2 := by
    calc
      _ ≤ ∑ n ∈ box N, (∑ m ∈ box N, (f m)^2) * (f n)^2 := by
        apply sum_le_sum
        intro n _
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (translate_sq_sum_le N f hs G n) (sq_nonneg _)
      _ = _ := by rw [← mul_sum, sq]
  by_cases hN : (N:ℝ) = 0
  · simp [hN]
  · calc
      _ ≤ (∑ m ∈ box N, (f m)^2)^2 / (N:ℝ) := by gcongr
      _ = _ := by field_simp

/-- Bounded multiplicity gives the only arithmetic weight in the `L²` estimate.
The argument is independent of the signs of all the nonzero times. -/
theorem sum_labels_le {ι : Type*} (N : ℕ) (f : RF) (hs : supp (box N) f)
    (R : Finset ι) (t : ι → ℤ) (K : ℕ) (ht : ∀ h, (R.filter (fun y => t y = h)).card ≤ K) :
    ∑ y ∈ R, lagMass N f (t y) ≤ (K:ℝ)*N*(l2sq N f)^2 := by
  classical
  let G := R.image t
  have e := sum_fiberwise_of_maps_to' (s := R) (t := G) (g := t)
    (fun i hi => mem_image_of_mem t hi) (lagMass N f)
  rw [← e]
  simp only [sum_const, nsmul_eq_mul]
  calc
    _ ≤ ∑ h ∈ G, (K:ℝ) * lagMass N f h := by
      apply sum_le_sum
      intro h hh
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht h) (lagMass_nonneg ..)
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_lagMass_le N f hs G) (Nat.cast_nonneg K)

/-- Suppose the Parseval bound on each packet is `m ≤ S * lagMass`, and the weight of
one physical label is at most `C / N`. With time multiplicity at most `K`, the integrated
second moment is at most `C*S*K * (l2sq N f)^2`. In particular this theorem spends no
supremum norm of the retained free input. -/
theorem weighted (N : ℕ) (f : RF) (hs : supp (box N) f)
    {ι : Type*} (R : Finset ι) (t : ι → ℤ) (K : ℕ)
    (ht : ∀ h, (R.filter (fun y => t y = h)).card ≤ K)
    (w m : ι → ℝ) (C S : ℝ) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hw : ∀ y ∈ R, 0 ≤ w y ∧ w y ≤ C/N)
    (hm : ∀ y ∈ R, m y ≤ S * lagMass N f (t y)) :
    ∑ y ∈ R, w y * m y ≤ C*S*K*(l2sq N f)^2 := by
  calc
    _ ≤ ∑ y ∈ R, ((C/N)*S)*lagMass N f (t y) := by
      apply sum_le_sum
      intro y hy
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hm y hy) (hw y hy).1).trans
        (mul_le_mul_of_nonneg_right (hw y hy).2 (mul_nonneg hS (lagMass_nonneg ..)))
    _ = ((C/N)*S) * ∑ y ∈ R, lagMass N f (t y) := (mul_sum ..).symm
    _ ≤ ((C/N)*S) * ((K:ℝ)*N*(l2sq N f)^2) :=
      mul_le_mul_of_nonneg_left (sum_labels_le N f hs R t K ht) (by positivity)
    _ ≤ _ := by
      by_cases hn : (N:ℝ) = 0
      · simp only [hn, div_zero, zero_mul, mul_zero]
        positivity
      · apply le_of_eq
        field_simp

end
end E773.FreeMoment6
