import Submission.LFKernel

/-!
# Uniform approximation of functions with small successive differences

At each inverse grid point we use the value at a nearest logarithmic sample.
The separation estimate then controls the sample error by the chord distance to
the grid point. The kernel's first moment turns this into a uniform bound.
-/

noncomputable section
namespace ET.LF
open Finset

lemma step_distance {τ : ℝ} {g : ℕ → ℂ} (h : ∀ n, ‖g (n+1) - g n‖ ≤ τ) (m n : ℕ) :
    ‖g m - g n‖ ≤ τ * |(m:ℝ) - n| := by
  have aux (a b : ℕ) (hab : a ≤ b) : ‖g a - g b‖ ≤ τ * ((b:ℝ) - a) := by
    rw [← dist_eq_norm]
    calc
      _ ≤ ∑ i ∈ Ico a b, dist (g i) (g (i+1)) := dist_le_Ico_sum_dist g hab
      _ ≤ ∑ _i ∈ Ico a b, τ := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [dist_eq_norm, norm_sub_rev]; exact h i
      _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab, mul_comm]
  rcases le_total m n with hmn | hnm
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmn))]
    exact aux _ _ hmn
  · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnm))]
    exact aux _ _ hnm

private lemma nearest_chord {n m : ℕ} {u : ℂ} (hu : ‖u‖ = 1)
    (hle : ‖pt m * u - 1‖ ≤ ‖pt n * u - 1‖) :
    ‖pt n - pt m‖ ≤ 2 * ‖pt n * u - 1‖ := by
  calc
    _ = ‖pt n * u - pt m * u‖ := by rw [← sub_mul, norm_mul, hu, mul_one]
    _ ≤ ‖pt n * u - 1‖ + ‖1 - pt m * u‖ := norm_sub_le_norm_sub_add_norm_sub _ 1 _
    _ ≤ _ := by rw [norm_sub_rev 1]; linarith

lemma grid_samples {M τ : ℝ} {s : Finset ℕ} {g : ℕ → ℂ} (hM : 0 < M) (hτ : 0 ≤ τ)
    (hs : ∀ n ∈ s, M ≤ (n:ℝ) ∧ (n:ℝ) ≤ 8*M)
    (hg : ∀ n, ‖g n‖ ≤ 1) (h : ∀ n, ‖g (n+1) - g n‖ ≤ τ) (L : ℕ) :
    ∃ b : ℕ → ℂ, (∀ j, ‖b j‖ ≤ 1) ∧
      ∀ n ∈ s, ∀ j, ‖g n - b j‖ ≤ 32*τ*M * ‖pt n * grid L j - 1‖ := by
  by_cases hne : s.Nonempty
  · choose m hm hmin using fun j : ℕ ↦
      s.exists_min_image (fun n ↦ ‖pt n * grid L j - 1‖) hne
    refine ⟨fun j ↦ g (m j), fun _ ↦ hg _, fun n hn j ↦ ?_⟩
    have hd := nearest_chord (norm_grid L j) (hmin j n hn)
    calc
      _ ≤ τ * |(n:ℝ) - m j| := step_distance h n (m j)
      _ ≤ τ * (16*M * ‖pt n - pt (m j)‖) :=
        mul_le_mul_of_nonneg_left (sep hM (hs n hn) (hs (m j) (hm j))) hτ
      _ ≤ τ * (16*M * (2 * ‖pt n * grid L j - 1‖)) := by gcongr
      _ = _ := by ring
  · exact ⟨fun _ ↦ 0, by simp, fun n hn ↦ False.elim (hne ⟨n, hn⟩)⟩

/-- Approximation on any finite set in the same interval as in the mean estimate. -/
lemma interp_approx {M τ E : ℝ} {T : ℕ} {s : Finset ℕ} {g : ℕ → ℂ}
    (hM : 0 < M) (hτ : 0 ≤ τ) (hE : 64*τ*M ≤ E*T)
    (hs : ∀ n ∈ s, M ≤ (n:ℝ) ∧ (n:ℝ) ≤ 8*M)
    (hg : ∀ n, ‖g n‖ ≤ 1) (h : ∀ n, ‖g (n+1) - g n‖ ≤ τ) :
    ∃ b : ℕ → ℂ, (∀ j, ‖b j‖ ≤ 1) ∧
      ∀ n ∈ s, ‖(scale T:ℂ) * g n - interpolant T b n‖ ≤ scale T * E := by
  obtain ⟨b, hb, hnear⟩ := grid_samples hM hτ hs hg h (2*T)
  exact ⟨b, hb, fun n hn ↦ interp_error (D := 32*τ*M) (by positivity)
    (by linarith only [hE]) (hnear n hn)⟩

end ET.LF
