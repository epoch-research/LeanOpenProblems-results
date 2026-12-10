import Mathlib

/-! Factorial-grid averages on the unit rational interval. -/

noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Polynomial RealInnerProductSpace
namespace HN.Grid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def av (m : ℕ) (f : ℕ → E) : E := (m : ℝ)⁻¹ • ∑ j ∈ range m, f j

def grid (n : ℕ) (f : ℚ → E) : E := av n.factorial (fun i ↦ f ((i : ℚ) / n.factorial))

lemma norm_av_le {m : ℕ} (hm : m ≠ 0) {f : ℕ → E} {A : ℝ} (hf : ∀ i < m, ‖f i‖ ≤ A) :
    ‖av m f‖ ≤ A := by
  rw [av, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (m : ℝ)⁻¹ * ∑ i ∈ range m, ‖f i‖ := by gcongr; exact norm_sum_le ..
    _ ≤ (m : ℝ)⁻¹ * ∑ _i ∈ range m, A := by gcongr with i hi; exact hf i (mem_range.mp hi)
    _ = _ := by simp [Nat.cast_ne_zero.mpr hm]

lemma norm_grid_le {n : ℕ} {f : ℚ → E} {A : ℝ} (hf : ∀ q, ‖f q‖ ≤ A) :
    ‖grid n f‖ ≤ A := norm_av_le (Nat.factorial_ne_zero _) (fun _ _ ↦ hf _)

lemma av_sub (m : ℕ) (f g : ℕ → E) : av m (fun i ↦ f i - g i) = av m f - av m g := by
  simp [av, sum_sub_distrib, smul_sub]

lemma av_const (m : ℕ) (hm : m ≠ 0) (a : E) : av m (fun _ ↦ a) = a := by
  simp [av, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_ne_zero.mpr hm]

lemma av_comm (m n : ℕ) (f : ℕ → ℕ → E) :
    av m (fun i ↦ av n (f i)) = av n (fun j ↦ av m (fun i ↦ f i j)) := by
  simp only [av, ← smul_sum, smul_smul, mul_comm (m : ℝ)⁻¹ (n : ℝ)⁻¹]
  rw [sum_comm]

lemma av_smul (m : ℕ) (b : ℝ) (f : ℕ → E) : av m (fun i ↦ b • f i) = b • av m f := by
  simp [av, ← smul_sum, smul_comm b]

lemma av_congr {m : ℕ} {f g : ℕ → E} (h : ∀ i < m, f i = g i) : av m f = av m g := by
  unfold av; congr 1; exact sum_congr rfl fun i hi ↦ h i (mem_range.mp hi)

lemma norm_av_shift_le (m j : ℕ) (f : ℕ → E) (A : ℝ) (hf : ∀ i, ‖f i‖ ≤ A) :
    ‖av m (fun i ↦ f (j + i)) - av m f‖ ≤ 2 * ((j : ℝ) / m) * A := by
  have hs : (∑ i ∈ range m, f (j+i)) - ∑ i ∈ range m, f i =
      (∑ i ∈ range j, f (m+i)) - ∑ i ∈ range j, f i := by
    have hh := congrArg (fun n ↦ ∑ i ∈ range n, f i) (Nat.add_comm j m)
    simp only [sum_range_add] at hh
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm, add_left_comm, add_assoc] using hh)
  simp only [av, ← smul_sub, hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have h1 : ∀ k, ‖∑ i ∈ range j, f (k+i)‖ ≤ (j : ℝ) * A := by
    intro k; calc
      _ ≤ ∑ i ∈ range j, ‖f (k+i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ range j, A := by gcongr; exact hf _
      _ = _ := by simp
  have h2 : ‖∑ i ∈ range j, f i‖ ≤ (j : ℝ) * A := by simpa using h1 0
  calc
    _ ≤ (m : ℝ)⁻¹ * ((j : ℝ) * A + (j : ℝ) * A) := by
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (h1 _) h2)
    _ = _ := by ring

lemma den_multiple {n : ℕ} (q : ℚ) (hq : 0 ≤ q) (hn : q.den ≤ n) :
    ∃ m : ℕ, (m : ℚ) / n.factorial = q := by
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero q.den_nz) hn
  refine ⟨q.num.toNat * k, ?_⟩
  have hn0 := Nat.factorial_ne_zero n
  have hk0 : k ≠ 0 := by intro h; simp_all
  rw [hk, Nat.cast_mul, Nat.cast_mul, ← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq), mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hk0), Rat.num_div_den]

lemma eventually_norm_grid_shift_le (h : ℚ) (hh : 0 ≤ h) (f : ℚ → E) (A : ℝ)
    (hf : ∀ q, ‖f q‖ ≤ A) :
    ∀ᶠ n in atTop, ‖grid n (fun q ↦ f (q + h)) - grid n f‖ ≤ 2 * (h : ℝ) * A := by
  filter_upwards [eventually_ge_atTop h.den] with n hn
  obtain ⟨m, hm⟩ := den_multiple h hh hn
  have he (i : ℕ) : (i : ℚ) / n.factorial + h = (m+i : ℕ) / (n.factorial : ℚ) := by
    rw [← hm]; push_cast; ring
  have hem : ((m : ℝ) / n.factorial) = (h : ℝ) := by rw [← hm]; push_cast; rfl
  simpa only [grid, he, hem] using
    (norm_av_shift_le n.factorial m (fun i : ℕ ↦ f ((i : ℚ) / n.factorial)) A (fun _ ↦ hf _))

end HN.Grid
