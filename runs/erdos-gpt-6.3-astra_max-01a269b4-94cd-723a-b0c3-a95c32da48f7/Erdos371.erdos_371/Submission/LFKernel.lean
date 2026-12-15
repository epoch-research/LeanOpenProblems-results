import Submission.LFGrid

/-!
# A cubic interpolation kernel on the grid

Use `G(2T) · conj(G(T)²)` for the geometric sums `G`. This kernel need not be real.
In its expansion each pair of indices `a,b < T` has exactly one matching `c < 2T`,
namely `c = a + b`. This gives the exact mass. The long factor supplies one power
of decay, leaving the absolute square of a short factor for the first moment.
-/

noncomputable section
namespace ET.LF
open Finset
open scoped ComplexConjugate

def kernel (T : ℕ) (z : ℂ) := geom (2*T) z * conj (geom T z ^ 2)

lemma kernel_moment (T : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z - 1‖ * ‖kernel T z‖ ≤ 2 * ‖geom T z‖^2 := by
  rw [kernel, norm_mul, Complex.norm_conj, norm_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (geom_decay (2*T) hz) (sq_nonneg _)

lemma kernel_expand (T : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    kernel T z = ∑ a ∈ range T, ∑ b ∈ range T, ∑ c ∈ range (2*T),
      z ^ ((c:ℤ) - ↑(a+b)) := by
  rw [kernel, mul_comm, sq]
  unfold geom
  rw [sum_mul_sum, map_sum, sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [map_sum, sum_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun c _ ↦ by rw [unit_sub_pow hz, pow_add, mul_comm]

/-- The total mass of the kernel over the grid, independent of rotation. -/
def scale (T : ℕ) : ℝ := (T:ℝ)^2 * (2*T)

lemma scale_pos {T : ℕ} (hT : 0 < T) : 0 < scale T := by unfold scale; positivity

private lemma shifted_sum {L k : ℕ} (hk : k < L) (z : ℂ) :
    (∑ j ∈ range L, ∑ c ∈ range L, (z * grid L j) ^ ((c:ℤ) - k)) = (L:ℂ) := by
  rw [sum_comm, sum_eq_single_of_mem k (mem_range.mpr hk)]
  · simp
  · intro c hc hne
    simp_rw [mul_zpow, ← mul_sum]
    rw [grid_sum (mem_range.mp hc) hk, if_neg hne, mul_zero]

lemma kernel_mass (T : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    (∑ j ∈ range (2*T), kernel T (z * grid (2*T) j)) = (scale T : ℂ) := by
  have hu (j) : ‖z * grid (2*T) j‖ = 1 := by simp [hz]
  simp_rw [kernel_expand T (hu _)]
  rw [sum_comm]
  calc
    _ = ∑ _a ∈ range T, ∑ _b ∈ range T, ((2*T:ℕ):ℂ) := by
      refine sum_congr rfl fun a ha ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun b hb ↦ shifted_sum ?_ z
      simp only [mem_range] at ha hb
      omega
    _ = _ := by simp [scale]; ring

/-- The interpolating polynomial, evaluated at the logarithmic point `pt n`.
The normalizing factor `scale T` is left in. -/
def interpolant (T : ℕ) (b : ℕ → ℂ) (n : ℕ) :=
  ∑ j ∈ range (2*T), b j * kernel T (pt n * grid (2*T) j)

private lemma sum_move (s : Finset ℕ) (T : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ j ∈ s, ∑ a ∈ range T, ∑ u ∈ range T, ∑ c ∈ range (2*T), F j a u c) =
      ∑ a ∈ range T, ∑ u ∈ range T, ∑ c ∈ range (2*T), ∑ j ∈ s, F j a u c := by
  rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_comm]

lemma interp_expand (T : ℕ) (b : ℕ → ℂ) (n : ℕ) :
    interpolant T b n = ∑ a ∈ range T, ∑ u ∈ range T, ∑ c ∈ range (2*T),
      chi ((c:ℤ) - ↑(a+u)) n * dft (2*T) b ((c:ℤ) - ↑(a+u)) := by
  have hu (j) : ‖pt n * grid (2*T) j‖ = 1 := by simp
  unfold interpolant
  simp_rw [kernel_expand T (hu _), mul_sum]
  rw [sum_move]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun u _ ↦ sum_congr rfl fun c _ ↦ ?_
  rw [dft, mul_sum]
  exact sum_congr rfl fun j _ ↦ by rw [mul_zpow, chi_pt]; ring

/-- Each pair of short indices costs one Cauchy-Schwarz estimate on a frequency
block. After division by `scale T` this loses no factor depending on `T`. -/
lemma interp_pair_bound {s : Finset ℕ} {f b : ℕ → ℂ} {T : ℕ} {R X : ℝ}
    (hL : ((2*T:ℕ):ℝ) ≤ R) (hX : 0 ≤ X) (hb : ∀ j, ‖b j‖ ≤ 1)
    (he : (∑ t ∈ freqs R, ‖dp s f t‖^2) ≤ X^2) :
    ‖∑ n ∈ s, f n * interpolant T b n‖ ≤ scale T * X := by
  simp_rw [interp_expand, mul_sum]
  rw [sum_move]
  calc
    _ ≤ ∑ _a ∈ range T, ∑ _u ∈ range T, ((2*T:ℕ):ℝ) * X := by
      refine norm_sum_le_of_le _ fun a ha ↦ norm_sum_le_of_le _ fun u hu ↦ ?_
      have hau : a + u < 2*T := by simp only [mem_range] at ha hu; omega
      simpa only [dp, sum_mul, mul_assoc] using block_bound hau hL hX hb he
    _ = _ := by simp [scale]; ring

/-- Error at one logarithmic point if the grid data `b` differ from `z` by at most
`D` times the chord distance to that point (using the inverse grid points). -/
lemma interp_error {T n : ℕ} {b : ℕ → ℂ} {z : ℂ} {D E : ℝ}
    (hD : 0 ≤ D) (hE : 2*D ≤ E*T)
    (h : ∀ j, ‖z - b j‖ ≤ D * ‖pt n * grid (2*T) j - 1‖) :
    ‖(scale T:ℂ) * z - interpolant T b n‖ ≤ scale T * E := by
  rw [← kernel_mass T (norm_pt n), sum_mul, interpolant, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range (2*T), 2*D * ‖geom T (pt n * grid (2*T) j)‖^2 := by
      refine norm_sum_le_of_le _ fun j _ ↦ ?_
      rw [mul_comm (kernel T _) z, ← sub_mul, norm_mul]
      let w := pt n * grid (2*T) j
      have hw : ‖w‖ = 1 := by simp [w]
      calc
        _ ≤ D * ‖w - 1‖ * ‖kernel T w‖ := mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)
        _ ≤ D * (2 * ‖geom T w‖^2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (kernel_moment T hw) hD
        _ = _ := by dsimp [w]; ring
    _ = 2*D * (((2*T:ℕ):ℝ) * T) := by
      rw [← mul_sum, grid_geom_sq (show T ≤ 2*T by omega) (norm_pt n)]
    _ ≤ E*T * (((2*T:ℕ):ℝ) * T) := mul_le_mul_of_nonneg_right hE (by positivity)
    _ = _ := by unfold scale; push_cast; ring

end ET.LF
