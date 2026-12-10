import Submission.P13Rep
import Submission.WeakLine21

/-! Weyl cancellation on the factorial rational grids for line-discontinuous Hilbert vectors. -/
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Polynomial RealInnerProductSpace
namespace HN.Grid

def mean (n : ℕ) : (ℚ → ℝ) →ₗ[ℝ] ℝ where
  toFun := grid n
  map_add' f g := by simp [grid,av,Pi.add_apply,sum_add_distrib,mul_add]
  map_smul' r f := by simp [grid,av,Pi.smul_apply,smul_eq_mul,←mul_sum,mul_left_comm]

lemma mean_const (n : ℕ) (c : ℝ) : mean n (fun _ ↦ c) = c := grid_const n c

lemma mean_mono (n : ℕ) (f g : ℚ → ℝ) (h : ∀ t, -1≤t → t≤1 → f t ≤ g t) : mean n f ≤ mean n g := by
  simp only [mean,LinearMap.coe_mk,AddHom.coe_mk,grid,av,smul_eq_mul]
  gcongr with i hi
  apply h
  · have : 0 ≤ (i:ℚ) / n.factorial := by positivity
    linarith
  · rw [div_le_one₀ (by exact_mod_cast Nat.factorial_pos n)]
    exact_mod_cast (mem_range.mp hi).le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem weyl (T : ℚ → E ≃ₗᵢ[ℝ] E) (hadd : ∀ i j (x:E), T (i+j) x = T i (T j x))
    (hzero : ∀ x, T 0 x=x) (b:E)
    (hb : ∀z:E, ContinuousAt (fun q:ℚ ↦ T q z) 0 → inner ℝ z b = 0)
    (P : ℚ[X]) (hp : 0 < P.natDegree) :
    Tendsto (fun n ↦ mean n (fun t ↦ ⟪b,T (P.eval t) b⟫)) atTop (𝓝 0) := by
  apply polynomial_of_affine (fun i ↦ T i b) (fun q ↦ ⟪b,T q b⟫) (rep_covariance T hadd hzero b)
    _ P hp.ne'
  intro a c ha
  let F := fun q : ℚ ↦ T (a*q+c) b
  have h := HN.tendsto_inner_zero_of_line_variation atTop (fun n ↦ grid n F) T hzero
    (2*‖b‖/|(a:ℝ)|) ‖b‖ (by positivity)
    (Eventually.of_forall fun n ↦ norm_grid_le fun t ↦ by simp [F])
    (eventual_rep_shift_bound T hadd hzero b a c ha) b hb
  exact h.congr (fun n ↦ (real_inner_comm _ _).trans (inner_grid b n F))

end HN.Grid
#print axioms HN.Grid.weyl
