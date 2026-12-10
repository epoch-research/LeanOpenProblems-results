import Submission.TriCRTResidue

/-! Formula (4) and the uniform one-slot marginals of the actual kernel. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators
noncomputable section
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

theorem mean_prod {V : Type*} [AddCommMonoid V] [Module ℚ≥0 V] (f : I × J → V) :
    (𝔼 p, f p) = 𝔼 i, 𝔼 j, f (i,j) := by
  simpa only [univ_product_univ] using expect_product univ univ f

def l2 {I : Type*} [Fintype I] (f : I → ℂ) : ℝ := √(𝔼 i, ‖f i‖^2)
lemma sq_l2 (f : I → ℂ) : (l2 f)^2 = 𝔼 i, ‖f i‖^2 := Real.sq_sqrt (by positivity)
lemma l2_equiv (e : I ≃ J) (f : J → ℂ) : l2 (fun i => f (e i)) = l2 f := by
  unfold l2; congr 1; exact Fintype.expect_equiv e _ _ fun _ => rfl

private lemma mean_cs (f g : I → ℝ) : (𝔼 i, f i * g i) ≤
    √(𝔼 i, (f i)^2) * √(𝔼 i,(g i)^2) := by
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le (expect_mul_sq_le_sq_mul_sq ..)

/-- Triangle graph inequality for three independent uniform labels, complex-valued edges. -/
theorem finner (A : J × K → ℂ) (B : I × K → ℂ) (C : I × J → ℂ) :
    ‖𝔼 p : I × J × K, A p.2 * B (p.1,p.2.2) * C (p.1,p.2.1)‖ ≤ l2 A * l2 B * l2 C := by
  let u (j : J) := l2 (fun k => A (j,k))
  let v (i : I) := l2 (fun k => B (i,k))
  have h : (𝔼 p : I × J, (u p.2 * v p.1)^2) = (𝔼 j, 𝔼 k, ‖A (j,k)‖^2)*(𝔼 i, 𝔼 k, ‖B (i,k)‖^2) := by
    rw [mean_prod]
    simp only [mul_pow, u, v, sq_l2, ← expect_mul, ← mul_expect]
  calc
    _ ≤ 𝔼 p : I × J × K, ‖A p.2 * B (p.1,p.2.2) * C (p.1,p.2.1)‖ := RCLike.norm_expect_le (K := ℂ)
    _ = 𝔼 i, 𝔼 j, (𝔼 k, ‖A (j,k)‖ * ‖B (i,k)‖) * ‖C (i,j)‖ := by
      rw [mean_prod]; simp_rw [mean_prod (I := J) (J := K), norm_mul, ← expect_mul]
    _ ≤ 𝔼 i, 𝔼 j, u j * v i * ‖C (i,j)‖ := expect_le_expect fun i _ =>
      expect_le_expect fun j _ => mul_le_mul_of_nonneg_right (mean_cs (fun k => ‖A (j,k)‖)
        (fun k => ‖B (i,k)‖)) (norm_nonneg _)
    _ = 𝔼 p : I × J, u p.2 * v p.1 * ‖C p‖ := (mean_prod (fun p : I × J => u p.2 * v p.1 * ‖C p‖)).symm
    _ ≤ _ := mean_cs (fun p : I × J => u p.2 * v p.1) (fun p => ‖C p‖)
    _ = _ := by rw [h, Real.sqrt_mul (by positivity)]; simp only [l2, mean_prod (I := J) (J := K),
      mean_prod (I := I) (J := K)]

namespace Row
variable (R : Row)
/-- The normalized Finner bound on the *arithmetic* kernel. -/
theorem norm_triangle_le (A : ZMod R.s₁ → ℂ) (B : ZMod R.s₂ → ℂ) (C : ZMod R.s₃ → ℂ) :
    ‖R.triangle A B C‖ ≤ l2 A * l2 B * l2 C := by
  rw [triangle_labels]
  simpa only [l2_equiv] using finner (fun p => A (R.edge₁.symm p))
    (fun p => B (R.edge₂.symm p)) (fun p => C (R.edge₃.symm p))

theorem marginals {V : Type*} [AddCommMonoid V] [Module ℚ≥0 V]
    (A : ZMod R.s₁ → V) (B : ZMod R.s₂ → V) (C : ZMod R.s₃ → V) :
    (𝔼 r : R.Kernel, A r.val.1) = (𝔼 x, A x) ∧
    (𝔼 r : R.Kernel, B r.val.2.1) = (𝔼 y, B y) ∧
    (𝔼 r : R.Kernel, C r.val.2.2) = (𝔼 z, C z) := by
  have lab (f : R.Kernel → V) := Fintype.expect_equiv R.parametrization (fun i => f (R.parametrization i)) f (fun _ => rfl)
  have edge {S T : Type} [Fintype S] [Fintype T] (e : S ≃ T) (f : S → V) :=
    Fintype.expect_equiv e.symm (fun p => f (e.symm p)) f (fun _ => rfl)
  constructor
  · rw [← lab, ← edge R.edge₁ A, mean_prod]; simp [parametrization]
  constructor
  · rw [← lab, ← edge R.edge₂ B, mean_prod (I := ZMod R.a) (J := ZMod R.b × ZMod R.c), mean_prod (I := ZMod R.a) (J := ZMod R.c)]; simp_rw [mean_prod (I := ZMod R.b) (J := ZMod R.c)]
    simp [parametrization]
  · rw [← lab, ← edge R.edge₃ C, mean_prod (I := ZMod R.a) (J := ZMod R.b × ZMod R.c), mean_prod (I := ZMod R.a) (J := ZMod R.b)]; simp_rw [mean_prod (I := ZMod R.b) (J := ZMod R.c)]
    simp [parametrization]
end Row
end
end Erdos773.TriCRT
