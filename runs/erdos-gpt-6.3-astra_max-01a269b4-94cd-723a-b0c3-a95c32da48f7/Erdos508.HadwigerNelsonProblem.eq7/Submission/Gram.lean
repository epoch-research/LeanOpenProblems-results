import FormalConjecturesUtil

/-! # Real Gram kernels as Hilbert-space inner products -/

namespace Erdos508.Average
open scoped RealInnerProductSpace

noncomputable section

theorem realize {α : Type} (k : α → α → ℝ) (sym : ∀ x y, k x y = k y x)
    (pd : ∀ {β : Type} [Fintype β] (x : β → α) (a : β → ℝ),
      0 ≤ ∑ i, ∑ j, a i * a j * k (x i) (x j)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (V : α → H), ∀ x y, ⟪V x, V y⟫ = k x y := by
  let K : Matrix α α (ℝ →L[ℝ] ℝ) := Matrix.of fun x y => (k x y) • (1 : ℝ →L[ℝ] ℝ)
  have kp : K.PosSemidef := by
    apply ((RKHS.posSemidef_tfae (𝕜 := ℝ) (K := K)).out 0 2).mpr
    constructor
    · apply Matrix.IsHermitian.ext
      intro i j
      simp [K,star_smul,sym j i]
    · intro w
      have e (x y : α) : ⟪K y x (w x),w y⟫ = w x * w y * k x y := by
        simp [K,sym y x]; ring
      simp only [Finsupp.sum,e,RCLike.re_to_real]
      have q (a : α) : (∑ j ∈ w.support, w a * w j * k a j) =
          ∑ j : w.support, w a * w j.val * k a j.val :=
        (Finset.sum_coe_sort w.support (fun j => w a * w j * k a j)).symm
      simp_rw [q]
      rw [← Finset.sum_coe_sort]
      exact pd (β := w.support) Subtype.val (fun x => w x.val)
  let : Fact K.PosSemidef := ⟨kp⟩
  refine ⟨RKHS.OfKernel K,inferInstance,inferInstance,inferInstance,
    fun x => RKHS.kerFun (RKHS.OfKernel K) x 1,?_⟩
  intro x y
  rw [← RKHS.kernel_inner, RKHS.OfKernel.kernel_ofKernel]
  simp [K,sym y x]

end
end Erdos508.Average
