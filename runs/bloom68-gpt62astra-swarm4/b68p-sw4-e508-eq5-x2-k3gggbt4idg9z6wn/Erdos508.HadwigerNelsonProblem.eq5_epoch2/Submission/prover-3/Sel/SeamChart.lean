import Submission.Sel.Basic
import Submission.Sel.SharpTerminal

/-! Smooth inverse coordinates for the sum of two marked phases. -/
namespace HNSel.Seam
open Sharp Set Filter Metric ComplexConjugate
open scoped Topology ContDiff
noncomputable section

@[fun_prop] theorem smooth_phase {n : ℕ∞ω} : ContDiff ℝ n phase := by
  unfold phase; exact (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const))

def pairSum (p : ℝ × ℝ) : ℂ := phase p.1 + phase p.2

def lin (a b : ℂ) : ℝ × ℝ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (Complex.I*a)) +
   (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (Complex.I*b)))

private def planeEquiv (a b : ℂ) (h : det a b ≠ 0) : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap := (lin a b).toLinearMap
    invFun := fun z => (dot z b / det a b, -(dot z a) / det a b)
    left_inv := by
      intro ⟨u,v⟩; change (dot (u • (Complex.I*a)+v • (Complex.I*b)) b / det a b,
        -(dot (u • (Complex.I*a)+v • (Complex.I*b)) a) / det a b) = (u,v)
      apply Prod.ext <;> dsimp only <;> field_simp <;>
        simp [dot,det,Complex.real_smul,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring
    right_inv := by
      intro z; change (dot z b / det a b) • (Complex.I*a) + (-(dot z a) / det a b) • (Complex.I*b) = z
      apply Complex.ext <;> simp [Complex.real_smul,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;>
        field_simp <;> unfold det dot <;> ring }

/-- The derivative formula refers to the *marked* angle, not an unordered pair. -/
structure Chart (a b : ℝ) where
  inv : ℂ → ℝ × ℝ
  center : inv (phase a + phase b) = (a,b)
  right : ∀ᶠ z in 𝓝 (phase a+phase b), pairSum (inv z) = z
  smooth : ContDiffAt ℝ ω inv (phase a+phase b)
  velocity : ∀ {f : ℝ → ℂ} {x : ℝ} {v : ℂ}, f x = phase a+phase b → HasStrictDerivAt f v x →
    HasStrictDerivAt (fun u => (inv (f u)).1) (dot v (phase b) / det (phase a) (phase b)) x

def chart (a b : ℝ) (h : det (phase a) (phase b) ≠ 0) : Chart a b := by
  let e := planeEquiv _ _ h
  have hd : HasStrictFDerivAt pairSum (e : (ℝ × ℝ) →L[ℝ] ℂ) (a,b) := by
    exact ((ph_strict a).hasStrictFDerivAt.comp (a,b) (hasStrictFDerivAt_fst (𝕜 := ℝ))).add
      ((ph_strict b).hasStrictFDerivAt.comp (a,b) (hasStrictFDerivAt_snd (𝕜 := ℝ)))
  have hs : ContDiffAt ℝ ω pairSum (a,b) := by unfold pairSum; fun_prop
  let inv := hd.localInverse pairSum e (a,b)
  have hc : inv (pairSum (a,b)) = (a,b) := hd.localInverse_apply_image
  refine ⟨inv,hc,hd.eventually_right_inverse,?_,?_⟩
  · exact hs.to_localInverse hd.hasFDerivAt (by norm_num)
  · intro f x v hf hv
    have hi := hd.to_localInverse.fst
    rw [show pairSum (a,b) = f x from hf.symm] at hi
    exact hi.comp_hasStrictDerivAt x hv

lemma det_ph (u v : ℝ) : det (phase u) (phase v) = Real.sin (v-u) := by
  simp [det,Real.sin_sub]; ring

end
end HNSel.Seam
