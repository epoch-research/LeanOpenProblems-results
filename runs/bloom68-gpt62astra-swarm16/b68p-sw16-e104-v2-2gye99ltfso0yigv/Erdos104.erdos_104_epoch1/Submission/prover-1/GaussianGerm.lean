import Submission.GaussianPencil

open Filter Polynomial

namespace Erdos104.Gaussian

/-- Componentwise passage to germs commutes with the chosen Gaussian complexification. -/
def germEquiv {ι : Type*} (l : Filter ι) : Germ l ℂ ≃+* G (Germ l ℝ) where
  toFun z := ⟨Germ.map Complex.re z, Germ.map Complex.im z⟩
  invFun z := Germ.map₂ Complex.mk z.re z.im
  left_inv z := Germ.inductionOn z fun _ ↦ rfl
  right_inv := fun ⟨a,b⟩ ↦ Germ.inductionOn₂ a b fun _ _ ↦ rfl
  map_add' z w := by
    induction z,w using Germ.inductionOn₂ with
    | h z w => rfl
  map_mul' z w := by
    induction z,w using Germ.inductionOn₂ with
    | h z w =>
      apply QuadraticAlgebra.ext <;> apply Germ.coe_eq.mpr <;> filter_upwards with j
      · change (z j*w j).re = _
        change _ = (z j).re*(w j).re + -1 * (z j).im * (w j).im
        rw [Complex.mul_re]; ring
      · change (z j*w j).im = _
        change _ = (z j).re*(w j).im + (z j).im*(w j).re + 0 * (z j).im * (w j).im
        rw [Complex.mul_im]; ring

/-- Algebraic closedness transfers to an ultrapower without first-order syntax or CQE. -/
theorem algClosed_germ {ι K : Type*} (u : Ultrafilter ι) [Field K] [IsAlgClosed K] :
    IsAlgClosed (Germ (u : Filter ι) K) := by
  classical
  let π := Germ.coeRingHom (R := K) (u : Filter ι)
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  let n := p.natDegree
  have hn : 0 < n := hp.natDegree_pos
  have hc : p.coeff n ≠ 0 := by simpa [n] using leadingCoeff_ne_zero.mpr hp.ne_zero
  obtain ⟨P,hP⟩ := Polynomial.map_surjective π (fun x ↦ Quotient.exists_rep x) p
  let Q := fun j : ι ↦ P.map (Pi.evalRingHom (fun _ : ι ↦ K) j)
  have hc' : ∀ᶠ j in (u : Filter ι), (P.coeff n) j ≠ 0 := by
    apply u.frequently_iff_eventually.mp
    change ¬ ∀ᶠ j in (u : Filter ι), ¬ (P.coeff n) j ≠ 0
    intro h
    apply hc
    rw [← hP, coeff_map]
    exact Germ.coe_eq.mpr (h.mono fun i hi ↦ not_not.mp hi)
  have hr : ∀ᶠ j in (u : Filter ι), ∃ c, (Q j).eval c = 0 := by
    filter_upwards [hc'] with j hj
    apply IsAlgClosed.exists_root
    have hq : (Q j).coeff n ≠ 0 := by simpa [Q] using hj
    have hdeg := Polynomial.le_natDegree_of_ne_zero hq
    intro heq
    exact (hn.trans_le hdeg).ne' (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr heq.le)
  obtain ⟨c,hc'⟩ := Filter.skolem.mp hr
  refine ⟨π c, ?_⟩
  rw [← hP,eval_map_apply]
  apply Germ.coe_eq.mpr
  filter_upwards [hc'] with j hj
  exact (eval_map_apply (Pi.evalRingHom (fun _ : ι ↦ K) j) c (p := P)).symm.trans hj

/-- For real germs, their complexification is a genuinely algebraically closed field. -/
scoped instance algClosed_complexifiedGerm {ι : Type*} (u : Ultrafilter ι) :
    IsAlgClosed (G (Germ (u : Filter ι) ℝ)) := by
  have := algClosed_germ (K := ℂ) u
  exact IsAlgClosed.of_ringEquiv _ _ (germEquiv (u : Filter ι))

end Erdos104.Gaussian
