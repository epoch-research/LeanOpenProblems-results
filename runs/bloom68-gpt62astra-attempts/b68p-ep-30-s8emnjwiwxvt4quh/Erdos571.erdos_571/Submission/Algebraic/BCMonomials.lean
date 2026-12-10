import Submission.Algebraic.BCInterpolation

/-! # A field-independent coefficient index for interpolation matrices -/

namespace BC
open MvPolynomial Finset Matrix

/-- A rectangular monomial set. It contains all monomials of total degree ≤ `d`. -/
abbrev Box (σ : Type) (d : ℕ) := {m : σ →₀ ℕ // ∀ i, m i ≤ d}

noncomputable instance {σ : Type} [Fintype σ] (d : ℕ) : Fintype (Box σ d) := by
  classical
  exact Fintype.ofInjective (fun m ↦ fun i : σ ↦ (⟨m.val i, Nat.lt_succ_of_le (m.property i)⟩ : Fin (d+1)))
    (fun _ _ h ↦ Subtype.ext (Finsupp.ext fun i ↦ congrArg Fin.val (congrFun h i)))

/-- Universal features used in the graph map; independent of the field. -/
noncomputable def feature {σ : Type} {d : ℕ} (m : Box σ d) : MvPolynomial σ ℤ := monomial m.val 1

/-- Representation in the rectangular monomial family, after scalar change. -/
theorem box_expansion {σ K : Type} [Fintype σ] [Field K] {d : ℕ}
    (P : MvPolynomial σ K) (hP : P.totalDegree ≤ d) (x : σ → K) :
    eval x P = ∑ m : Box σ d, aeval x (feature m) * P.coeff m.val := by
  classical
  let g (m : σ →₀ ℕ) := (m.prod fun i k ↦ (x i)^k) * P.coeff m
  have he : eval x P = ∑ m ∈ P.support, g m := by
    calc
      eval x P = eval x (∑ m ∈ P.support, monomial m (coeff m P)) := congrArg (eval x) P.as_sum
      _ = _ := by simp only [map_sum, eval_monomial, g, mul_comm]
  rw [he]
  have hbound {m : σ →₀ ℕ} (hm : m ∈ P.support) (i : σ) : m i ≤ d :=
    le_trans (monomial_le_degreeOf i hm) ((degreeOf_le_totalDegree P i).trans hP)
  have hsub : P.support ⊆ univ.image (Subtype.val : Box σ d → (σ →₀ ℕ)) := by
    intro m hm
    exact mem_image.mpr ⟨⟨m,hbound hm⟩,mem_univ _,rfl⟩
  calc
    ∑ m ∈ P.support, g m = ∑ m ∈ univ.image (Subtype.val : Box σ d → (σ →₀ ℕ)), g m := by
      apply sum_subset hsub
      intro m _ hm
      simp [g, notMem_support_iff.mp hm]
    _ = _ := by
      rw [sum_image (Subtype.val_injective.injOn)]
      simp [feature, aeval_monomial, g]

/-- Full row rank for any configuration of up to `d+1` distinct points. -/
theorem featureMatrix_surjective {E σ K : Type} [Fintype E] [Fintype σ] [Field K] {d : ℕ}
    (x : E → σ → K) (hx : Function.Injective x) (he : Fintype.card E - 1 ≤ d) :
    Function.Surjective (Matrix.mulVec (fun (e : E) (m : Box σ d) ↦ aeval (x e) (feature m))) := by
  classical
  intro y
  obtain ⟨P,hP,h⟩ := exists_interpolating x hx y
  refine ⟨fun m ↦ P.coeff m.val, funext fun e ↦ ?_⟩
  exact (box_expansion P (hP.trans he) (x e)).symm.trans (h e)

end BC
