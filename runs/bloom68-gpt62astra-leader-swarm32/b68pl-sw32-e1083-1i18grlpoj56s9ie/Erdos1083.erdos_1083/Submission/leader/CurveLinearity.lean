import Submission.CurveCones

/-! # Hilbert-function detection of nonlinearity

Evaluation on a single affine-line parametrization factors through the
univariate-polynomial slice in the same degree. The scalar of the
parametrization may belong to any extension field.
-/
namespace Erdos1083.CurveCones
open MvPolynomial Module StationarySecant
open scoped Polynomial

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- The first Hilbert growth coefficient of an affine line is at most one.
No finiteness or genericity is assumed of the auxiliary field or ray parameter. -/
theorem hilbert_line (a v : V k) (x : V E) (t : E) (hx : x-liftV E a = t • liftV E v) (n : ℕ) :
    finrank k (BaseChange.filt (CurveGeneric.baseIdeal k x) n) ≤ n+1 := by
  classical
  let q : Fin 3 → k[X] := fun j => Polynomial.C (a j) + Polynomial.C (v j) * Polynomial.X
  let T := (Polynomial.degreeLT k (n+1)).map (Polynomial.aeval t).toLinearMap
  have hT : Module.Finite k T := by
    let _ : Module.Finite k (Polynomial.degreeLT k (n+1)) :=
      Module.Finite.equiv (Polynomial.degreeLTEquiv k (n+1)).symm
    infer_instance
  have hq (j : Fin 3) : (q j).natDegree ≤ 1 := by
    apply (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) _)
    apply (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hl : (restrictTotalDegree (Fin 3) k n).map (aeval x).toLinearMap ≤ T := by
    rintro _ ⟨f,hf,rfl⟩
    refine ⟨aeval q f, Polynomial.mem_degreeLT.mpr ?_,?_⟩
    · apply lt_of_le_of_lt Polynomial.degree_le_natDegree
      exact WithBot.coe_lt_coe.mpr ((RadialFields.univariate_degree q hq f).trans_lt
        (Nat.lt_succ_of_le ((mem_restrictTotalDegree ..).mp hf)))
    · change Polynomial.aeval t (aeval q f) = aeval x f
      rw [comp_aeval_apply q (Polynomial.aeval t) f]
      congr 1; ext i
      have hi := congrFun hx i
      change x i - algebraMap k E (a i) = t * algebraMap k E (v i) at hi
      simp [q]; linear_combination -hi
  change BezoutCut.hilb (CurveGeneric.baseIdeal k x) n ≤ _
  rw [CurveGeneric.baseIdeal, BezoutCut.hilb_ker_eq]
  apply (Submodule.finrank_mono hl).trans
  let _ : Module.Finite k (Polynomial.degreeLT k (n+1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv k (n+1)).symm
  exact (Submodule.finrank_map_le _ _).trans_eq (by simp [(Polynomial.degreeLTEquiv k (n+1)).finrank_eq])

/-- If the slice dimension ever exceeds its affine-line bound, the generic
point belongs to no scalar extension of an affine line over the constants. -/
theorem nonlinear_of_hilbert_not_line (x : V E)
    (hlarge : ¬ ∀ n, finrank k (BaseChange.filt (CurveGeneric.baseIdeal k x) n) ≤ n+1) :
    Nonlinear (k:=k) x :=
  fun a v t h => hlarge (hilbert_line a v x t h)

end Erdos1083.CurveCones

#print axioms Erdos1083.CurveCones.nonlinear_of_hilbert_not_line
