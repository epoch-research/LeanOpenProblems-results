import Submission.Proof.VerticalCutWindow
import Submission.Proof.FiberSweepAll

/-! Change from Cartesian real-base equations to split `(z,conj z)` equations.
The substitution is an isomorphism over ℂ; no complex irreducibility is inferred
merely from irreducibility over ℝ. -/
namespace Research104.WindowMovie
noncomputable section
open Finset MvPolynomial VerticalCut FiberSweep
open scoped Classical ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1000000

/-- Linear substitutions do not raise total degree (possibly different arities). -/
theorem linear_degree {R α β : Type*} [CommSemiring R] [Fintype α] (v : α → MvPolynomial β R)
    (hv : ∀ i, (v i).totalDegree ≤ 1) (p : MvPolynomial α R) : (aeval v p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le; intro m hm
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod]
  apply (totalDegree_mul ..).trans
  simp only [aeval_C,algebraMap_eq,totalDegree_C,zero_add]
  apply (totalDegree_finsetProd ..).trans
  apply (sum_le_sum (g := fun i ↦ m i) ?_).trans
  · have h := le_totalDegree hm; rw [Finsupp.sum_fintype _ _ (by simp)] at h; exact h
  · intro i _; rw [map_pow,aeval_X]; exact (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left (m i) (hv i))

private abbrev I' := Complex.I
private def S : Fin 2 → CP := ![C (2:ℂ)⁻¹*(X 1+X 0),C ((2:ℂ)*I')⁻¹*(X 1-X 0)]
private def U : Fin 2 → CP := ![X 0-C I'*X 1,X 0+C I'*X 1]
private theorem ii : (I':ℂ)≠0 := Complex.I_ne_zero
private def splitLinear : CP ≃ₐ[ℂ] CP := AlgEquiv.ofAlgHom (aeval S) (aeval U) (by
  apply algHom_ext; intro i; apply MvPolynomial.funext; intro x
  fin_cases i <;> simp [S,U,algebraMap_eq] <;> field_simp [ii] <;> ring_nf <;> simp [Complex.I_sq] <;> ring) (by
  apply algHom_ext; intro i; apply MvPolynomial.funext; intro x
  fin_cases i <;> simp [S,U,algebraMap_eq] <;> field_simp [ii] <;> ring_nf <;> simp [Complex.I_sq])

private abbrev one := uniqueAlgEquiv ℂ (Fin 1)
private def pack : CP ≃+* Bi := (finSuccEquiv ℂ 1).toRingEquiv.trans (Polynomial.mapEquiv one.toRingEquiv)
private def split (q : PP) := pack (splitLinear (complexify q))

private theorem pack_eval (p : CP) (x : ℂ) : atBase x (pack p) = eval ![conj x,x] p := by
  have e : (Polynomial.evalRingHom x).comp one.toRingHom = eval (fun _ : Fin 1 ↦ x) := by
    apply RingHom.ext; intro a; exact eval₂_const_uniqueAlgEquiv
  change (((finSuccEquiv ℂ 1 p).map one.toRingHom).map (Polynomial.evalRingHom x)).eval (conj x) = _
  rw [Polynomial.map_map,e,←eval_eq_eval_mv_eval',show Fin.cons (conj x) (fun _ : Fin 1 ↦ x) = ![conj x,x] by funext i; fin_cases i <;> rfl]

private theorem split_eval (q : PP) (x : ℂ) : atBase x (split q) = ↑(eval (xy x) q) := by
  rw [split,pack_eval]; change eval _ (aeval S (complexify q)) = _
  have re : (2:ℂ)⁻¹*(x+conj x) = x.re := by rw [Complex.re_eq_add_conj]; ring
  have im : ((2:ℂ)*I')⁻¹*(x-conj x) = x.im := by rw [Complex.im_eq_sub_conj]; ring
  change eval _ (eval₂ C S (complexify q)) = _; rw [←eval_assoc]
  have eq : (eval ![conj x,x] ∘ S) = Complex.ofRealHom ∘ xy x := by
    funext i; fin_cases i
    · simpa [S,xy,MesoPack.coord] using re
    · simpa [S,xy,MesoPack.coord] using im
  rw [eq]; exact (map_eval ..).symm

private theorem pack_box (p : CP) : Box p.totalDegree (pack p) := by
  refine ⟨Polynomial.natDegree_map_le.trans ((natDegree_finSuccEquiv p).le.trans (degreeOf_le_totalDegree ..)),?_⟩
  intro i; change (((finSuccEquiv ℂ 1 p).map one.toRingHom).coeff i).natDegree ≤ _; rw [Polynomial.coeff_map]
  apply le_trans _ ((degreeOf_coeff_finSuccEquiv p 0 i).trans (degreeOf_le_totalDegree ..))
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro j hj; change (one _).coeff j = 0; rw [coeff_uniqueAlgEquiv]; by_contra hn
  have H := le_degreeOf_of_mem_support (0 : Fin 1) (mem_support_iff.mpr hn)
  simp only [show (default : Fin 1)=0 from Subsingleton.elim ..,Finsupp.single_eq_same,not_le_of_gt hj] at H

/-- Compatible split equation for an occupied window component. -/
theorem split_equation (q : PP) (irr : Irreducible (complexify q)) (inf : Set.Infinite {x : ℂ | eval (xy x) q=0}) :
    ∃ Q : Bi, Irreducible Q ∧ 0<Q.natDegree ∧ Box q.totalDegree Q ∧ ∀ x, atBase x Q=0 ↔ eval (xy x) q=0 := by
  have ir : Irreducible (split q) := Irreducible.map pack (Irreducible.map splitLinear irr)
  have be (x) : atBase x (split q)=0 ↔ eval (xy x) q=0 := by rw [split_eval,Complex.ofReal_eq_zero]
  have dp : 0<(split q).natDegree := by
    by_contra! h
    let v := (split q).coeff 0
    have eq : split q=Polynomial.C v := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    have nz : v≠0 := fun e ↦ ir.ne_zero (eq.trans (by simp [e]))
    apply inf; apply (v.roots.toFinset.finite_toSet.subset ?_); intro x hx
    have e := (be x).mpr hx; rw [eq] at e; exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr (by simpa [atBase] using e))
  refine ⟨_,ir,dp,(pack_box _).mono ?_,be⟩
  apply (linear_degree S ?_ (complexify q)).trans (show (complexify q).totalDegree ≤ q.totalDegree from Finset.sup_mono (support_map_subset ..))
  intro j; fin_cases j <;> apply (totalDegree_mul ..).trans <;> simp only [totalDegree_C,zero_add] <;>
    first | exact (totalDegree_add ..).trans (by simp) | exact (totalDegree_sub ..).trans (by simp)

end
end Research104.WindowMovie
