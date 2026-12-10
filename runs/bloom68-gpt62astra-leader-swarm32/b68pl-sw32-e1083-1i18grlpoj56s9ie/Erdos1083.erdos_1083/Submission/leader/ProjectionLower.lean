import Submission.SimultaneousNormalization
import Submission.FiberRank31

/-!
# A monomial basis of an affine function field over a finite linear projection
-/

namespace Erdos1083.NormField

open Module MvPolynomial Function Set IntermediateField Submodule

variable {σ : Type*} (K F : Type*) {L : Type*} [Field K] [Field F] [Field L]
variable [Algebra K L] [Algebra K F] [Algebra F L] [IsScalarTower K F L]

/-- Over an algebraic extension of `F`, the evaluations of the *coefficient-free*
monomials on any `K`-field-generating tuple span the entire extension as an `F`-space. -/
theorem span_monomials [Algebra.IsAlgebraic F L] (x : σ → L) (hg : base K x = ⊤) :
    span F (Set.range fun m : σ →₀ ℕ => aeval x (monomial m (1 : K))) = ⊤ := by
  have ht : Algebra.adjoin F (Set.range x) = ⊤ := IntermediateField.adjoin_eq_top_iff.mp
    (IntermediateField.adjoin_eq_top_of_adjoin_eq_top K hg)
  have hsurj : Function.Surjective (aeval x : MvPolynomial σ F →ₐ[F] L) := by
    rwa [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
  let g := (aeval x : MvPolynomial σ F →ₐ[F] L).toLinearMap
  have H := congrArg (Submodule.map g) (basisMonomials σ F).span_eq
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj] at H
  simpa only [g, coe_basisMonomials, LinearMap.coe_coe, AlgHom.toLinearMap_apply,
    Function.comp_def, aeval_monomial, map_one, one_mul] using H

/-- A coordinate monomial basis indexed by the precise field degree; it involves no
projection-dependent denominators. -/
theorem exists_monomial_basis [FiniteDimensional F L] (x : σ → L) (hg : base K x = ⊤) :
    ∃ m : Fin (finrank F L) → (σ →₀ ℕ),
      LinearIndependent F (fun i => aeval x (monomial (m i) (1 : K))) ∧
      span F (Set.range fun i => aeval x (monomial (m i) (1 : K))) = ⊤ := by
  classical
  let S := Set.range fun m : σ →₀ ℕ => aeval x (monomial m (1 : K))
  have hs : span F S = ⊤ := span_monomials K F x hg
  have h := Submodule.exists_fun_fin_finrank_span_eq F S
  rw [hs, finrank_top] at h
  obtain ⟨f, hf, hspan, hli⟩ := h
  choose m hm using hf
  exact ⟨m, by simpa only [hm] using hli, by simpa only [hm] using hspan⟩

/-- The exact field degree of a finite projection gives a Hilbert-function lower
bound with an additive degree offset. The offset can depend on the component and the
projection; the leading coefficient cannot. -/
theorem FiniteProjection.shifted_lower {d r : ℕ} {c : Fin r → Fin d → K}
    (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (h : FiniteProjection c (fracCoord K I)) :
    ∃ s : ℕ, ∀ n, finrank (base K (linParam c (fracCoord K I))) (funcField K I) *
      (n+r).choose r ≤ finrank K ((restrictTotalDegree (Fin d) K (n+s)).map
        (Ideal.Quotient.mkₐ K I).toLinearMap) := by
  classical
  let A := MvPolynomial (Fin d) K ⧸ I
  let T := funcField K I
  let x := fracCoord K I
  let y := linParam c x
  let B := base K y
  have : FiniteDimensional B T := h.finite
  let φ := Ideal.Quotient.mkₐ K I
  let J := IsScalarTower.toAlgHom K A T
  let b : Fin r → MvPolynomial (Fin d) K := linParam c (X (R := K))
  let u (j : Fin r) : B := ⟨y j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hu : AlgebraicIndependent K u := AlgebraicIndependent.of_comp B.val h.basis.1
  have hφ (p : MvPolynomial (Fin d) K) : J (φ p) = aeval x p := (fracCoord_eval K I p).symm
  have hb (j) : (b j).totalDegree ≤ 1 := by
    apply (totalDegree_finsetSum _ _).trans (Finset.sup_le _)
    intro i _
    exact (totalDegree_smul_le _ _).trans (le_of_eq (totalDegree_X i))
  have hcomm (j : Fin r) (a : A) : J.toLinearMap (φ (b j) * a) = u j • J.toLinearMap a := by
    change J (φ (b j) * a) = y j * J a
    rw [map_mul, hφ]
    simp [b, y, linParam]
  obtain ⟨m, hli, _⟩ := exists_monomial_basis K B x (fracCoord_gen K I)
  let v (i : Fin (finrank B T)) : MvPolynomial (Fin d) K := monomial (m i) 1
  let s := Finset.univ.sup fun i => (v i).totalDegree
  have hv i : (v i).totalDegree ≤ s := Finset.le_sup (f := fun i => (v i).totalDegree) (Finset.mem_univ i)
  have hi : LinearIndependent B (fun i => J.toLinearMap (φ (v i))) := by
    simpa only [AlgHom.toLinearMap_apply, hφ, v] using hli
  refine ⟨s, fun n => ?_⟩
  have H := FiberRank.choose_slice_lower φ J.toLinearMap b hb u hu hcomm v s n hv hi
  rw [Fintype.card_fin, Fintype.card_fin, Nat.add_comm r n, Nat.choose_symm_add, Nat.add_comm s n] at H
  exact H

end Erdos1083.NormField
