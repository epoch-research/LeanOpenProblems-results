import Submission.KummerDegreeLower

/-! # Dimension-matched rank bounds with unequal parameter costs

Independent generic parameters of pullback costs `a j` provide an entire ordinary degree
simplex, divided by the product of the parameter costs. For a maximal affine flat of projected
rank one less than its dimension, just one parameter has the large cost.
-/
namespace Erdos1083.KummerPieces
noncomputable section
open MvPolynomial Module
open scoped Classical
variable {k σ τ : Type*} [Field k] [Fintype σ] [Fintype τ]

omit [Fintype σ] in
/-- Substituting polynomials of degrees ≤`a j` into an `a`-weighted polynomial of cost
at most `t` yields an ordinary polynomial of degree at most `t`. -/
theorem subst_totalDegree_weighted (a : τ → ℕ) (b : τ → MvPolynomial σ k)
    (hb : ∀ j, (b j).totalDegree ≤ a j) {p : MvPolynomial τ k} {t : ℕ}
    (hp : p ∈ weightedSpace a 0 t) : (aeval b p).totalDegree ≤ t := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro m hm
  change ((bind₁ b) (monomial m (coeff m p))).totalDegree ≤ t
  rw [bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  have H : 0 + ∑ i, a i * m i ≤ t := hp hm
  rw [zero_add] at H
  apply le_trans _ H
  calc
    _ ≤ ∑ i ∈ m.support, a i * m i := by
      exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans <| by
        have := Nat.mul_le_mul_left (m i) (hb i)
        simpa only [Nat.mul_comm] using this
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

omit [Fintype σ] in
/-- Evaluation on the entire parameter affine space preserves the formal polynomial rank. -/
lemma injective_evalSet_univ [Infinite k] :
    Function.Injective (evalSet (Set.univ : Set (σ → k))) := by
  intro f g h
  apply MvPolynomial.funext
  intro x
  exact congrFun h ⟨x, trivial⟩

/-- Every ordinary simplex is covered by the parameter-residue pieces, each fitting the
weighted simplex at the same degree. -/
theorem choose_le_prod_costs [Infinite k] (a : τ → ℕ) (ha : ∀ j, 0 < a j) (t : ℕ) :
    (t + Fintype.card τ).choose (Fintype.card τ) ≤ (∏ j, a j) * finrank k (weightedSpace (k:=k) a 0 t) := by
  let U : Set (τ → k) := Set.univ
  have hi : Function.Injective (evalSet U) := injective_evalSet_univ
  have h1 := ((restrictTotalDegree τ k t).equivMapOfInjective (evalSet U).toLinearMap hi).finrank_eq
  have h2 := ((weightedSpace (k:=k) a 0 t).equivMapOfInjective (evalSet U).toLinearMap hi).finrank_eq
  calc
    _ = finrank k (restrictTotalDegree τ k t) := by
      rw [FiberRank.finrank_restrictTotalDegree]
      simp only [Nat.add_comm t _, Nat.choose_symm_add (a := Fintype.card τ) (b := t)]
    _ = finrank k (ordinaryValues (powerMap a ⁻¹' U) t) := by
      rw [show powerMap a ⁻¹' U = U from Set.preimage_univ]
      exact h1
    _ ≤ _ := (finrank_lift_le U a ha t).trans_eq (congrArg ((∏ j, a j) * ·) h2.symm)

/-- The space on the unramified base locus already contains every weighted parameter
polynomial. This needs only algebraic independence, not finiteness or normalization. -/
theorem mixed_parameter_injection {L : Type*} [Field L] [Algebra k L]
    (ψ : MvPolynomial σ k →ₐ[k] L) (Y : Set (σ → k))
    (hker : RingHom.ker (evalSet Y).toRingHom ≤ RingHom.ker ψ.toRingHom)
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (a : τ → ℕ) (b : τ → MvPolynomial σ k)
    (hb : ∀ j, (lift w (b j)).totalDegree ≤ a j)
    (hi : AlgebraicIndependent k (fun j => ψ (b j))) (t : ℕ) :
    finrank k (weightedSpace (k:=k) a 0 t) ≤ finrank k (weightedValues Y w 0 t) := by
  let A := (weightedSpace (k:=k) a 0 t)
  let B := weightedValues Y w 0 t
  have : FiniteDimensional k B := finite_weightedValues _ _ hw _ _
  let f := ((evalSet Y).toLinearMap.comp (aeval b).toLinearMap).comp A.subtype
  have hm (p : A) : f p ∈ B := by
    refine ⟨aeval b p.val, (mem_weightedSpace_iff hw t _).mpr ?_, rfl⟩
    have he := DFunLike.congr_fun (MvPolynomial.comp_aeval b (lift w)) p.val
    change lift w (aeval b p.val) = _ at he
    rw [he]
    exact subst_totalDegree_weighted a _ hb p.property
  let f' := f.codRestrict B hm
  have hinj : Function.Injective f' := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p h
    apply Subtype.ext
    have hh : ψ (aeval b p.val) = 0 := hker (show aeval b p.val ∈ RingHom.ker (evalSet Y).toRingHom from
      congrArg Subtype.val h)
    exact hi.eq_zero_of_aeval_eq_zero _ ((DFunLike.congr_fun (MvPolynomial.comp_aeval b ψ) p.val).symm.trans hh)
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- Mixed-index lower bound. The cost of the high-weight coordinates in the normalization
is incurred once per such parameter, not once per ambient coordinate. -/
theorem mixed_lift_lower [IsAlgClosed k] [CharZero k] {L : Type*} [Field L] [Algebra k L]
    (I : Ideal (MvPolynomial σ k)) [I.IsPrime]
    (ψ : MvPolynomial σ k →ₐ[k] L) (hψ : I ≤ RingHom.ker ψ.toRingHom)
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (hIw : ∀ i, w i ≠ 1 → X i ∉ I)
    (a : τ → ℕ) (ha : ∀ j, 0 < a j) (b : τ → MvPolynomial σ k)
    (hb : ∀ j, (lift w (b j)).totalDegree ≤ a j)
    (hi : AlgebraicIndependent k (fun j => ψ (b j))) (t : ℕ) :
    (∏ i, w i) * (t + Fintype.card τ).choose (Fintype.card τ) ≤
      (∏ j, a j) * finrank k (ordinaryValues (zeroLocus k (I.map (lift w).toRingHom))
        (t + ∑ i, (w i - 1))) := by
  let Y := zeroLocus k I ∩ {x | offBranch w x}
  have hker : RingHom.ker (evalSet Y).toRingHom ≤ RingHom.ker ψ.toRingHom :=
    (ker_offBranch_locus I w hIw).le.trans hψ
  have h1 := choose_le_prod_costs (k:=k) a ha t
  have h2 := mixed_parameter_injection ψ Y hker w hw a b hb hi t
  have h3 := mul_finrank_weighted_le_lift_offBranch Y w hw (fun _ hy => hy.2) t
  have h4 := finrank_ordinaryValues_mono (Set.preimage_mono (f:=powerMap (k:=k) w)
    (show Y ⊆ zeroLocus k I from Set.inter_subset_left)) (t + ∑ i, (w i-1))
  rw [zeroLocus_map_lift]
  calc
    _ ≤ (∏ i, w i) * ((∏ j, a j) * finrank k (weightedValues Y w 0 t)) :=
      Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ h2))
    _ ≤ _ := (Nat.mul_left_comm _ _ _).trans_le (Nat.mul_le_mul_left _ (h3.trans h4))

end
end Erdos1083.KummerPieces
