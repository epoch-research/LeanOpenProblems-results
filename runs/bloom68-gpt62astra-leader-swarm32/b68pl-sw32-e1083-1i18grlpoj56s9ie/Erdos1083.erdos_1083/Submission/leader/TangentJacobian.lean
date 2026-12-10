import Submission.WittPivot

/-! # Tangent matrices before and after adjoining independent frame parameters -/

noncomputable section
namespace Erdos1083.TangentJacobian

open Module Set Matrix CoordinateDerivations DifferentialRank
open scoped Matrix

section Intrinsic
variable {k W ι : Type*} [Field k] [Field W] [Algebra k W] [CharZero k]

/-- Derivations are recovered by multiplying by the intrinsic Jacobian. -/
theorem jac_mulVec (D : Derivation k W W) [Fintype ι] {z : ι → W}
    (hz : IsTranscendenceBasis k z) {τ : Type*} (x : τ → W) :
    jac hz x *ᵥ (D ∘ z) = D ∘ x := by
  funext t
  have h := congrArg D.liftKaehlerDifferential ((basis hz).sum_repr (KaehlerDifferential.D k W (x t)))
  change (∑ i, (basis hz).repr (KaehlerDifferential.D k W (x t)) i * D (z i)) = D (x t)
  simpa only [map_sum, map_smul, basis_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] using h

/-- It suffices for a tangent derivation to vanish on generators up to algebraicity. -/
theorem eq_zero_of_zero_on_generators (S : Set W) [Algebra.IsAlgebraic (Algebra.adjoin k S) W]
    {V : Type*} [AddCommGroup V] [Module k V] [Module W V] [IsScalarTower k W V]
    (D : Derivation k W V) (hD : ∀ a ∈ S, D a = 0) : D = 0 := by
  obtain ⟨s, hs, h⟩ := exists_isTranscendenceBasis_subset (R := k) S
  exact CoordinateDerivations.ext h D 0 fun i => hD _ (hs i.property)

/-- The visible field has transcendence degree at least the Jacobian rank. -/
theorem jac_rank_le_trdeg [Fintype ι] {z : ι → W} {τ : Type*} [Fintype τ]
    (hz : IsTranscendenceBasis k z) (y : τ → W) (T : IntermediateField k W) (hy : ∀ i, y i ∈ T) :
    ((jac hz y).rank : Cardinal) ≤ Algebra.trdeg k T := by
  classical
  let M := jac hz y
  obtain ⟨s, _, _, hspan, hli⟩ := exists_linearIndepOn_extension (v := M.row)
    (linearIndepOn_empty W _) (empty_subset (univ : Set τ))
  have hsr : Submodule.span W (range M.row) = Submodule.span W (M.row '' s) := by
    rw [image_univ] at hspan
    exact le_antisymm (Submodule.span_le.mpr hspan)
      (Submodule.span_mono (image_subset_range _ _))
  have hr : M.rank = Fintype.card s := by
    rw [Matrix.rank_eq_finrank_span_row, hsr]
    have h := linearIndependent_iff_card_eq_finrank_span.mp hli
    rw [Set.image_eq_range]
    exact h.symm
  let t : s → T := fun i => ⟨y i, hy i⟩
  have hA : AlgebraicIndependent k t := by
    apply AlgebraicIndependent.of_comp T.val
    apply (algebraicIndependent_iff_rows hz _).mpr
    exact hli
  change (M.rank : Cardinal) ≤ _
  rw [hr]
  simpa only [Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.nat_le_lift_iff] using hA.lift_cardinalMk_le_trdeg

end Intrinsic

section ScalarMix
variable {k W E L : Type*} [Field k] [Field W] [Field E] [Field L]
  [Algebra k W] [Algebra k E] [Algebra W L] [Algebra E L] [Algebra k L]
  [IsScalarTower k W L] [IsScalarTower k E L] [CharZero k] [CharZero E]
  {ι : Type*} {z : ι → W}

/-- If intrinsic transcendence coordinates remain a transcendence basis after
scalar mixing, their formal partial derivatives on physical functions do not change. -/
theorem coordDer_mix (hz : IsTranscendenceBasis k z)
    (hm : IsTranscendenceBasis E (algebraMap W L ∘ z)) (i : ι) (a : W) :
    coordDer hm i (algebraMap W L a) = algebraMap W L (coordDer hz i a) := by
  classical
  let D₁ := ((coordDer hm i).restrictScalars k).compAlgebraMap W
  let D₂ := (Algebra.linearMap W L).compDer (coordDer hz i)
  have he : D₁ = D₂ := by
    apply CoordinateDerivations.ext hz
    intro j
    change coordDer hm i ((algebraMap W L ∘ z) j) = algebraMap W L (coordDer hz i (z j))
    rw [coordDer_apply_coord hm, coordDer_apply_coord hz]
    split <;> simp
  exact congrArg (fun D : Derivation k W L => D a) he

/-- Visible translation tuple `b−Ua` in the parameter-field frame `U`. -/
def visible {ι : Type*} [Fintype ι] (U : Matrix ι ι E) (x y : ι → W) : ι → L :=
  (algebraMap W L ∘ y) - U.map (algebraMap E L) *ᵥ (algebraMap W L ∘ x)

/-- The Jacobian of the translation projection is `N−UM` with `M,N` genuinely
constant tangent matrices over the unmixed function field. -/
theorem jac_visible {τ : Type*} [Fintype τ] (hz : IsTranscendenceBasis k z)
    (hm : IsTranscendenceBasis E (algebraMap W L ∘ z)) (U : Matrix τ τ E) (x y : τ → W) :
    jac hm (visible (L:=L) U x y) = (jac hz y).map (algebraMap W L) -
      U.map (algebraMap E L) * (jac hz x).map (algebraMap W L) := by
  ext j i
  simp [visible, jac, Matrix.mulVec, dotProduct, Matrix.mul_apply, Derivation.leibniz,
    coordDer_mix hz hm]

/-- The two scalar-mixed intrinsic tangent Jacobians together still have
independent columns, without any separability condition beyond characteristic zero. -/
theorem joint_cols [Fintype ι] {τ : Type*} (hz : IsTranscendenceBasis k z)
    (hm : IsTranscendenceBasis E (algebraMap W L ∘ z)) (x y : τ → W)
    [Algebra.IsAlgebraic (Algebra.adjoin k (range x ∪ range y)) W] :
    LinearIndependent L (fromRows ((jac hz x).map (algebraMap W L)) ((jac hz y).map (algebraMap W L))).col := by
  classical
  apply Matrix.mulVec_injective_iff.mp
  let A := fromRows ((jac hz x).map (algebraMap W L)) ((jac hz y).map (algebraMap W L))
  change Function.Injective A.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  obtain ⟨D, hD, _⟩ := existsUnique_derivation hm c
  have hDa : D ∘ (algebraMap W L ∘ z) = c := funext hD
  have hj (v : τ → W) : (jac hz v).map (algebraMap W L) *ᵥ c = D ∘ (algebraMap W L ∘ v) := by
    have he : jac hm (algebraMap W L ∘ v) = (jac hz v).map (algebraMap W L) := by
      ext j i; exact coordDer_mix hz hm i (v j)
    rw [← he, ← hDa, jac_mulVec]
  simp only [A, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec, hj] at hc
  let D₀ := (D.restrictScalars k).compAlgebraMap W
  have hz₀ : D₀ = 0 := by
    apply eq_zero_of_zero_on_generators (range x ∪ range y)
    rintro a (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact congrFun hc (.inl j)
    · exact congrFun hc (.inr j)
  funext i
  exact (hD i).symm.trans (congrArg (fun d : Derivation k W L => d (z i)) hz₀)

end ScalarMix

end Erdos1083.TangentJacobian
