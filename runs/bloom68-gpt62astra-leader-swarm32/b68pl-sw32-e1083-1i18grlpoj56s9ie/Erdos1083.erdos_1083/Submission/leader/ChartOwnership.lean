import FormalConjecturesUtil

/-! # Specialization of shifted, framed sample ideals to the intrinsic source-target coordinates -/

noncomputable section
namespace Erdos1083.ChartOwnership

open MvPolynomial Matrix
open scoped Matrix

variable {ι E k : Type*} [Fintype ι] [Field E] [Field k] [Algebra k E]

/-- Visible first `target−U·source`, then shifted hidden `source−c`. -/
def frame {L : Type*} [Field L] [Algebra E L] (U : Matrix ι ι E) (c : ι → E) (x y : ι → L) : ι ⊕ ι → L :=
  Sum.elim (y - U.map (algebraMap E L) *ᵥ x) (x - (algebraMap E L ∘ c))

private def source (c : ι → E) (i : ι) : MvPolynomial (ι ⊕ ι) E := X (.inr i) + C (c i)

/-- Inverse-coordinate substitution on physical tests: inl is original source,
inr original target. The original test may have a smaller coefficient field. -/
def restore (U : Matrix ι ι E) (c : ι → E) : MvPolynomial (ι ⊕ ι) k →ₐ[k] MvPolynomial (ι ⊕ ι) E :=
  aeval (Sum.elim (source c) (fun i => X (.inl i) + ∑ j, C (U i j) * source c j))

variable {L : Type*} [Field L] [Algebra E L] [Algebra k L] [IsScalarTower k E L]

/-- Evaluation commutes with undoing the frame and the heavy-coordinate shift. -/
theorem eval_restore (U : Matrix ι ι E) (c : ι → E) (x y : ι → L) (f : MvPolynomial (ι ⊕ ι) k) :
    aeval (frame U c x y) (restore U c f) = aeval (Sum.elim x y) f := by
  have eqs (i : ι) : aeval (frame U c x y) (source c i) = x i := by
    simp [source, frame]
  let φ := (aeval (R:=E) (frame U c x y)).restrictScalars k
  have h : φ.comp (restore U c) = aeval (Sum.elim x y) := by
    apply MvPolynomial.algHom_ext
    rintro (i|i) <;> simp only [AlgHom.comp_apply, restore, aeval_X, Sum.elim_inl, Sum.elim_inr]
    · exact eqs i
    · simp only [φ, AlgHom.restrictScalars_apply, map_add, aeval_X, map_sum, map_mul, aeval_C, eqs]
      simp only [frame,
        Sum.elim_inl, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, sub_add_cancel]
  exact congrArg (fun a : MvPolynomial (ι ⊕ ι) k →ₐ[k] L => a f) h

/-- Evaluation at any pair after embedding its intrinsic function field into
an arbitrary scalar-mixed field. The two intrinsic fields need not embed in
one another, need not be algebraically closed, and may contain singular data. -/
theorem eval_restore_scalar {W : Type*} [Field W] [Algebra k W] [Algebra W L] [IsScalarTower k W L]
    (U : Matrix ι ι E) (c : ι → E) (x y : ι → W) (f : MvPolynomial (ι ⊕ ι) k) :
    aeval (frame U c (algebraMap W L ∘ x) (algebraMap W L ∘ y)) (restore U c f) =
      algebraMap W L (aeval (Sum.elim x y) f) := by
  rw [eval_restore]
  let φ := IsScalarTower.toAlgHom k W L
  change _ = φ (aeval _ f)
  rw [comp_aeval_apply]
  have he : Sum.elim (algebraMap W L ∘ x) (algebraMap W L ∘ y) = (fun i => φ (Sum.elim x y i)) := by
    funext i; cases i <;> rfl
  rw [he]

/-- A framed mixed-field vanishing-ideal inclusion entails the intrinsic
specialization needed by the null-plane classification. In each endpoint
`L,L'` is an extension of both the frame coefficient field and the respective
intrinsic coordinate field; typically `W'=ℂ` and `L'=E`. -/
theorem unframe_ownership {W W' L' : Type*} [Field W] [Field W'] [Field L']
    [Algebra k W] [Algebra k W'] [Algebra W L] [IsScalarTower k W L]
    [Algebra E L'] [Algebra k L'] [IsScalarTower k E L'] [Algebra W' L'] [IsScalarTower k W' L']
    (U : Matrix ι ι E) (c : ι → E) (x y : ι → W) (x' y' : ι → W')
    (h : RingHom.ker (aeval (R:=E) (frame U c (algebraMap W L ∘ x) (algebraMap W L ∘ y))).toRingHom ≤
      RingHom.ker (aeval (R:=E) (frame U c (algebraMap W' L' ∘ x') (algebraMap W' L' ∘ y'))).toRingHom) :
    RingHom.ker (aeval (R:=k) (Sum.elim x y)).toRingHom ≤ RingHom.ker (aeval (R:=k) (Sum.elim x' y')).toRingHom := by
  intro f hf
  change aeval (R:=k) (Sum.elim x y) f = 0 at hf
  change aeval (R:=k) (Sum.elim x' y') f = 0
  have hg : restore U c f ∈ RingHom.ker (aeval (R:=E) (frame U c (algebraMap W L ∘ x) (algebraMap W L ∘ y))).toRingHom := by
    change aeval _ (restore U c f) = 0
    rw [eval_restore_scalar, hf, map_zero]
  have ht := h hg
  change aeval _ (restore U c f) = 0 at ht
  rw [eval_restore_scalar] at ht
  exact (map_eq_zero_iff _ (algebraMap W' L').injective).mp ht

end Erdos1083.ChartOwnership
