import Submission.MixedFrameField

/-! # The Cayley difference projection as a finite projection on a small constant locus

The first block of coordinates is `b`, the second is `a`, so the visible projection
has rows `[I|-U]`. The transcendence-degree inequality below has exactly the quantifiers
of `ProjectionCone.scaled_integral_of_center_trdeg`'s hypothesis `avoid`.
-/

open Module MvPolynomial Matrix Algebra Set
open scoped Matrix

noncomputable section
namespace Erdos1083.CayleyRows

variable {d : ℕ}

/-- The `d` light rows on intrinsic `(b,a)` coordinates before shearing. -/
def rows {F : Type*} [Ring F] (U : Matrix (Fin d) (Fin d) F) (i : Fin d) : Fin d ⊕ Fin d → F :=
  Sum.elim (fun j => if i = j then 1 else 0) (fun j => -U i j)

@[simp] theorem sum_rows {F B : Type*} [CommRing F] [AddCommGroup B] [Module F B]
    (U : Matrix (Fin d) (Fin d) F) (z : Fin d ⊕ Fin d → B) (j : Fin d) :
    ∑ i, rows U j i • z i = z (.inl j) - ∑ i, U j i • z (.inr i) := by
  simp [rows, Fintype.sum_sum_type, ite_smul, sub_eq_add_neg]

variable {K F Ω A : Type} [Field K] [Field F] [Algebra K F] [Field Ω] [Algebra K Ω]
  [Algebra F Ω] [IsScalarTower K F Ω] [CommRing A] [IsDomain A] [Algebra K A]

omit [Algebra K F] [IsScalarTower K F Ω] [IsDomain A] in
/-- On any `k`-constant locus of dimension `<d`, a matrix with the NoSmallCenter property
over `k` satisfies the infinity-avoidance premise of the generic-finiteness criterion. -/
theorem avoid_trdeg (U : Matrix (Fin d) (Fin d) F)
    (hU : CayleyTangent.NoSmallCenter K ((algebraMap F Ω).mapMatrix U))
    (hdim : trdeg K A < (d : Cardinal)) (w : Fin d ⊕ Fin d → Ω) (hw : ∃ i, w i = 1)
    (hz : ∀ j, (∑ i, rows U j i • w i) = 0) :
    ¬ (trdeg K (IntermediateField.adjoin K (range w)) + 1 ≤ trdeg K A) := by
  intro hle
  let W := IntermediateField.adjoin K (range w)
  have hlt : trdeg K W + 1 < (d : Cardinal) := hle.trans_lt hdim
  have hh : trdeg K W < ((d - 1 : ℕ) : Cardinal) := by
    obtain ⟨r,hr⟩ := Cardinal.lt_aleph0.mp ((le_self_add.trans_lt hlt).trans Cardinal.natCast_lt_aleph0)
    rw [hr] at hlt ⊢; norm_cast at hlt ⊢; omega
  let a i := w (.inr i); let b i := w (.inl i)
  have heq : (algebraMap F Ω).mapMatrix U *ᵥ a = b := by
    funext j
    symm; have h := sub_eq_zero.mp ((sum_rows U w j).symm.trans (hz j))
    simpa [a,b,Matrix.mulVec, dotProduct, Algebra.smul_def] using h
  have ha : a ≠ 0 := by
    intro h
    have hb : b = 0 := by simpa [h] using heq.symm
    obtain ⟨i,hi⟩ := hw
    cases i with
    | inl i => exact one_ne_zero (hi.symm.trans (congrFun hb i))
    | inr i => exact one_ne_zero (hi.symm.trans (congrFun h i))
  exact hU W hh a b (fun i => IntermediateField.subset_adjoin K (range w) (Set.mem_range_self (Sum.inr i)))
    (fun i => IntermediateField.subset_adjoin K (range w) (Set.mem_range_self (Sum.inl i))) ha heq

omit [IsDomain A] in
/-- The avoidance criterion holds directly for a Cayley chart with algebraically independent
coefficients in the original frame field `F`, after mapping into the test field `Ω`. -/
theorem signed_avoid_trdeg [CharZero Ω] (hdim : trdeg K A < (d : Cardinal))
    (u : CayleyCenter.Edge d → F) (hu : AlgebraicIndependent K u) (t : Fin d)
    (sgn : F) (hs : sgn = 1 ∨ sgn = -1) (w : Fin d ⊕ Fin d → Ω) (hw : ∃ i, w i = 1)
    (hz : ∀ j, (∑ i, rows (MixedFrameField.signedCayley t sgn u) j i • w i) = 0) :
    ¬ (trdeg K (IntermediateField.adjoin K (range w)) + 1 ≤ trdeg K A) := by
  apply avoid_trdeg _ _ hdim w hw hz
  rw [MixedFrameField.map_signedCayley _ _ _ _ hu]
  have hi : AlgebraicIndependent K (algebraMap F Ω ∘ u) := hu.map' (f:=IsScalarTower.toAlgHom K F Ω) (algebraMap F Ω).injective
  apply (MixedFrameField.signedCayley_spec _ _ _ _ hi).2.2
  rcases hs with rfl|rfl <;> simp

end Erdos1083.CayleyRows
