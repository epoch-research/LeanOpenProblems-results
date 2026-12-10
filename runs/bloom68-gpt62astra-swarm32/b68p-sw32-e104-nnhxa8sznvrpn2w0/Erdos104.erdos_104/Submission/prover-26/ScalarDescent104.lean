import FormalConjecturesUtil

/-! # Descent of a scalar tested in common overfields

The common overfield can be taken in the maximum of the universes of the two extensions.
In characteristic zero, agreement under *all* pairs of embeddings already implies descent,
without any algebraicity assumption on the elements or the extensions.
-/

namespace Erdos104.ScalarDescent

open scoped TensorProduct IntermediateField

universe u v w

/-- Two fields over `F` embed over `F` into a common field. -/
theorem exists_common_overfield (F : Type v) (X : Type u) (Y : Type w)
    [Field F] [Field X] [Field Y] [Algebra F X] [Algebra F Y] :
    ∃ (E : Type (max u w)) (_ : Field E) (_ : Algebra F E),
      Nonempty (X →ₐ[F] E) ∧ Nonempty (Y →ₐ[F] E) := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (X ⊗[F] Y)
  let := Ideal.Quotient.field I
  exact ⟨(X ⊗[F] Y) ⧸ I, inferInstance, inferInstance,
    ⟨(Ideal.Quotient.mkₐ F I).comp Algebra.TensorProduct.includeLeft⟩,
    ⟨(Ideal.Quotient.mkₐ F I).comp Algebra.TensorProduct.includeRight⟩⟩

/-- If `x` and `y` agree in every common overfield under every pair of `F`-embeddings,
they come from the same scalar of `F`. Only the base field needs a characteristic hypothesis. -/
theorem exists_scalar_of_forall (F : Type v) {X : Type u} {Y : Type w}
    [Field F] [CharZero F] [Field X] [Field Y] [Algebra F X] [Algebra F Y]
    (x : X) (y : Y)
    (h : ∀ (Ω : Type (max u w)) [Field Ω] [Algebra F Ω],
      ∀ (f : X →ₐ[F] Ω) (g : Y →ₐ[F] Ω), f x = g y) :
    ∃ c : F, x = algebraMap F X c ∧ y = algebraMap F Y c := by
  let S := F⟮x⟯
  let a : S := IntermediateField.AdjoinSimple.gen F x
  obtain ⟨L, _, _, ⟨i⟩, ⟨j⟩⟩ := exists_common_overfield F (AlgebraicClosure S) Y
  -- Amalgamating over `S` extends an arbitrary embedding of the simple field,
  -- at the cost of enlarging the target. The embedding of `Y` is kept fixed.
  have agrees (r : S →ₐ[F] L) : r a = j y := by
    let : Algebra S L := r.toRingHom.toAlgebra
    let : IsScalarTower F S L := IsScalarTower.of_algHom r
    obtain ⟨M, _, _, ⟨p⟩, ⟨q⟩⟩ := exists_common_overfield S X L
    let : Algebra F M := ((algebraMap S M).comp (algebraMap F S)).toAlgebra
    let : IsScalarTower F S M := IsScalarTower.of_algebraMap_eq' rfl
    apply q.injective
    calc
      q (r a) = algebraMap S M a := q.commutes a
      _ = p x := (p.commutes a).symm
      _ = q (j y) := h M (p.restrictScalars F) ((q.restrictScalars F).comp j)
  -- Thus all embeddings into the algebraic closure agree on the generator of `S`.
  have : IsPurelyInseparable F S := (isPurelyInseparable_iff_subsingleton_emb F S).2 ⟨by
    intro f g
    apply IntermediateField.adjoin_algHom_ext F
    rintro z (rfl : z = x)
    exact i.injective ((agrees (i.comp f)).trans (agrees (i.comp g)).symm)⟩
  obtain ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem F 1 a
  have ha : algebraMap F S c = a := by simpa using hc
  have hx : algebraMap F X c = x := congrArg (fun s : S => s.val) ha
  let r : S →ₐ[F] L := i.comp (IsScalarTower.toAlgHom F S (AlgebraicClosure S))
  refine ⟨c, hx.symm, j.injective ?_⟩
  calc
    j y = r a := (agrees r).symm
    _ = algebraMap F L c := by rw [← ha, r.commutes]
    _ = j (algebraMap F Y c) := (j.commutes c).symm

end Erdos104.ScalarDescent
