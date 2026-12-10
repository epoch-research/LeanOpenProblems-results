import FormalConjecturesUtil
/-! Selecting independent coordinates from uncountably many finite tuples. -/
namespace Erdos571.Lower
open Function Set
private theorem countable_adjoin_range {R L ι : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [Countable R] [Countable ι] (x : ι → L) : Countable (Algebra.adjoin R (range x)) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  let : Countable (MvPolynomial ι R) :=
    (show Injective (@AddMonoidAlgebra.coeff R (ι →₀ ℕ) _) from AddMonoidAlgebra.coeff_injective).countable
  exact (MvPolynomial.aeval (R := R) x).rangeRestrict_surjective.countable
theorem exists_transcendental_coordinate_outside {R L ι σ : Type*}
    [CommRing R] [IsDomain R] [Field L] [Algebra R L] [Module.IsTorsionFree R L] [Countable R]
    [Uncountable ι] [Finite σ] (u : ι → σ → L) (hu : Injective u)
    (S : Set ι) (hS : S.Countable) : ∃ i ∉ S, ∃ j, Transcendental R (u i j) := by
  let T : Set ι := {i | ∀ j, IsAlgebraic R (u i j)}
  have ht : T.Countable := by
    let U : Set L := {x | IsAlgebraic R x}
    let : Countable U := (Algebraic.countable R L).to_subtype
    let f (i : T) (j : σ) : U := ⟨u i.1 j, i.2 j⟩
    have hf : Injective f := by
      intro i k h
      exact Subtype.ext <| hu <| funext fun j => congrArg Subtype.val (congrFun h j)
    exact hf.countable.to_set
  by_contra! h
  apply not_countable_univ (α := ι)
  refine (hS.union ht).mono fun i _ => or_iff_not_imp_left.mpr fun hi j => ?_
  exact not_not.mp (h i hi j)
theorem select_independent_coordinates {R L ι σ : Type*}
    [CommRing R] [IsDomain R] [Field L] [Algebra R L] [Module.IsTorsionFree R L] [Countable R]
    [Uncountable ι] [Finite σ] (u : ι → σ → L) (hu : Injective u) (s : ℕ) :
    ∃ (e : Fin s ↪ ι) (j : Fin s → σ), AlgebraicIndependent R (fun k => u (e k) (j k)) := by
  classical
  induction s with
  | zero =>
    exact ⟨⟨Fin.elim0, isEmptyElim⟩, Fin.elim0, algebraicIndependent_empty_type_iff.mpr
      (Module.isTorsionFree_iff_algebraMap_injective.mp inferInstance)⟩
  | succ s ih =>
    obtain ⟨e, j, h⟩ := ih
    let x := fun k => u (e k) (j k)
    let R' := Algebra.adjoin R (range x)
    let : Countable R' := countable_adjoin_range x
    obtain ⟨i, hi, k, hk⟩ := exists_transcendental_coordinate_outside (R := R') u hu
      (range e) (countable_range _)
    refine ⟨Fin.Embedding.cons e hi, Fin.cons k j, ?_⟩
    convert ((h.option_iff_transcendental _).mpr hk).comp (finSuccEquiv s) (Equiv.injective _) using 1
    ext l
    refine Fin.cases ?_ (fun t => ?_) l <;> simp [Fin.Embedding.cons, Function.comp]
theorem select_independent_coordinates_with {R L ι σ κ : Type*}
    [CommRing R] [IsDomain R] [Field L] [Algebra R L] [Countable R] [Countable κ]
    [Uncountable ι] [Finite σ] (C : κ → L) (hC : AlgebraicIndependent R C)
    (u : ι → σ → L) (hu : Injective u) (s : ℕ) :
    ∃ (e : Fin s ↪ ι) (j : Fin s → σ),
      AlgebraicIndependent R (Sum.elim C (fun k => u (e k) (j k))) := by
  let R' := Algebra.adjoin R (range C)
  let : Countable R' := countable_adjoin_range C
  obtain ⟨e,j,h⟩ := select_independent_coordinates (R := R') u hu s
  refine ⟨e,j,?_⟩
  exact (algebraicIndependent_equiv' (Equiv.sumComm κ (Fin s)) (by ext t; cases t <;> rfl)).2
    (hC.sumElim h)
theorem exists_independent_of_uncountable (R L κ : Type*)
    [Field R] [Field L] [Algebra R L] [Countable R] [Uncountable L] [Finite κ] :
    ∃ C : κ → L, AlgebraicIndependent R C := by
  let u (i : L) (_ : Unit) := i
  have hu : Injective u := fun i k h => congrFun h ()
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨e, j, h⟩ := select_independent_coordinates (R := R) u hu n
  exact ⟨fun k => u (e (f k)) (j (f k)), h.comp f f.injective⟩
end Erdos571.Lower
