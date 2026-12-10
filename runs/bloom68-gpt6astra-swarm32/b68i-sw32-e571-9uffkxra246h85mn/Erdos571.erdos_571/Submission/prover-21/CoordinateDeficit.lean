import Submission.TranscendenceDeficit20

/-! Linear coefficient constraints over a field of geometric coordinates. -/

noncomputable section

namespace Erdos571.CoordinateDeficit

open IntermediateField

/-- The generators of a field adjoin, viewed as elements of that field. -/
def generator {K L I : Type*} [Field K] [Field L] [Algebra K L] (x : I → L) :
    I → adjoin K (Set.range x) := fun i => ⟨x i, subset_adjoin K _ ⟨i, rfl⟩⟩

@[simp] theorem coe_generator {K L I : Type*} [Field K] [Field L] [Algebra K L]
    (x : I → L) (i : I) : (generator (K := K) x i : L) = x i := rfl

theorem adjoin_generator_eq_top {K L I : Type*} [Field K] [Field L] [Algebra K L]
    (x : I → L) : adjoin K (Set.range (generator (K := K) x)) = ⊤ := by
  apply IntermediateField.map_injective (adjoin K (Set.range x)).val
  rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val]
  congr 1
  rw [← Set.range_comp]
  rfl

theorem isAlgebraic_generator {K L I : Type*} [Field K] [Field L] [Algebra K L]
    (x : I → L) : Algebra.IsAlgebraic
      (Algebra.adjoin K (Set.range (generator (K := K) x))) (adjoin K (Set.range x)) := by
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  rw [adjoin_generator_eq_top]
  infer_instance

theorem trdeg_adjoin_le_card {K L I : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype I] (x : I → L) :
    Algebra.trdeg K (adjoin K (Set.range x)) ≤ (Fintype.card I : Cardinal) := by
  classical
  haveI := isAlgebraic_generator (K := K) x
  letI : Fintype (Set.range (generator (K := K) x)) :=
    Fintype.ofFinite _
  have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk K
    (Set.range (generator (K := K) x))
  have hc : Fintype.card (Set.range (generator (K := K) x)) ≤ Fintype.card I :=
    Fintype.card_range_le _
  exact h.trans (by rw [Cardinal.mk_fintype]; exact_mod_cast hc)

/-- Independent linear constraints on generic coefficients consume geometric coordinates.
  The selected coordinates are jointly independent with the coefficients, but all geometric
  coordinates may satisfy arbitrary algebraic relations and may lie in a huge ambient field. -/
theorem card_constraints_add_independent_le_coordinates
    {k L I J T S : Type*} [Field k] [Field L] [Algebra k L]
    [Fintype I] [Fintype J] [Fintype T] [Fintype S]
    (x : I → L) (y : T → L) (selected : S → T)
    (hind : AlgebraicIndependent k (Sum.elim x (y ∘ selected)))
    (r : J → I →₀ adjoin k (Set.range y))
    (hr : LinearIndependent (adjoin k (Set.range y)) r)
    (heq : ∀ j, Finsupp.linearCombination (adjoin k (Set.range y)) x (r j) = 0) :
    Fintype.card S + Fintype.card J ≤ Fintype.card T := by
  classical
  let K := adjoin k (Set.range y)
  let M := adjoin K (Set.range x)
  let xM : I → M := generator (K := K) x
  let zM : S → M := fun s => algebraMap K M (generator (K := k) y (selected s))
  have hindM : AlgebraicIndependent k (Sum.elim xM zM) := by
    apply AlgebraicIndependent.of_comp (M.val.restrictScalars k)
    convert hind using 1
    ext i
    cases i <;> rfl
  haveI := isAlgebraic_generator (K := K) x
  have heqM : ∀ j, Finsupp.linearCombination K xM (r j) = 0 := by
    intro j
    apply M.val.injective
    change M.val (Finsupp.linearCombination K xM (r j)) = 0
    simp only [Finsupp.linearCombination_apply, map_finsuppSum, map_smul]
    change Finsupp.linearCombination K x (r j) = 0
    exact heq j
  have htK := trdeg_adjoin_le_card (K := k) y
  have htM := Erdos571Algebra.trdeg_add_card_le_of_linear_relations xM r hr heqM
  haveI : FaithfulSMul K M :=
    (faithfulSMul_iff_algebraMap_injective K M).mpr (algebraMap K M).injective
  have htower : Algebra.trdeg k K + Algebra.trdeg K M = Algebra.trdeg k M :=
    trdeg_add_eq k K (A := M)
  have hlower : ((Fintype.card I + Fintype.card S : ℕ) : Cardinal) ≤ Algebra.trdeg k M := by
    have h := hindM.lift_cardinalMk_le_trdeg
    rw [Cardinal.mk_fintype, Fintype.card_sum, Cardinal.lift_natCast] at h
    exact Cardinal.lift_le.mp (by simpa only [Cardinal.lift_natCast] using h)
  have hfinal : (((Fintype.card I + Fintype.card S) + Fintype.card J : ℕ) : Cardinal) ≤
      ((Fintype.card T + Fintype.card I : ℕ) : Cardinal) := by
    push_cast
    calc
      (Fintype.card I : Cardinal) + Fintype.card S + Fintype.card J ≤
          Algebra.trdeg k M + Fintype.card J := add_le_add (by simpa using hlower) le_rfl
      _ = Algebra.trdeg k K + (Algebra.trdeg K M + Fintype.card J) := by
        rw [← htower, add_assoc]
      _ ≤ (Fintype.card T : Cardinal) + Fintype.card I := add_le_add htK htM
  have hn : Fintype.card I + Fintype.card S + Fintype.card J ≤
      Fintype.card T + Fintype.card I := by exact_mod_cast hfinal
  omega

/-- A tower version matching the independent-copy construction: coefficients are independent
  over the ground field and selected geometric coordinates are independent over the entire
  original coefficient-and-root field. -/
theorem card_constraints_add_independent_le_coordinates_of_tower
    {k K L I J T S : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [Fintype I] [Fintype J] [Fintype T] [Fintype S]
    (x : I → K) (y : T → L) (selected : S → T)
    (hx : AlgebraicIndependent k x) (hy : AlgebraicIndependent K (y ∘ selected))
    (r : J → I →₀ adjoin k (Set.range y))
    (hr : LinearIndependent (adjoin k (Set.range y)) r)
    (heq : ∀ j, Finsupp.linearCombination (adjoin k (Set.range y))
      (algebraMap K L ∘ x) (r j) = 0) :
    Fintype.card S + Fintype.card J ≤ Fintype.card T := by
  apply card_constraints_add_independent_le_coordinates (algebraMap K L ∘ x) y selected
    ?_ r hr heq
  have h := (hx.sumElim_comp hy).comp (Equiv.sumComm I S) (Equiv.sumComm I S).injective
  convert h using 1
  ext i
  cases i <;> rfl

end Erdos571.CoordinateDeficit
