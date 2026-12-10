import Submission.Proof.StratKaehler

/-! # Coordinate fields, differential spans and velocities

All spans and velocities are over the ambient field. Only the tuple, not the ambient
field extension, needs to be finite for the finite-dimensional results.
-/

namespace Erdos1083.SecantField

open KaehlerDifferential Module

noncomputable section

variable (K : Type*) {A N : Type*} [Field K] [Field A] [Algebra K A]


abbrev coordinateField (x : N → A) : IntermediateField K A :=
  IntermediateField.adjoin K (Set.range x)


def dSpan (x : N → A) : Submodule A Ω[A⁄K] :=
  Submodule.span A (Set.range fun i => D K A (x i))

theorem d_mem_dSpan (x : N → A) (i : N) : D K A (x i) ∈ dSpan K x :=
  Submodule.subset_span ⟨i, rfl⟩

instance finite_dSpan [Finite N] (x : N → A) : Module.Finite A (dSpan K x) :=
  Module.Finite.span_of_finite A (Set.finite_range _)



theorem derivation_mem_of_mem_coordinateField {M : Type*} [AddCommGroup M] [Module K M]
    [Module A M] [IsScalarTower K A M] {x : N → A} (δ : Derivation K A M)
    {P : Submodule A M} (h : ∀ i, δ (x i) ∈ P) {a : A} (ha : a ∈ coordinateField K x) :
    δ a ∈ P := by
  induction ha using IntermediateField.adjoin_induction with
  | mem _ ha => obtain ⟨i, rfl⟩ := ha; exact h i
  | algebraMap r => rw [δ.map_algebraMap]; exact P.zero_mem
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact P.add_mem h₁ h₂
  | inv _ _ h₁ => rw [δ.leibniz_inv]; exact P.smul_mem _ h₁
  | mul _ _ _ _ h₁ h₂ => rw [δ.leibniz]; exact P.add_mem (P.smul_mem _ h₂) (P.smul_mem _ h₁)



theorem dSpan_eq_of_isTranscendenceBasis [CharZero A] (x : N → A) {ι : Type*}
    {t : ι → coordinateField K x} (ht : IsTranscendenceBasis K t) :
    dSpan K x = dSpan K (fun i => (t i : A)) := by
  let F := coordinateField K x
  let U := dSpan K (fun i => (t i : A))
  obtain ⟨b, hb⟩ := Strat.exists_basis_differentials ht
  have hmap : ⊤ ≤ (U.restrictScalars F).comap (KaehlerDifferential.map K K F A) := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change KaehlerDifferential.map K K F A (b i) ∈ U
    rw [hb, map_D]
    exact d_mem_dSpan K _ i
  apply le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    let a : F := ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
    have ha := hmap (show D K F a ∈ ⊤ from trivial)
    change KaehlerDifferential.map K K F A (D K F a) ∈ U at ha
    rwa [map_D] at ha
  · rintro _ ⟨i, rfl⟩
    exact derivation_mem_of_mem_coordinateField K (D K A) (d_mem_dSpan K x) (t i).property


theorem rank_dSpan_eq_trdeg [CharZero A] (x : N → A) :
    Module.rank A (dSpan K x) = Algebra.trdeg K (coordinateField K x) := by
  let F := coordinateField K x
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K F
  have hi := Strat.linearIndependent_differentials (hs.1.map' F.val.injective)
  rw [dSpan_eq_of_isTranscendenceBasis K x hs]
  exact (Basis.span hi).mk_eq_rank''.symm.trans hs.cardinalMk_eq_trdeg


theorem finrank_dSpan_eq_trdeg [CharZero A] (x : N → A) :
    finrank A (dSpan K x) = (Algebra.trdeg K (coordinateField K x)).toNat :=
  congrArg Cardinal.toNat (rank_dSpan_eq_trdeg K x)


def velocity (x : N → A) : Derivation K A A →ₗ[A] (N → A) where
  toFun δ i := δ (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem velocity_apply (x : N → A) (δ : Derivation K A A) (i : N) :
    velocity K x δ i = δ (x i) := rfl


def vSpan (x : N → A) : Submodule A (N → A) := (velocity K x).range

theorem mem_vSpan_iff (x : N → A) (v : N → A) :
    v ∈ vSpan K x ↔ ∃ δ : Derivation K A A, ∀ i, δ (x i) = v i :=
  ⟨fun ⟨δ, h⟩ => ⟨δ, congrFun h⟩, fun ⟨δ, h⟩ => ⟨δ, funext h⟩⟩


def evalDualDSpan (x : N → A) : Dual A (dSpan K x) →ₗ[A] (N → A) where
  toFun f i := f ⟨_, d_mem_dSpan K x i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalDualDSpan_injective (x : N → A) : Function.Injective (evalDualDSpan K x) := by
  intro f g h
  apply LinearMap.ext_on ((Submodule.span_range_subtype_eq_top_iff _ (d_mem_dSpan K x)).mpr rfl)
  rintro _ ⟨i, rfl⟩
  exact congrFun h i

theorem range_evalDualDSpan (x : N → A) : (evalDualDSpan K x).range = vSpan K x := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := Subspace.dualRestrict_surjective (W := dSpan K x) f
    refine ⟨g.compDer (D K A), funext fun i => ?_⟩
    exact LinearMap.congr_fun hg ⟨_, d_mem_dSpan K x i⟩
  · rintro _ ⟨δ, rfl⟩
    refine ⟨(dSpan K x).dualRestrict δ.liftKaehlerDifferential, funext fun i => ?_⟩
    exact δ.liftKaehlerDifferential_comp_D _


def dualDSpanEquivVSpan (x : N → A) : Dual A (dSpan K x) ≃ₗ[A] vSpan K x :=
  (LinearEquiv.ofInjective _ (evalDualDSpan_injective K x)).trans
    (LinearEquiv.ofEq _ _ (range_evalDualDSpan K x))

instance finite_vSpan [Finite N] (x : N → A) : Module.Finite A (vSpan K x) :=
  Module.Finite.equiv (dualDSpanEquivVSpan K x)

theorem finrank_vSpan_eq_dSpan (x : N → A) : finrank A (vSpan K x) = finrank A (dSpan K x) :=
  (dualDSpanEquivVSpan K x).finrank_eq.symm.trans Subspace.dual_finrank_eq



theorem finrank_vSpan_eq_trdeg [CharZero A] (x : N → A) :
    finrank A (vSpan K x) = (Algebra.trdeg K (coordinateField K x)).toNat :=
  (finrank_vSpan_eq_dSpan K x).trans (finrank_dSpan_eq_trdeg K x)

section Relative

variable {J : Type*}


def relativeVSpan (x : N → A) (y : J → A) : Submodule A (N → A) :=
  ((velocity K x).domRestrict (velocity K y).ker).range

theorem mem_relativeVSpan_iff (x : N → A) (y : J → A) (v : N → A) :
    v ∈ relativeVSpan K x y ↔
      ∃ δ : Derivation K A A, (∀ i, δ (x i) = v i) ∧ (∀ j, δ (y j) = 0) := by
  constructor
  · rintro ⟨δ, rfl⟩
    exact ⟨δ, fun _ => rfl, congrFun (LinearMap.mem_ker.mp δ.property)⟩
  · rintro ⟨δ, hx, hy⟩
    exact ⟨⟨δ, LinearMap.mem_ker.mpr (funext hy)⟩, funext hx⟩



theorem relativeVSpan_eq_vSpan (x : N → A) (y : J → A) :
    relativeVSpan K x y = vSpan (coordinateField K y) x := by
  ext v
  rw [mem_relativeVSpan_iff, mem_vSpan_iff]
  constructor
  · rintro ⟨δ, hx, hy⟩
    have hF (r : coordinateField K y) : δ (r : A) = 0 :=
      (Submodule.mem_bot A).mp (derivation_mem_of_mem_coordinateField K δ
        (fun j => (Submodule.mem_bot A).mpr (hy j)) r.property)
    let δ' : Derivation (coordinateField K y) A A :=
      { toFun := δ
        map_add' := map_add δ
        map_smul' := fun r a => by
          change δ ((r : A) * a) = (r : A) * δ a
          rw [δ.leibniz, hF, smul_zero, add_zero, smul_eq_mul]
        map_one_eq_zero' := δ.map_one_eq_zero
        leibniz' := δ.leibniz }
    exact ⟨δ', hx⟩
  · rintro ⟨δ, hx⟩
    refine ⟨δ.restrictScalars K, hx, fun j => ?_⟩
    let a : coordinateField K y := ⟨y j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
    exact δ.map_algebraMap a



theorem finrank_relativeVSpan_eq_trdeg [CharZero A] (x : N → A) (y : J → A) :
    finrank A (relativeVSpan K x y) =
      (Algebra.trdeg (coordinateField K y) (coordinateField (coordinateField K y) x)).toNat := by
  rw [relativeVSpan_eq_vSpan, finrank_vSpan_eq_trdeg]

end Relative


abbrev coordinateDim (x : N → A) : ℕ := (Algebra.trdeg K (coordinateField K x)).toNat

section Sites

variable {ι : Type*} {B : ι → Type*}


def blockVelocityMap (x : (i : ι) → B i → A) :
    vSpan K (Sigma.uncurry x) →ₗ[A] ((i : ι) → vSpan K (x i)) where
  toFun w i := ⟨fun j => w.val ⟨i, j⟩, by
    obtain ⟨δ, hδ⟩ := (mem_vSpan_iff K _ _).mp w.property
    exact (mem_vSpan_iff K _ _).mpr ⟨δ, fun j => hδ ⟨i, j⟩⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem blockVelocityMap_injective (x : (i : ι) → B i → A) :
    Function.Injective (blockVelocityMap K x) := by
  intro w z h
  apply Subtype.ext
  funext p
  exact congrFun (congrArg Subtype.val (congrFun h p.1)) p.2



theorem exists_joint_derivation [Fintype ι] [∀ i, Finite (B i)] [CharZero A]
    (x : (i : ι) → B i → A)
    (h : coordinateDim K (Sigma.uncurry x) = ∑ i, coordinateDim K (x i))
    (v : (i : ι) → vSpan K (x i)) :
    ∃ δ : Derivation K A A, ∀ i j, δ (x i j) = (v i : B i → A) j := by
  have hd : finrank A (vSpan K (Sigma.uncurry x)) = finrank A ((i : ι) → vSpan K (x i)) := by
    simpa only [finrank_pi_fintype, finrank_vSpan_eq_trdeg] using h
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
    (blockVelocityMap_injective K x) v
  obtain ⟨δ, hδ⟩ := (mem_vSpan_iff K _ _).mp w.property
  exact ⟨δ, fun i j => (hδ ⟨i, j⟩).trans (congrFun (congrArg Subtype.val (congrFun hw i)) j)⟩



theorem exists_oneSite_derivation [Fintype ι] [∀ i, Finite (B i)] [CharZero A]
    (x : (i : ι) → B i → A)
    (h : coordinateDim K (Sigma.uncurry x) = ∑ i, coordinateDim K (x i))
    (i : ι) {v : B i → A} (hv : v ∈ vSpan K (x i)) :
    ∃ δ : Derivation K A A, (∀ j, δ (x i j) = v j) ∧
      (∀ k, k ≠ i → ∀ j, δ (x k j) = 0) := by
  classical
  obtain ⟨δ, hδ⟩ := exists_joint_derivation K x h (Pi.single i (⟨v, hv⟩ : vSpan K (x i)))
  refine ⟨δ, fun j => ?_, fun k hk j => ?_⟩
  · simpa only [Pi.single_eq_same] using hδ i j
  · simpa only [Pi.single_eq_of_ne hk, Submodule.coe_zero, Pi.zero_apply] using hδ k j

end Sites

end
end Erdos1083.SecantField
