import Submission.Proof.SecantField
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Coordinate-field dimensions on normalized polar sections

A nonzero coordinate minor of a `K`-plane, chosen to include the normalization
coordinate, gives affine parameters for its scalar extension to `A`. A nonnull
quadratic form on the plane gives a nonzero polynomial on this *same* affine
slice. Thus a normalized null point loses two parameters, including at singular
points of the quadric. No finiteness assumption on `A / K` is used.
-/

namespace Erdos1083.SecantPolar

open Module LinearMap MvPolynomial
open SecantField

noncomputable section

variable {K A N I : Type*} [Field K] [Field A] [Algebra K A]

section Parameters

private def generators (K : Type*) [Field K] [Algebra K A] (c : I → A) : I → coordinateField K c :=
  fun i => ⟨c i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩

private theorem generators_algebraic (c : I → A) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (generators K c))) (coordinateField K c) := by
  have h : IntermediateField.adjoin K (Set.range (generators K c)) = ⊤ := by
    apply IntermediateField.lift_injective (coordinateField K c)
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top, h, Algebra.isAlgebraic_iff_isIntegral]
  exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective



theorem trdeg_coordinateField_le_card [Fintype I] (c : I → A) :
    Algebra.trdeg K (coordinateField K c) ≤ (Fintype.card I : Cardinal) := by
  classical
  let y := generators K c
  let := Fintype.ofFinite (Set.range y)
  have := generators_algebraic (K := K) c
  calc
    _ ≤ Cardinal.mk (Set.range y) := Algebra.IsAlgebraic.trdeg_le_cardinalMk K _
    _ = _ := Cardinal.mk_fintype _
    _ ≤ _ := Nat.cast_le.mpr (Fintype.card_range_le y)


theorem coordinateDim_le_card [Fintype I] (c : I → A) : coordinateDim K c ≤ Fintype.card I := by
  simpa using Cardinal.toNat_le_toNat (trdeg_coordinateField_le_card (K := K) c) (by simp)



theorem coordinateDim_lt_card_of_relation [Fintype I] (c : I → A) (P : MvPolynomial I K)
    (hP : P ≠ 0) (hc : aeval c P = 0) : coordinateDim K c < Fintype.card I := by
  by_contra! h
  have := generators_algebraic (K := K) c
  have hfin := (trdeg_coordinateField_le_card (K := K) c).trans_lt Cardinal.natCast_lt_aleph0
  have hle : (Fintype.card I : Cardinal) ≤ Algebra.trdeg K (coordinateField K c) := by
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hfin]
    exact Nat.cast_le.mpr h
  have ht : IsTranscendenceBasis K (generators K c) := by
    apply Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite
    rw [Cardinal.mk_fintype, Cardinal.lift_natCast]
    exact (Cardinal.lift_natCast _).symm.le.trans (Cardinal.lift_le.mpr hle)
  have hi := ((coordinateField K c).val.algebraicIndependent_iff
    (x := generators K c) (coordinateField K c).val.injective).mpr ht.1
  exact hP (hi.eq_zero_of_aeval_eq_zero P hc)


theorem coordinateDim_le_of_mem [Fintype I] {x : N → A} {c : I → A}
    (h : ∀ n, x n ∈ coordinateField K c) : coordinateDim K x ≤ coordinateDim K c := by
  have hsub : coordinateField K x ≤ coordinateField K c :=
    IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr h)
  let f := IntermediateField.inclusion hsub
  exact Cardinal.toNat_le_toNat (trdeg_le_of_injective f f.injective)
    ((trdeg_coordinateField_le_card (K := K) c).trans_lt Cardinal.natCast_lt_aleph0)


def chartPolynomial [Fintype I] (b : I → N → K) (p : I) (n : N) :
    MvPolynomial {i : I // i ≠ p} K := by
  classical
  exact ∑ i, (if h : i = p then 1 else X ⟨i, h⟩) * C (b i n)


theorem aeval_chartPolynomial [Fintype I] (b : I → N → K) (p : I) (c : I → A)
    (hp : c p = 1) (n : N) :
    aeval (fun i : {i : I // i ≠ p} => c i) (chartPolynomial b p n) =
      ∑ i, c i * algebraMap K A (b i n) := by
  classical
  rw [chartPolynomial, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = p <;> simp [h, hp]

private theorem chart_coords_mem [Fintype I] {b : I → N → K} {p : I} {c : I → A}
    {x : N → A} (hp : c p = 1) (hx : ∀ n, x n = ∑ i, c i * algebraMap K A (b i n)) (n : N) :
    x n ∈ coordinateField K (fun i : {i : I // i ≠ p} => c i) := by
  let d := fun i : {i : I // i ≠ p} => c i
  rw [hx, ← aeval_chartPolynomial b p c hp]
  apply IntermediateField.algebra_adjoin_le_adjoin K (Set.range d)
  rw [← aeval_range]
  exact ⟨_, rfl⟩

private theorem chart_parameter_bound [Fintype I] {b : I → N → K} {p : I} {c : I → A}
    {x : N → A} (hp : c p = 1) (hx : ∀ n, x n = ∑ i, c i * algebraMap K A (b i n)) :
    coordinateDim K x ≤ coordinateDim K (fun i : {i : I // i ≠ p} => c i) := by
  classical
  exact coordinateDim_le_of_mem (chart_coords_mem hp hx)



theorem coordinateDim_add_one_le_of_chart [Fintype I] {b : I → N → K} {p : I} {c : I → A}
    {x : N → A} (hp : c p = 1) (hx : ∀ n, x n = ∑ i, c i * algebraMap K A (b i n)) :
    coordinateDim K x + 1 ≤ Fintype.card I := by
  classical
  have h := (chart_parameter_bound hp hx).trans (coordinateDim_le_card _)
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h
  have := Fintype.card_pos_iff.mpr ⟨p⟩
  omega



theorem coordinateDim_add_two_le_of_chart [Fintype I] {b : I → N → K} {p : I} {c : I → A}
    {x : N → A} (hp : c p = 1) (hx : ∀ n, x n = ∑ i, c i * algebraMap K A (b i n))
    (P : MvPolynomial N K) (hnull : aeval x P = 0)
    (hnon : ∃ u : I → K, u p = 1 ∧ aeval (fun n => ∑ i, u i * b i n) P ≠ 0) :
    coordinateDim K x + 2 ≤ Fintype.card I := by
  classical
  let Q := bind₁ (chartPolynomial b p) P
  let d := fun i : {i : I // i ≠ p} => c i
  have hQ : aeval d Q = 0 := by
    simpa only [d, Q, aeval_bind₁, aeval_chartPolynomial b p c hp, ← hx] using hnull
  have hne : Q ≠ 0 := by
    obtain ⟨u, hu, hn⟩ := hnon
    intro h0
    have hval := congrArg (aeval (R := K) (fun i : {i : I // i ≠ p} => u i)) h0
    exact hn (by simpa only [Q, aeval_bind₁, aeval_chartPolynomial b p u hu,
      Algebra.algebraMap_self_apply, map_zero] using hval)
  have h := (chart_parameter_bound hp hx).trans_lt (coordinateDim_lt_card_of_relation d Q hne hQ)
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h
  omega

end Parameters

section Slice

variable {V : Type*} [AddCommGroup V] [Module K V]




theorem exists_normalized_nonnull [CharZero K] (B : LinearMap.BilinForm K V) (ℓ : V →ₗ[K] K)
    (hℓ : ℓ ≠ 0) (hB : ∃ w, B w w ≠ 0) : ∃ v, ℓ v = 1 ∧ B v v ≠ 0 := by
  obtain ⟨w, hw⟩ := hB
  by_cases h : ℓ w = 0
  · obtain ⟨z, hz⟩ : ∃ z, ℓ z ≠ 0 := by
      by_contra! hh
      exact hℓ (LinearMap.ext hh)
    let u := (ℓ z)⁻¹ • z
    have hu : ℓ u = 1 := by simp [u, hz]
    by_contra! hall
    have h₀ := hall u hu
    have hplus := hall (u + w) (by simp [hu, h])
    have hminus := hall (u - w) (by simp [hu, h])
    simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, h₀] at hplus hminus
    apply hw
    exact (mul_eq_zero.mp (show 2 * B w w = 0 by linear_combination hplus + hminus)).resolve_left
      (by norm_num)
  · exact ⟨(ℓ w)⁻¹ • w, by simp [h], by simp [h, hw]⟩

end Slice

section Plane


abbrev extendVec (A : Type*) [Field A] [Algebra K A] (v : N → K) : N → A := algebraMap K A ∘ v



def scalarExtension (A : Type*) [Field A] [Algebra K A] (F : Submodule K (N → K)) :
    Submodule A (N → A) := Submodule.span A (Set.range fun v : F => extendVec A v.val)

theorem extendVec_mem (A : Type*) [Field A] [Algebra K A] (F : Submodule K (N → K)) (v : F) :
    extendVec A v.val ∈ scalarExtension A F := Submodule.subset_span ⟨v, rfl⟩


theorem sum_mem_scalarExtension [Fintype I] {F : Submodule K (N → K)} (v : I → F) (c : I → A) :
    (∑ i, c i • extendVec A (v i).val) ∈ scalarExtension A F :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (extendVec_mem A F (v i))


theorem mem_scalarExtension_of_coords [Fintype I] {F : Submodule K (N → K)} (b : I → F)
    (c : I → A) {x : N → A} (hx : ∀ n, x n = ∑ i, c i * algebraMap K A ((b i).val n)) :
    x ∈ scalarExtension A F := by
  have h : x = ∑ i, c i • extendVec A (b i).val := by
    ext n
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extendVec, Function.comp_apply] using hx n
  exact h ▸ sum_mem_scalarExtension b c


theorem scalarExtension_span (A : Type*) [Field A] [Algebra K A] (z : I → N → K) :
    scalarExtension A (Submodule.span K (Set.range z)) =
      Submodule.span A (Set.range fun i => extendVec A (z i)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨⟨w, hw⟩, rfl⟩
    change extendVec A w ∈ _
    induction hw using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact Submodule.subset_span ⟨i, rfl⟩
    | zero =>
      have h : extendVec A (0 : N → K) = 0 := funext fun _ => map_zero _
      rw [h]; exact Submodule.zero_mem _
    | add u v _ _ hu hv =>
      have h : extendVec A (u + v) = extendVec A u + extendVec A v := funext fun i => map_add _ _ _
      rw [h]; exact Submodule.add_mem _ hu hv
    | smul c u _ hu =>
      have h : extendVec A (c • u) = algebraMap K A c • extendVec A u := funext fun i => map_mul _ _ _
      rw [h]; exact Submodule.smul_mem _ _ hu
  · rintro _ ⟨i, rfl⟩
    exact extendVec_mem A (Submodule.span K (Set.range z)) ⟨z i, Submodule.subset_span ⟨i, rfl⟩⟩

private theorem basis_sum_coord [Fintype I] {F : Submodule K (N → K)} (b : Basis I K F)
    (v : F) (n : N) : ∑ i, b.repr v i * (b i).val n = v.val n := by
  let e : F →ₗ[K] K := (LinearMap.proj n).comp F.subtype
  simpa only [map_sum, map_smul, smul_eq_mul, e, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply] using congrArg e (b.sum_repr v)


theorem scalarExtension_eq_span_basis [Fintype I] (A : Type*) [Field A] [Algebra K A]
    {F : Submodule K (N → K)} (b : Basis I K F) :
    scalarExtension A F = Submodule.span A (Set.range fun i => extendVec A (b i).val) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨v, rfl⟩
    have h : (∑ i, algebraMap K A (b.repr v i) • extendVec A (b i).val) = extendVec A v.val := by
      ext n
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extendVec, Function.comp_apply,
        map_sum, map_mul] using congrArg (algebraMap K A) (basis_sum_coord b v n)
    change extendVec A v.val ∈ _
    rw [← h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact extendVec_mem A F (b i)



structure MinorChart (F : Submodule K (N → K)) where
  rows : Finset N
  basis : Basis rows K F
  repr_eq : ∀ (v : F) (i : rows), basis.repr v i = v.val i









variable [Fintype N]


theorem exists_minorChart (F : Submodule K (N → K)) (t : N) (ht : ∃ v : F, v.val t ≠ 0) :
    ∃ C : MinorChart F, t ∈ C.rows := by
  classical
  let e (i : N) : Dual K F := (LinearMap.proj i).comp F.subtype
  have he : LinearIndepOn K e {t} := .singleton (by
    obtain ⟨v, hv⟩ := ht
    exact fun h => hv (LinearMap.congr_fun h v))
  obtain ⟨s, _, hts, hs, hi⟩ := exists_linearIndepOn_extension he (Set.subset_univ _)
  lift s to Finset N using s.toFinite
  have htop : Submodule.span K (Set.range e) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro v hv
    obtain ⟨i, hi⟩ : ∃ i, v.val i ≠ 0 := by
      by_contra! h
      exact hv (Subtype.ext (funext h))
    exact ⟨e i, ⟨i, rfl⟩, hi⟩
  have hsp : ⊤ ≤ Submodule.span K (Set.range fun i : s => e i) := by
    calc
      ⊤ = Submodule.span K (Set.range e) := htop.symm
      _ ≤ Submodule.span K (e '' (s : Set N)) :=
        Submodule.span_le.mpr (by simpa only [Set.image_univ] using hs)
      _ = _ := congrArg (Submodule.span K) (Set.image_eq_range e (s : Set N))
  let b : Basis s K (Dual K F) := Basis.mk hi hsp
  let g := (Module.evalEquiv K F).trans b.dualBasis.equivFun
  refine ⟨⟨s, (Pi.basisFun K s).map g.symm, ?_⟩, hts (Set.mem_singleton t)⟩
  intro v i
  change (Pi.basisFun K s).repr (g v) i = _
  rw [Pi.basisFun_repr]
  change b.dualBasis.equivFun _ i = _
  rw [Basis.dualBasis_equivFun]
  change b i v = _
  rw [show b i = e i from Basis.mk_apply _ _ _]
  rfl

omit [Fintype N] in


theorem exists_ne_zero_coord_of_mem {F : Submodule K (N → K)} {x : N → A} {t : N}
    (hx : x ∈ scalarExtension A F) (ht : x t ≠ 0) : ∃ v : F, v.val t ≠ 0 := by
  by_contra! h
  have hle : scalarExtension A F ≤ (LinearMap.proj t : (N → A) →ₗ[A] A).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change algebraMap K A (v.val t) = 0
    rw [h, map_zero]
  exact ht (hle hx)

omit [Fintype N] in

theorem MinorChart.reconstruct {F : Submodule K (N → K)} (C : MinorChart F) {x : N → A}
    (hx : x ∈ scalarExtension A F) (n : N) :
    x n = ∑ i : C.rows, x i * algebraMap K A ((C.basis i).val n) := by
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨v, rfl⟩ := hy
    simpa only [extendVec, Function.comp_apply, map_sum, map_mul, C.repr_eq] using
      congrArg (algebraMap K A) (basis_sum_coord C.basis v n).symm
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hx, ← hy]
  | smul a x _ hx => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← hx]

omit [Fintype N] in


theorem MinorChart.coordinateField_eq_free {F : Submodule K (N → K)} (C : MinorChart F)
    {x : N → A} (hx : x ∈ scalarExtension A F) (p : C.rows) (hp : x p = 1) :
    coordinateField K x = coordinateField K (fun i : {i : C.rows // i ≠ p} => x i.val.val) := by
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr <;> apply Set.range_subset_iff.mpr
  · exact chart_coords_mem (c := fun i : C.rows => x i) (p := p) hp (C.reconstruct hx)
  · exact fun i => IntermediateField.subset_adjoin K _ ⟨i.val.val, rfl⟩


theorem finrank_scalarExtension (A : Type*) [Field A] [Algebra K A] (F : Submodule K (N → K)) :
    finrank A (scalarExtension A F) = finrank K F := by
  let b := Module.finBasis K F
  have hli := b.linearIndependent.map' F.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  rw [scalarExtension_eq_span_basis A b, finrank_span_eq_card, Fintype.card_fin]
  exact linearIndependent_algebraMap_comp_iff.mpr hli


theorem coordinateDim_add_one_le_finrank {F : Submodule K (N → K)} {x : N → A} {t : N}
    (hx : x ∈ scalarExtension A F) (ht : x t = 1) : coordinateDim K x + 1 ≤ finrank K F := by
  obtain ⟨C, hC⟩ := exists_minorChart F t (exists_ne_zero_coord_of_mem hx (ht ▸ one_ne_zero))
  rw [finrank_eq_card_basis C.basis]
  exact coordinateDim_add_one_le_of_chart (b := fun i => (C.basis i).val) (p := ⟨t, hC⟩)
    (c := fun i => x i) ht (C.reconstruct hx)

end Plane

section Forms

variable [Fintype N]


def extendForm (A : Type*) [Field A] [Algebra K A] (B : LinearMap.BilinForm K (N → K)) :
    LinearMap.BilinForm A (N → A) := by
  classical
  exact ((LinearMap.BilinForm.toMatrix' B).map (algebraMap K A)).toBilin'



@[simp] theorem extendForm_tower (L : Type*) [Field L] [Algebra K L] [Algebra L A]
    [IsScalarTower K L A] (B : LinearMap.BilinForm K (N → K)) :
    extendForm A (extendForm L B) = extendForm A B := by
  classical
  simp only [extendForm, LinearMap.BilinForm.toMatrix'_toBilin']
  apply congrArg Matrix.toBilin'
  ext i j
  exact (IsScalarTower.algebraMap_apply K L A _).symm

@[simp] theorem extendForm_extendVec (B : LinearMap.BilinForm K (N → K)) (u v : N → K) :
    extendForm A B (extendVec A u) (extendVec A v) = algebraMap K A (B u v) := by
  classical
  have he := Matrix.toBilin'_toMatrix' B
  conv_rhs => rw [← he]
  simp only [extendForm, Matrix.toBilin'_apply, extendVec, Function.comp_apply, map_sum,
    map_mul, Matrix.map_apply]

theorem extendForm_nondegenerate (A : Type*) [Field A] [Algebra K A] {B : LinearMap.BilinForm K (N → K)}
    (hB : B.Nondegenerate) : (extendForm A B).Nondegenerate := by
  classical
  rw [extendForm, LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, ne_eq, map_eq_zero]
  exact Matrix.nondegenerate_iff_det_ne_zero.mp (LinearMap.BilinForm.nondegenerate_toMatrix'_iff.mpr hB)

theorem extendForm_isSymm (A : Type*) [Field A] [Algebra K A] {B : LinearMap.BilinForm K (N → K)}
    (hB : B.IsSymm) : (extendForm A B).IsSymm := by
  classical
  exact Matrix.isSymm_toBilin'_iff_isSymm.mpr ((LinearMap.BilinForm.isSymm_toMatrix'_iff_isSymm.mpr hB).map _)


def quadraticPolynomial (B : LinearMap.BilinForm K (N → K)) : MvPolynomial N K := by
  classical
  exact ∑ i, ∑ j, X i * C (LinearMap.BilinForm.toMatrix' B i j) * X j

@[simp] theorem aeval_quadraticPolynomial (B : LinearMap.BilinForm K (N → K)) (x : N → A) :
    aeval x (quadraticPolynomial B) = extendForm A B x x := by
  classical
  simp only [quadraticPolynomial, extendForm, Matrix.toBilin'_apply, map_sum, map_mul,
    aeval_X, aeval_C, Matrix.map_apply]

@[simp] theorem aeval_quadraticPolynomial_self (B : LinearMap.BilinForm K (N → K)) (v : N → K) :
    aeval v (quadraticPolynomial B) = B v v := by
  simpa only [extendVec, Algebra.algebraMap_self, RingHom.id_apply, Function.comp_def,
    aeval_quadraticPolynomial] using extendForm_extendVec (A := K) B v v




theorem coordinateDim_add_two_le_finrank [CharZero K] (B : LinearMap.BilinForm K (N → K))
    {F : Submodule K (N → K)} {x : N → A} {t : N} (hx : x ∈ scalarExtension A F) (ht : x t = 1)
    (hnon : ∃ v : F, B v.val v.val ≠ 0) (hnull : extendForm A B x x = 0) :
    coordinateDim K x + 2 ≤ finrank K F := by
  have he := exists_ne_zero_coord_of_mem hx (ht ▸ one_ne_zero)
  obtain ⟨C, hC⟩ := exists_minorChart F t he
  let ℓ : F →ₗ[K] K := (LinearMap.proj t).comp F.subtype
  have hℓ : ℓ ≠ 0 := by
    obtain ⟨z, hz⟩ := he
    exact fun h => hz (LinearMap.congr_fun h z)
  obtain ⟨w, hw, hwB⟩ := exists_normalized_nonnull (B.restrict F) ℓ hℓ hnon
  rw [finrank_eq_card_basis C.basis]
  apply coordinateDim_add_two_le_of_chart (b := fun i => (C.basis i).val) (p := ⟨t, hC⟩)
    (c := fun i => x i) ht (C.reconstruct hx) (quadraticPolynomial B)
    ((aeval_quadraticPolynomial B x).trans hnull)
  refine ⟨fun i => C.basis.repr w i, (C.repr_eq w _).trans hw, ?_⟩
  have hsum := funext (basis_sum_coord C.basis w)
  rw [hsum, aeval_quadraticPolynomial_self]
  exact hwB















end Forms

section Annihilators

variable {E : Type*} [AddCommGroup E] [Module K E]



theorem exists_nonnull_iff_not_le_orthogonal [CharZero K] (B : LinearMap.BilinForm K E)
    (hs : B.IsSymm) (F : Submodule K E) :
    (∃ v : F, B v.val v.val ≠ 0) ↔ ¬ F ≤ B.orthogonal F := by
  constructor
  · rintro ⟨v, hv⟩ h
    exact hv (h v.property v.val v.property)
  · intro h
    by_contra! hall
    apply h
    intro v hv u hu
    have hplus : B (u + v) (u + v) = 0 := hall ⟨_, F.add_mem hu hv⟩
    have huu : B u u = 0 := hall ⟨u, hu⟩
    have hvv : B v v = 0 := hall ⟨v, hv⟩
    simp only [map_add, LinearMap.add_apply, huu, hvv, ← hs.eq u v] at hplus
    exact (mul_eq_zero.mp (show 2 * B u v = 0 by linear_combination hplus)).resolve_left
      (by norm_num)














variable [FiniteDimensional K E] [Fintype I]















end Annihilators

section Polar

variable [Fintype N]



theorem mem_orthogonal_scalarExtension_iff (B : LinearMap.BilinForm K (N → K))
    {S : Submodule K (N → K)} {x : N → A} :
    x ∈ (extendForm A B).orthogonal (scalarExtension A S) ↔
      ∀ z : S, extendForm A B (extendVec A z.val) x = 0 := by
  constructor
  · intro hx z
    exact hx _ (extendVec_mem A S z)
  · intro hz y hy
    have hl : scalarExtension A S ≤ ((extendForm A B).flip x).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z, rfl⟩
      exact hz z
    exact hl hy



theorem exists_nonnull_scalarExtension_iff [CharZero K] (B : LinearMap.BilinForm K (N → K))
    (hs : B.IsSymm) (F : Submodule K (N → K)) :
    (∃ v : scalarExtension A F, extendForm A B v.val v.val ≠ 0) ↔ ∃ v : F, B v.val v.val ≠ 0 := by
  constructor
  · rintro ⟨v, hv⟩
    by_contra hn
    have htot : F ≤ B.orthogonal F := not_not.mp fun h =>
      hn ((exists_nonnull_iff_not_le_orthogonal B hs F).mpr h)
    have hl : scalarExtension A F ≤ (extendForm A B).orthogonal (scalarExtension A F) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u, rfl⟩
      apply (mem_orthogonal_scalarExtension_iff B).mpr
      intro w
      rw [extendForm_extendVec, htot u.property w.val w.property, map_zero]
    exact hv (hl v.property v.val v.property)
  · rintro ⟨v, hv⟩
    refine ⟨⟨extendVec A v.val, extendVec_mem A F v⟩, ?_⟩
    simpa only [extendForm_extendVec, ne_eq, map_eq_zero] using hv


theorem scalarExtension_orthogonal (A : Type*) [Field A] [Algebra K A]
    (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate) (S : Submodule K (N → K)) :
    scalarExtension A (B.orthogonal S) = (extendForm A B).orthogonal (scalarExtension A S) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    apply (mem_orthogonal_scalarExtension_iff B).mpr
    intro w
    rw [extendForm_extendVec, v.property w.val w.property, map_zero]
  · rw [finrank_scalarExtension, B.finrank_orthogonal hB,
      (extendForm A B).finrank_orthogonal (extendForm_nondegenerate A hB), finrank_scalarExtension,
      finrank_pi, finrank_pi]



theorem mem_scalarExtension_orthogonal_span_iff (B : LinearMap.BilinForm K (N → K))
    (hB : B.Nondegenerate) (z : I → N → K) {x : N → A} :
    x ∈ scalarExtension A (B.orthogonal (Submodule.span K (Set.range z))) ↔
      ∀ i, extendForm A B (extendVec A (z i)) x = 0 := by
  rw [scalarExtension_orthogonal A B hB, mem_orthogonal_scalarExtension_iff]
  constructor
  · intro h i
    exact h ⟨_, Submodule.subset_span ⟨i, rfl⟩⟩
  · intro h v
    let f := (((extendForm A B).flip x).restrictScalars K).comp (Pi.algebraMap N K A)
    have hle : Submodule.span K (Set.range z) ≤ f.ker :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
    exact hle v.property






















end Polar

end
end Erdos1083.SecantPolar
