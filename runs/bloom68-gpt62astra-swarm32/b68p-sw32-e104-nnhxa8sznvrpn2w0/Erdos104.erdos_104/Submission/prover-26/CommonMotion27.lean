import Submission.GenericSlicePivot27
import Submission.SliceBaseChange27

/-! # Common complex motion attached to a real coordinate field

From a single finitely generated field of real positions and one transcendental
coordinate, change constants to put the entire original field in a common
one-variable function field.  Both split coordinates admit conjugation, and
transcendence over the old rational constants implies transcendence over the
new algebraically closed constants. The ambient real field may be non-Archimedean.
-/

noncomputable section
namespace Erdos104.CommonMotion27
open IntermediateField Polynomial GenericSlice27 SliceBaseChange27

universe u v

/-- Slicing data over a field of actual real positions. The semilinear action
need not be involutive on the entire curve, only its two stated actions matter. -/
structure Motion (F : Type u) [Field F] [CharZero F] where
  k : Type v
  K : Type v
  [fieldConst : Field k]
  [fieldCurve : Field K]
  [algebra : Algebra k K]
  [zeroConst : CharZero k]
  [zeroCurve : CharZero K]
  [closed : IsAlgClosed k]
  j : F →+* K
  t : K
  transc : Transcendental k t
  [finite : FiniteDimensional k⟮t⟯ K]
  move : ∀ x : F, Transcendental ℚ x → Transcendental k (j x)
  i : k
  i_sq : i^2 = -1
  s : K ≃+* K
  c : k ≃+* k
  compat : ∀ a : k, s (algebraMap k K a) = algebraMap k K (c a)
  fix : ∀ x : F, s (j x) = j x
  ci : c i = -i

attribute [instance] Motion.fieldConst Motion.fieldCurve Motion.algebra Motion.zeroConst
  Motion.zeroCurve Motion.closed Motion.finite

private theorem exists_aut_negating {E L : Type*} [Field E] [Field L] [Algebra E L] [Normal E L]
    (hE : ∀ r : E, r ^ 2 ≠ -1) {i : L} (hi : i ^ 2 = -1) : ∃ σ : L ≃ₐ[E] L, σ i = -i := by
  let p : E[X] := X ^ 2 - C (-1)
  have hirr : Irreducible p := X_pow_sub_C_irreducible_of_prime Nat.prime_two hE
  have hmon : p.Monic := monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
  have h1 : p = minpoly E i := minpoly.eq_of_irreducible_of_monic hirr (by simp [p, hi]) hmon
  have h2 : p = minpoly E (-i) := minpoly.eq_of_irreducible_of_monic hirr (by simp [p, hi]) hmon
  exact (show IsConjRoot E (-i) i from h2.symm.trans h1).exists_algEquiv

/-- No smoothness, choice of a real place, or uniform degree in a parameter is
required.  `E` can be an ultrapower; the only real-structure hypothesis used
is that `-1` is not a square. -/
theorem exists_motion {E : Type u} [Field E] [CharZero E] [Uncountable E]
    (hE : ∀ r : E, r ^ 2 ≠ -1) {F : IntermediateField ℚ E} (hF : F.FG)
    {t : E} (htF : t ∈ F) (ht : Transcendental ℚ t) : Nonempty (Motion.{u,u} F) := by
  classical
  obtain ⟨B, _, hm, hf⟩ := exists_commonCurveSlice_of_uncountable (pivotMovement E) hF htF ht
  let P := adjoin B⟮t⟯ (F : Set E)
  let G : IntermediateField B E := P.restrictScalars B
  let u : G := ⟨t, subset_adjoin B⟮t⟯ _ htF⟩
  let L := AlgebraicClosure E
  let : IsScalarTower B G E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower B G L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hu : Transcendental B u :=
    (_root_.transcendental_algebraMap_iff (algebraMap G E).injective).mp (hm t htF ht)
  have hf' : FiniteDimensional B⟮u⟯ G := finiteDimensional_parameter_inside P hf u rfl
  let k := algebraicClosure B L
  let K := curveField B G L
  let og := ofOriginal B G L
  let : IsAlgClosed k := IsAlgClosure.isAlgClosed B
  let i : k := Classical.choose (IsAlgClosed.exists_pow_nat_eq (-1 : k) zero_lt_two)
  have hi : i^2 = -1 := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (-1 : k) zero_lt_two)
  have hi' : (i : L)^2 = -1 := congrArg Subtype.val hi
  obtain ⟨σ, hσ⟩ := exists_aut_negating hE hi'
  let τ := σ.restrictScalars B
  have hfix : ∀ x : G, τ (algebraMap G L x) = algebraMap G L x := fun x ↦ σ.commutes (x : E)
  let m : F →+* G := (inclusion (E := F) (F := G.restrictScalars ℚ)
    (fun _ hx ↦ subset_adjoin B⟮t⟯ (F : Set E) hx)).toRingHom
  refine ⟨{ k := k, K := K, j := og.toRingHom.comp m, t := og u,
            transc := (transcendental_ofOriginal_iff B G L u).mpr hu,
            finite := finiteDimensional_parameter B G L u hf', move := ?_,
            i := i, i_sq := hi, s := (curveConj τ hfix).toRingEquiv,
            c := τ.algebraicClosure.toRingEquiv,
            compat := curveConj_algebraMap τ hfix, fix := ?_, ci := Subtype.ext hσ }⟩
  · intro x hx
    apply (transcendental_ofOriginal_iff B G L (m x)).mpr
    exact (transcendental_algebraMap_iff (algebraMap G E).injective).mp <|
      hm (x : E) x.2 ((transcendental_algebraMap_iff (algebraMap F E).injective).mpr hx)
  · exact fun x ↦ curveConj_ofOriginal τ hfix (m x)


/-- The version directly applicable to a real ultrapower. -/
theorem exists_motion_ordered {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    [Uncountable E] {F : IntermediateField ℚ E} (hF : F.FG) {t : E} (htF : t ∈ F)
    (ht : Transcendental ℚ t) : Nonempty (Motion.{u,u} F) :=
  exists_motion (fun r ↦ ne_of_gt (lt_of_lt_of_le (by norm_num : (-1:E)<0) (sq_nonneg r))) hF htF ht

/-- The countable rank diagram may use Mathlib's actual hyperreal field. -/
theorem exists_motion_hyperreal {F : IntermediateField ℚ Hyperreal} (hF : F.FG)
    {t : Hyperreal} (htF : t ∈ F) (ht : Transcendental ℚ t) : Nonempty (Motion.{0,0} F) := by
  let hu : Function.Injective Hyperreal.ofReal := fun _ _ h ↦ Hyperreal.coe_eq_coe.mp h
  let : Uncountable Hyperreal := hu.uncountable
  exact exists_motion_ordered hF htF ht

/-- Adapter for a seed field expressed as a *subfield* generated by finitely
many real positions (the shell formulation). It is the same subtype. -/
theorem exists_motion_subfield {F : Subfield Hyperreal} [Algebra.EssFiniteType ℚ F]
    {x : F} (hx : Transcendental ℚ x) : Nonempty (Motion.{0,0} F) := by
  let FT := F.toIntermediateField (K := ℚ) (fun q ↦ SubfieldClass.ratCast_mem F q)
  have hFT : FT.FG := IntermediateField.essFiniteType_iff.mp (inferInstance : Algebra.EssFiniteType ℚ F)
  exact exists_motion_hyperreal hFT (t := (x : Hyperreal)) x.property <|
    (transcendental_algebraMap_iff (algebraMap F Hyperreal).injective).mpr hx

namespace Motion
variable {F : Type u} [Field F] [CharZero F] (m : Motion.{u,v} F)

/-- The imaginary unit considered as a function in the curve field. -/
def I : m.K := algebraMap m.k m.K m.i

@[simp] theorem I_sq : m.I^2 = -1 := by
  rw [I, ← map_pow, m.i_sq, map_neg, map_one]

@[simp] theorem I_ne_zero : m.I ≠ 0 := by
  intro h
  have H := m.I_sq
  simp [h] at H

/-- The two scalar coordinates of the original plane in the motion. -/
def z (p : F × F) : m.K := m.j p.1 + m.I * m.j p.2
def w (p : F × F) : m.K := m.j p.1 - m.I * m.j p.2

@[simp] theorem conj_I : m.s m.I = -m.I := by rw [I, m.compat, m.ci, map_neg]
@[simp] theorem conj_z (p : F × F) : m.s (m.z p) = m.w p := by simp [z,w,m.fix,sub_eq_add_neg]
@[simp] theorem conj_w (p : F × F) : m.s (m.w p) = m.z p := by simp [z,w,m.fix]

/-- No accidental coincidences in either isotropic coordinate, not merely in the pair. -/
theorem z_injective : Function.Injective m.z := by
  intro p q h
  have hw : m.w p = m.w q := by simpa using congrArg m.s h
  change m.j p.1 + m.I * m.j p.2 = m.j q.1 + m.I * m.j q.2 at h
  change m.j p.1 - m.I * m.j p.2 = m.j q.1 - m.I * m.j q.2 at hw
  apply Prod.ext <;> apply m.j.injective
  · linear_combination (h + hw) / 2
  · apply mul_left_cancel₀ m.I_ne_zero
    linear_combination (h - hw) / 2

theorem w_injective : Function.Injective m.w := by
  intro p q h
  apply m.z_injective
  simpa using congrArg m.s h

/-- The ordinary squared distance is rational in the two split coordinates. -/
def D (p q : F × F) : m.K := (m.z p - m.z q)*(m.w p - m.w q)

theorem D_eq (p q : F × F) : m.D p q = m.j ((p.1-q.1)^2 + (p.2-q.2)^2) := by
  simp only [D,z,w,map_add,map_pow,map_sub]
  linear_combination -(m.j p.2-m.j q.2)^2 * m.I_sq

theorem D_unit {p q : F × F} (hu : (p.1-q.1)^2 + (p.2-q.2)^2 = 1) : m.D p q = 1 := by
  rw [m.D_eq, hu, map_one]

theorem D_transc {p q : F × F} (hd : Transcendental ℚ ((p.1-q.1)^2 + (p.2-q.2)^2)) :
    Transcendental m.k (m.D p q) := m.D_eq p q ▸ m.move _ hd

/-- Two points with a common unit witness have square lens discriminant in the common field. -/
theorem lens_square {p q o : F × F} (hp : m.D p o = 1) (hq : m.D q o = 1) :
    IsSquare (m.D p q * (m.D p q - 4)) := by
  let a := m.z p - m.z o
  let b := m.z q - m.z o
  let u := m.w p - m.w o
  let v := m.w q - m.w o
  change a*u = 1 at hp
  change b*v = 1 at hq
  have h : m.D p q = (a-b)*(u-v) := by dsimp [D,a,b,u,v]; ring
  rw [h]
  refine ⟨a*v-b*u, ?_⟩
  linear_combination (a*u+b*v-2-2*a*v-2*b*u) * (hp + hq) + (4*b*v) * hp + 4 * hq

theorem transcendental_conj_iff (x : m.K) : Transcendental m.k (m.s x) ↔ Transcendental m.k x :=
  transcendental_ringHom_iff_of_comp_eq m.c m.s m.s.injective (RingHom.ext fun x ↦ (m.compat x).symm)

theorem transcendental_z_iff_w (p : F × F) : Transcendental m.k (m.z p) ↔ Transcendental m.k (m.w p) :=
  m.conj_z p ▸ (m.transcendental_conj_iff (m.z p)).symm

/-- Transcendental and algebraic functions alike have the same parameter degree as
their conjugates. Pointwise fixation of the new constants would be false. -/
theorem finrank_conj (x : m.K) : Module.finrank m.k⟮x⟯ m.K = Module.finrank m.k⟮m.s x⟯ m.K := by
  have hr : (m.s.toRingHom : m.K → m.K) '' Set.range (algebraMap m.k m.K) =
      Set.range (algebraMap m.k m.K) := by
    rw [← Set.range_comp, ← m.c.surjective.range_comp (algebraMap m.k m.K)]
    exact congrArg Set.range (funext m.compat)
  have hx : m.k⟮x⟯.toSubfield.map m.s.toRingHom = m.k⟮m.s x⟯.toSubfield := by
    rw [adjoin_toSubfield, adjoin_toSubfield, RingHom.map_field_closure,
      Set.image_union, hr, Set.image_singleton]
    rfl
  have htop : (⊤ : Subfield m.K).map m.s.toRingHom = ⊤ := by
    refine top_unique fun y _ ↦ ?_
    exact ⟨m.s.symm y, trivial, m.s.apply_symm_apply y⟩
  have h := Subfield.relfinrank_map_map m.k⟮x⟯.toSubfield ⊤ m.s.toRingHom
  rw [hx, htop, Subfield.relfinrank_top_right, Subfield.relfinrank_top_right] at h
  exact h.symm

theorem split_degrees (p : F × F) : Module.finrank m.k⟮m.z p⟯ m.K =
    Module.finrank m.k⟮m.w p⟯ m.K := m.conj_z p ▸ m.finrank_conj _

end Motion
end Erdos104.CommonMotion27
