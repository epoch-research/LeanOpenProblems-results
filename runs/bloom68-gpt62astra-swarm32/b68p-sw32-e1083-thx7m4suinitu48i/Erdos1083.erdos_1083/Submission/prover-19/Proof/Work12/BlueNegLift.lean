import Submission.Proof.Work12.SplitPacking
import Mathlib.LinearAlgebra.QuadraticForm.Prod

/-! # Two tags per blue null in the compressed negative case

Adding a positive real axis turns signature `(P,P+1)` into `(P+1,P+1)`.
A maximal null through the embedded blue space `S` maps isomorphically onto
`S.dualAnnihilator` by `(a,v) ↦ associated Q v`. This gives one null lift of
each incident red space, fixed across *all* its blue incidences.
-/

namespace Erdos1083.BlueNegLift

open Module (finrank)
open QuadraticMap PolarClaims5
open QuadricCore (TotallyNull)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Adjoin one positive square in the first coordinate. -/
noncomputable def extended (Q : QuadraticForm ℝ V) : QuadraticForm ℝ (ℝ × V) :=
  (sq : QuadraticForm ℝ ℝ).prod Q

@[simp] theorem extended_apply (Q : QuadraticForm ℝ V) (x : ℝ × V) :
    extended Q x = x.1 * x.1 + Q x.2 := rfl

@[simp] theorem associated_extended (Q : QuadraticForm ℝ V) (x y : ℝ × V) :
    associated (extended Q) x y = x.1 * y.1 + associated Q x.2 y.2 := by
  rw [extended, associated_prod, associated_sq]
  rfl

private theorem le_sigPos_of_embedding {A W : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : QuadraticForm ℝ W) (f : A →ₗ[ℝ] W) (hf : Function.Injective f)
    (h : (F.comp f).PosDef) : finrank ℝ A ≤ sigPos F := by
  rw [← LinearMap.finrank_range_of_inj hf]
  apply le_sigPos_of_posDef
  rintro ⟨_, a, rfl⟩ ha
  apply h a
  rintro rfl
  exact ha (Subtype.ext f.map_zero)

variable [FiniteDimensional ℝ V]

/-- The new positive and negative indices exhaust the extended space. -/
theorem extended_signature {P : ℕ} (Q : QuadraticForm ℝ V) (hdim : finrank ℝ V = 2*P+1)
    (hp : sigPos Q = P) (hn : sigNeg Q = P+1) :
    finrank ℝ (ℝ × V) = 2*P+2 ∧ sigPos (extended Q) = P+1 ∧ sigNeg (extended Q) = P+1 := by
  obtain ⟨A, hrA, hA⟩ := exists_finrank_eq_sigPos_and_posDef Q
  obtain ⟨C, hrC, hC⟩ := exists_finrank_eq_sigNeg_and_negDef Q
  let f : ℝ × A →ₗ[ℝ] ℝ × V := LinearMap.id.prodMap A.subtype
  let g : C →ₗ[ℝ] ℝ × V := (LinearMap.inr ℝ ℝ V).comp C.subtype
  have hf : Function.Injective f := by
    intro x y h
    have h' : (x.1, (x.2 : V)) = (y.1, (y.2 : V)) := h
    exact Prod.ext (Prod.mk.inj h').1 (Subtype.ext (Prod.mk.inj h').2)
  have hg : Function.Injective g := LinearMap.inr_injective.comp C.subtype_injective
  have hsq : (sq : QuadraticForm ℝ ℝ).PosDef := fun _ hx => mul_self_pos.mpr hx
  have hpos := le_sigPos_of_embedding (extended Q) f hf (hsq.prod hA)
  have hneg := le_sigPos_of_embedding (-extended Q) g hg (fun x hx => by
    simpa [g] using hC x hx)
  have htotal := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := extended Q)
  rw [sigPos_neg] at hneg
  rw [Module.finrank_prod, Module.finrank_self] at hpos htotal ⊢
  omega

/-- The copy of `S` in the hyperplane with first coordinate zero. -/
private abbrev slice (S : Space V) : Space (ℝ × V) := S.map (LinearMap.inr ℝ ℝ V)

/-- Project back to `V` and read the resulting vector as a covector. -/
noncomputable def dualProjection (Q : QuadraticForm ℝ V) : ℝ × V →ₗ[ℝ] Dual V :=
  (associated Q).comp (LinearMap.snd ℝ ℝ V)

omit [FiniteDimensional ℝ V] in
private theorem slice_pairing (Q : QuadraticForm ℝ V) (s : V) (x : ℝ × V) :
    associated (extended Q) (0,s) x = dualProjection Q x s := by
  simpa [dualProjection] using associated_isSymm ℝ Q s x.2

omit [FiniteDimensional ℝ V] in
private theorem slice_null {Q : QuadraticForm ℝ V} {S : Space V}
    (h : TotallyNull (associated Q) S) : TotallyNull (associated (extended Q)) (slice S) := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  simpa using h s hs t ht

omit [FiniteDimensional ℝ V] in
private theorem slice_rank (S : Space V) : finrank ℝ (slice S) = finrank ℝ S := by
  rw [slice, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj (LinearMap.inr_injective.comp S.subtype_injective)

omit [FiniteDimensional ℝ V] in
private theorem perp_slice_iff (Q : QuadraticForm ℝ V) (S : Space V) (L : Space (ℝ × V)) :
    Perp (associated (extended Q)) (slice S) L ↔ L.map (dualProjection Q) ≤ S.dualAnnihilator := by
  rw [perp_iff]
  constructor
  · intro ho
    rintro _ ⟨x, hx, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro s hs
    exact (slice_pairing Q s x).symm.trans (ho (0,s) ⟨s, hs, rfl⟩ x hx)
  · rintro h _ ⟨s, hs, rfl⟩ x hx
    exact (slice_pairing Q s x).trans ((Submodule.mem_dualAnnihilator _).mp (h ⟨x, hx, rfl⟩) s hs)

private theorem associated_injective {P : ℕ} (Q : QuadraticForm ℝ V) (hdim : finrank ℝ V = 2*P+1)
    (hp : sigPos Q = P) (hn : sigNeg Q = P+1) : Function.Injective (associated Q) := by
  rw [← LinearMap.ker_eq_bot, ← radical_eq_ker_associated, ← Submodule.finrank_eq_zero]
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  omega

omit [FiniteDimensional ℝ V] in
private theorem rank_project_null {Q : QuadraticForm ℝ V} (hQ : Function.Injective (associated Q))
    {M : Space (ℝ × V)} (hM : TotallyNull (associated (extended Q)) M) :
    finrank ℝ (M.map (dualProjection Q)) = finrank ℝ M := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨⟨a, v⟩, h⟩ hv
  have ev : v = 0 := hQ ((show associated Q v = 0 from hv).trans (map_zero _).symm)
  have hn := hM (a,v) h (a,v) h
  subst v
  simpa using hn

/-- For a maximal extension, orthogonality gives inclusion in the annihilator;
projection is injective on the null space, so equality follows by dimension. -/
private theorem project_maxNull {P : ℕ} {Q : QuadraticForm ℝ V} (hdim : finrank ℝ V = 2*P+1)
    (hQ : Function.Injective (associated Q)) {S : Space V} (hr : finrank ℝ S = P)
    {M : Space (ℝ × V)} (hM : MaxNull (associated (extended Q)) P M) (hle : slice S ≤ M) :
    M.map (dualProjection Q) = S.dualAnnihilator := by
  apply Submodule.eq_of_le_of_finrank_le ((perp_slice_iff ..).mp (fun x hx y hy => hM.2 hx y (hle hy)))
  rw [rank_project_null hQ ((perp_iff ..).mp hM.2), hM.1]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  exact (show finrank ℝ S.dualAnnihilator ≤ P+1 by omega)

omit [FiniteDimensional ℝ V] in
private theorem shadow_eq {P : ℕ} {Q : QuadraticForm ℝ V} {S : Space V} {M : Space (ℝ × V)}
    (hM : MaxNull (associated (extended Q)) P M) (hle : slice S ≤ M)
    (him : M.map (dualProjection Q) = S.dualAnnihilator) :
    M.comap (LinearMap.inr ℝ ℝ V) = S := by
  let T := M.comap (LinearMap.inr ℝ ℝ V)
  have ht : slice T ≤ M := Submodule.map_le_iff_le_comap.mpr le_rfl
  have h := (perp_slice_iff Q T M).mp (fun x hx y hy => hM.2 hx y (ht hy))
  rw [him] at h
  exact le_antisymm (Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp h)
    (Submodule.map_le_iff_le_comap.mp hle)

/-- The same two choices of maximal null work for *every* null lift incident to this row. -/
private structure RowCover (Q : QuadraticForm ℝ V) (P : ℕ) (S : Space V)
    (J : Finset (Space (ℝ × V))) : Prop where
  small : J.card ≤ 2
  nonempty : J.Nonempty
  maximal : ∀ M ∈ J, MaxNull (associated (extended Q)) P M
  shadow : ∀ M ∈ J, M.comap (LinearMap.inr ℝ ℝ V) = S
  image : ∀ M ∈ J, M.map (dualProjection Q) = S.dualAnnihilator
  covers : ∀ L : Space (ℝ × V), TotallyNull (associated (extended Q)) L →
    L.map (dualProjection Q) ≤ S.dualAnnihilator → ∃ M ∈ J, L ≤ M

private theorem exists_row_cover {P : ℕ} (Q : QuadraticForm ℝ V) (hP : 1 ≤ P)
    (hdim : finrank ℝ V = 2*P+1) (hp : sigPos Q = P) (hn : sigNeg Q = P+1)
    (S : Space V) (hr : finrank ℝ S = P) (hs : TotallyNull (associated Q) S) :
    ∃ J, RowCover Q P S J := by
  obtain ⟨hdim', hp', hn'⟩ := extended_signature Q hdim hp hn
  have hr' := (slice_rank S).trans hr
  have hs' := slice_null hs
  obtain ⟨J, hj, hmem, hcover⟩ := SplitBaseGeom.exists_maxNull_cover (extended Q) hdim' hp' hn' hs' hr'
  obtain ⟨N, hN, _⟩ := hcover (P-1) (slice S) (Or.inl ⟨hs', by omega⟩) ((perp_iff ..).mpr hs')
  have him M (hM : M ∈ J) := project_maxNull hdim (associated_injective Q hdim hp hn) hr
    (hmem M hM).1 (hmem M hM).2
  refine ⟨J, hj, ⟨N, hN⟩, fun M hM => (hmem M hM).1,
    fun M hM => shadow_eq (hmem M hM).1 (hmem M hM).2 (him M hM), him, ?_⟩
  intro L hL hperp
  by_cases h : finrank ℝ L = 0
  · exact ⟨N, hN, (Submodule.finrank_eq_zero.mp h) ▸ bot_le⟩
  · exact hcover (finrank ℝ L-1) L (Or.inl ⟨hL, by omega⟩) ((perp_slice_iff ..).mpr hperp)

omit [FiniteDimensional ℝ V] in
/-- One incident row suffices to lift the *entire* covector space `U`. -/
private theorem exists_red_lift {P : ℕ} {Q : QuadraticForm ℝ V} {S : Space V}
    {J : Finset (Space (ℝ × V))} (row : RowCover Q P S J) {U : Space (Dual V)}
    (hinc : U ≤ S.dualAnnihilator) :
    ∃ L : Space (ℝ × V), TotallyNull (associated (extended Q)) L ∧ L.map (dualProjection Q) = U := by
  obtain ⟨N, hN⟩ := row.nonempty
  refine ⟨N ⊓ U.comap (dualProjection Q), fun x hx y hy => (row.maximal N hN).2 hy.1 x hx.1, ?_⟩
  rw [← Submodule.map_inf_eq_map_inf_comap, row.image N hN, inf_eq_right.mpr hinc]

/-- A tag contains the original blue label, not just a maximal null in the enlarged space. -/
abbrev Tag (V : Type*) [AddCommGroup V] [Module ℝ V] := Space V × Space (ℝ × V)

open Classical in
/-- A finite colored star cover of the actual flags. The overlap bound concerns
*whole red spaces* lying in one common flat of the original dual ambient space. -/
structure IsTagModel (P : ℕ) (Q : QuadraticForm ℝ V) (X : Finset (Space (Dual V)))
    (Y : Finset (Space V)) (I : Finset (Tag V)) (χ : Tag V → Bool)
    (A : Tag V → Finset (Space (Dual V))) : Prop where
  card_le : I.card ≤ 2 * Y.card
  blue : ∀ i ∈ I, i.1 ∈ Y
  maximal : ∀ i ∈ I, MaxNull (associated (extended Q)) P i.2
  shadow : ∀ i ∈ I, i.2.comap (LinearMap.inr ℝ ℝ V) = i.1
  donors_incident : ∀ i ∈ I, A i ⊆ inside X i.1.dualAnnihilator
  covers : ∀ U ∈ X, ∀ S ∈ Y, U ≤ S.dualAnnihilator → ∃ i ∈ I, i.1 = S ∧ U ∈ A i
  overlap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → χ i = χ j → ∃ Z : Space (Dual V),
    finrank ℝ Z + 1 ≤ P ∧ A i ∩ A j ⊆ inside X Z

section Model
variable {P : ℕ} {Q : QuadraticForm ℝ V} {X : Finset (Space (Dual V))} {Y : Finset (Space V)}
    {I : Finset (Tag V)} {χ : Tag V → Bool} {A : Tag V → Finset (Space (Dual V))}

omit [FiniteDimensional ℝ V] in
theorem IsTagModel.donors_subset (h : IsTagModel P Q X Y I χ A) (i : Tag V) (hi : i ∈ I) :
    A i ⊆ X := fun _ hu => (mem_inside.mp (h.donors_incident i hi hu)).1

open Classical in
omit [FiniteDimensional ℝ V] in
/-- In particular the finite flag family is exactly the union of the labeled donor images. -/
theorem IsTagModel.flags_eq (h : IsTagModel P Q X Y I χ A) :
    flags Annihilates X Y = I.biUnion (fun i => (A i).image (fun U => (U, i.1))) := by
  ext ⟨U,S⟩
  constructor
  · intro hz
    obtain ⟨hU, hS, hinc⟩ := mem_flags.mp hz
    obtain ⟨i, hi, hlabel, ha⟩ := h.covers U hU S hS hinc
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨U, ha, Prod.ext rfl hlabel⟩⟩
  · intro hz
    obtain ⟨i, hi, hb⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨T, ht, he⟩ := Finset.mem_image.mp hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hX, hinc⟩ := mem_inside.mp (h.donors_incident i hi ht)
    exact mem_flags.mpr ⟨hX, h.blue i hi, hinc⟩

end Model

/-- Tag model for every finite family of rank-`P` totally null blue spaces in
signature `(P,P+1)`. There are no rank, negativity, or population hypotheses on `X`. -/
theorem exists_tags {P : ℕ} (Q : QuadraticForm ℝ V) {X : Finset (Space (Dual V))}
    {Y : Finset (Space V)} (hP : 1 ≤ P) (hdim : finrank ℝ V = 2*P+1)
    (hp : sigPos Q = P) (hn : sigNeg Q = P+1)
    (hY : ∀ S ∈ Y, finrank ℝ S = P ∧ TotallyNull (associated Q) S) :
    ∃ (I : Finset (Tag V)) (χ : Tag V → Bool) (A : Tag V → Finset (Space (Dual V))),
      IsTagModel P Q X Y I χ A := by
  classical
  choose! J row using fun S (hS : S ∈ Y) =>
    exists_row_cover Q hP hdim hp hn S (hY S hS).1 (hY S hS).2
  -- Choose just once per red, not per flag. Nonincident reds need no lift certificate.
  have liftable (U : Space (Dual V)) (h : ∃ S ∈ Y, U ≤ S.dualAnnihilator) :
      ∃ L : Space (ℝ × V), TotallyNull (associated (extended Q)) L ∧ L.map (dualProjection Q) = U := by
    obtain ⟨S, hS, hi⟩ := h
    exact exists_red_lift (row S hS) hi
  choose! L lift_spec using liftable
  obtain ⟨hdim', hp', hn'⟩ := extended_signature Q hdim hp hn
  obtain ⟨color, hc⟩ := SplitPacking.exists_color (extended Q) hdim' hp' hn'
  let tags (S : Space V) : Finset (Tag V) := (J S).image (Prod.mk S)
  let I := Y.biUnion tags
  let A (i : Tag V) := (inside X i.1.dualAnnihilator).filter (fun U => L U ≤ i.2)
  have memI {i : Tag V} : i ∈ I ↔ i.1 ∈ Y ∧ i.2 ∈ J i.1 := by
    constructor
    · intro hi
      obtain ⟨S, hS, hM⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨M, hm, rfl⟩ := Finset.mem_image.mp hM
      exact ⟨hS, hm⟩
    · rintro ⟨hS, hM⟩
      exact Finset.mem_biUnion.mpr ⟨i.1, hS, Finset.mem_image.mpr ⟨i.2, hM, rfl⟩⟩
  have maximal (i : Tag V) (hi : i ∈ I) := (row _ (memI.mp hi).1).maximal _ (memI.mp hi).2
  have shadow (i : Tag V) (hi : i ∈ I) := (row _ (memI.mp hi).1).shadow _ (memI.mp hi).2
  refine ⟨I, fun i => color i.2, A, ?_, fun _ hi => (memI.mp hi).1, maximal, shadow,
    fun i _ => Finset.filter_subset _ _, ?_, ?_⟩
  · rw [Nat.mul_comm]
    exact Finset.card_biUnion_le_card_mul Y tags 2
      (fun S hS => Finset.card_image_le.trans (row S hS).small)
  · intro U hU S hS hinc
    obtain ⟨hnull, heq⟩ := lift_spec U ⟨S, hS, hinc⟩
    obtain ⟨M, hM, hle⟩ := (row S hS).covers (L U) hnull (heq.le.trans hinc)
    exact ⟨(S,M), memI.mpr ⟨hS, hM⟩, rfl, Finset.mem_filter.mpr ⟨mem_inside.mpr ⟨hU, hinc⟩, hle⟩⟩
  · intro i hi j hj hne hχ
    have hM : i.2 ≠ j.2 := by
      intro he
      apply hne
      exact Prod.ext (by rw [← shadow i hi, ← shadow j hj, he]) he
    have hgap := hc _ _ (maximal i hi) (maximal j hj) hM hχ
    refine ⟨(i.2 ⊓ j.2 : Space (ℝ × V)).map (dualProjection Q), ?_, ?_⟩
    · exact (Nat.add_le_add_right (Submodule.finrank_map_le (dualProjection Q) _) 1).trans (by omega)
    · intro U hU
      obtain ⟨hui, huj⟩ := Finset.mem_inter.mp hU
      obtain ⟨hin, hLi⟩ := Finset.mem_filter.mp hui
      obtain ⟨hX, hinc⟩ := mem_inside.mp hin
      have heq := (lift_spec U ⟨i.1, (memI.mp hi).1, hinc⟩).2
      exact mem_inside.mpr ⟨hX, heq.ge.trans (Submodule.map_mono (le_inf hLi (Finset.mem_filter.mp huj).2))⟩

/-- The same interface with the dimension and admissibility bundled as in `TermClaim`. -/
theorem exists_tags_of_admissible {P : ℕ} (Q : QuadraticForm ℝ V) {X : Finset (Space (Dual V))}
    {Y : Finset (Space V)} (hP : 1 ≤ P) (hdim : finrank ℝ V = P+P+1)
    (hA : Admissible .neg P P Q X)
    (hY : ∀ S ∈ Y, finrank ℝ S = P ∧ TotallyNull (associated Q) S) :
    ∃ (I : Finset (Tag V)) (χ : Tag V → Bool) (A : Tag V → Finset (Space (Dual V))),
      IsTagModel P Q X Y I χ A :=
  exists_tags Q hP (by omega) hA.1 hA.2.1 hY

end Erdos1083.BlueNegLift
