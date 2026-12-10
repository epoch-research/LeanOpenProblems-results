import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Rat.Encodable
import Mathlib.Algebra.AlgebraicCard
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Iterating the common-curve slice in a field

Fix a transcendental parameter `t` in a finitely generated subfield `F` of `E` over `ℚ`.
The one-step generic-line lemma is an explicit input, `PivotMovement E`. We visit a finite
set of generators of `F`. Only when a generator `s` is transcendental over the current
`k⟮t⟯` do we choose `l` transcendental over `F ⊔ k` and enlarge the constants to
`k⟮l, s - l*t⟯`. The induction keeps track of **all** originally moving elements of `F`,
not just its generators. No transcendence degree calculation is needed.
-/

namespace Erdos104.GenericSlice27

open IntermediateField

variable (E : Type*) [Field E] [CharZero E]

/-- The one-step movement-preservation input. `G` contains the old constants and all the
old elements under consideration; in the iteration it will be the compositum `F ⊔ k`. -/
def PivotMovement : Prop :=
  ∀ (k G : IntermediateField ℚ E), k ≤ G → G.FG →
    ∀ (t s l : E), t ∈ G → s ∈ G → Transcendental k t →
      Transcendental k⟮t⟯ s → Transcendental G l →
      ∀ x ∈ G, Transcendental k x → Transcendental (adjoin k ({l, s - l*t} : Set E)) x

/-- Enough room in the ambient field to perform each pivot. Only finitely generated
intermediate fields have to be avoided. -/
def FreshParameters : Prop :=
  ∀ G : IntermediateField ℚ E, G.FG → ∃ l : E, Transcendental G l

variable {E}

/-- The invariant on the *original* field `F`. -/
def PreservesMovement (F k : IntermediateField ℚ E) : Prop :=
  ∀ x ∈ F, Transcendental ℚ x → Transcendental k x

/-- A finitely generated intermediate field over `ℚ` is countable, in any universe. -/
theorem countable_of_fg {G : IntermediateField ℚ E} (hG : G.FG) : Countable G := by
  obtain ⟨S, rfl⟩ := hG
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lift_le_aleph0.mp
  exact (lift_cardinalMk_adjoin_le ℚ (S : Set E)).trans
    (sup_le (sup_le (Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0)
      (Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0)) le_rfl)

theorem freshParameters_of_countable
    (fresh : ∀ G : IntermediateField ℚ E, Countable G → ∃ l : E, Transcendental G l) :
    FreshParameters E := fun G hG ↦ fresh G (countable_of_fg hG)

/-- Uncountability suffices: the algebraic locus of a countable field is countable. -/
theorem freshParameters_of_uncountable [Uncountable E] : FreshParameters E := by
  apply freshParameters_of_countable
  intro G hG
  by_contra h
  have he : {x : E | IsAlgebraic G x} = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ by
      by_contra hx
      exact h ⟨x, hx⟩
  exact Set.not_countable_univ (α := E) (he ▸ Algebraic.countable G E)

/-- Algebraicity of captured elements persists as the constant field grows. -/
private theorem curve_algebraic_mono {k k' : IntermediateField ℚ E} (hk : k ≤ k') {t x : E}
    (hx : IsAlgebraic k⟮t⟯ x) : IsAlgebraic k'⟮t⟯ x := by
  have hle : k⟮t⟯.restrictScalars ℚ ≤ k'⟮t⟯.restrictScalars ℚ := by
    exact (restrictScalars_adjoin_eq_sup ℚ k {t}).le.trans <|
      (sup_le_sup_right hk ℚ⟮t⟯).trans (restrictScalars_adjoin_eq_sup ℚ k' {t}).ge
  exact IsAlgebraic.tower_top_of_subalgebra_le
    (A := (k⟮t⟯.restrictScalars ℚ).toSubalgebra)
    (B := (k'⟮t⟯.restrictScalars ℚ).toSubalgebra) hle hx

/-- The nonalgebraic branch of the induction. Besides preserving movement we capture `s`
in the new rational function field itself (not just in an algebraic extension). -/
private theorem capture_by_pivot (pivot : PivotMovement E) (fresh : FreshParameters E)
    {F k : IntermediateField ℚ E} (hF : F.FG) (hk : k.FG) (hm : PreservesMovement F k)
    {t s : E} (htF : t ∈ F) (ht : Transcendental ℚ t) (hsF : s ∈ F)
    (hs : Transcendental k⟮t⟯ s) :
    ∃ k' : IntermediateField ℚ E, k ≤ k' ∧ k'.FG ∧ PreservesMovement F k' ∧ s ∈ k'⟮t⟯ := by
  let G := F ⊔ k
  have hFG : F ≤ G := le_sup_left
  have hkG : k ≤ G := le_sup_right
  have hG : G.FG := fg_sup hF hk
  obtain ⟨l, hl⟩ := fresh G hG
  let k' := (k⟮l, s - l*t⟯).restrictScalars ℚ
  have hk'eq : k' = k ⊔ ℚ⟮l, s - l*t⟯ := restrictScalars_adjoin_eq_sup ..
  refine ⟨k', hk'eq ▸ le_sup_left, hk'eq ▸ fg_sup hk
    (fg_adjoin_of_finite ((Set.finite_singleton _).insert _)), ?_, ?_⟩
  · intro x hx hxt
    exact pivot k G hkG hG t s l (hFG htF) (hFG hsF) (hm t htF ht) hs hl
      x (hFG hx) (hm x hx hxt)
  · have hlk : l ∈ k' := mem_adjoin_pair_left k l (s - l*t)
    have hbk : s - l*t ∈ k' := mem_adjoin_pair_right k l (s - l*t)
    have hle : ∀ x ∈ k', x ∈ k'⟮t⟯ := fun x hx ↦ k'⟮t⟯.algebraMap_mem ⟨x, hx⟩
    simpa only [sub_add_cancel] using k'⟮t⟯.add_mem (hle _ hbk)
      (k'⟮t⟯.mul_mem (hle _ hlk) (mem_adjoin_simple_self k' t))

/-- Finite iteration, with `t` fixed. All elements of the indicated finite set are captured
algebraically, while transcendence of *every* originally transcendental element is preserved. -/
theorem capture_finset (pivot : PivotMovement E) (fresh : FreshParameters E)
    {F : IntermediateField ℚ E} (hF : F.FG) {t : E} (htF : t ∈ F) (ht : Transcendental ℚ t)
    (S : Finset E) (hS : ∀ s ∈ S, s ∈ F) :
    ∃ k : IntermediateField ℚ E, k.FG ∧ PreservesMovement F k ∧
      ∀ s ∈ S, IsAlgebraic k⟮t⟯ s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⊥, fg_bot, ?_, by simp⟩
    exact fun x _ hx ha ↦ hx (Subalgebra.isAlgebraic_of_isAlgebraic_bot ha)
  | @insert s S _ ih =>
    obtain ⟨hsF, hSF⟩ := (Finset.forall_mem_insert ..).mp hS
    obtain ⟨k, hk, hm, ha⟩ := ih hSF
    by_cases hs : IsAlgebraic k⟮t⟯ s
    · exact ⟨k, hk, hm, (Finset.forall_mem_insert ..).mpr ⟨hs, ha⟩⟩
    · obtain ⟨k', hle, hk', hm', hs'⟩ := capture_by_pivot pivot fresh hF hk hm htF ht hsF hs
      refine ⟨k', hk', hm', (Finset.forall_mem_insert ..).mpr ⟨?_, ?_⟩⟩
      · exact isAlgebraic_algebraMap (A := E) (⟨s, hs'⟩ : k'⟮t⟯)
      · exact fun x hx ↦ curve_algebraic_mono hle (ha x hx)

/-- As a `ℚ`-intermediate field, adjoining `F` to `B⟮t⟯` is exactly the compositum of
`F` and `B`, because `t` already belongs to `F`. -/
theorem restrictScalars_curveCompositum (F B : IntermediateField ℚ E) {t : E} (htF : t ∈ F) :
    (adjoin B⟮t⟯ (F : Set E)).restrictScalars ℚ = F ⊔ B := by
  have ht : ℚ⟮t⟯ ≤ F := adjoin_simple_le_iff.mpr htF
  calc
    _ = B⟮t⟯.restrictScalars ℚ ⊔ adjoin ℚ (F : Set E) :=
      restrictScalars_adjoin_eq_sup ℚ (B⟮t⟯.restrictScalars ℚ) (F : Set E)
    _ = (B ⊔ ℚ⟮t⟯) ⊔ F :=
      congrArg₂ (· ⊔ ·) (restrictScalars_adjoin_eq_sup ℚ B {t}) (adjoin_self ℚ F)
    _ = _ := by rw [sup_assoc, sup_eq_right.mpr ht, sup_comm]

/-- **Finite common-curve slice with specified parameter.** Assuming the one-step lemma
and a supply of fresh parameters, the output constants are themselves finitely generated.
The extension in the conclusion is `F ⊔ B` with its natural `B⟮t⟯`-structure
(`restrictScalars_curveCompositum`). In particular, `t` is still transcendental over `B`. -/
theorem exists_commonCurveSlice (pivot : PivotMovement E) (fresh : FreshParameters E)
    {F : IntermediateField ℚ E} (hF : F.FG) {t : E} (htF : t ∈ F) (ht : Transcendental ℚ t) :
    ∃ B : IntermediateField ℚ E, B.FG ∧ PreservesMovement F B ∧
      FiniteDimensional B⟮t⟯ (adjoin B⟮t⟯ (F : Set E)) := by
  obtain ⟨S, hSF⟩ := hF
  have hS : ∀ s ∈ S, s ∈ F := fun s hs ↦ hSF ▸ subset_adjoin ℚ (S : Set E) hs
  obtain ⟨B, hB, hm, hA⟩ := capture_finset pivot fresh ⟨S, hSF⟩ htF ht S hS
  refine ⟨B, hB, hm, ?_⟩
  have he : adjoin B⟮t⟯ (F : Set E) = adjoin B⟮t⟯ (S : Set E) :=
    hSF ▸ adjoin_adjoin_right B⟮t⟯ (S : Set E) (K := ℚ)
  rw [he]
  exact finiteDimensional_adjoin fun s hs ↦ (hA s hs).isIntegral

/-- The same slice in an uncountable ambient field; no separate freshness hypothesis. -/
theorem exists_commonCurveSlice_of_uncountable [Uncountable E] (pivot : PivotMovement E)
    {F : IntermediateField ℚ E} (hF : F.FG) {t : E} (htF : t ∈ F) (ht : Transcendental ℚ t) :
    ∃ B : IntermediateField ℚ E, B.FG ∧ PreservesMovement F B ∧
      FiniteDimensional B⟮t⟯ (adjoin B⟮t⟯ (F : Set E)) :=
  exists_commonCurveSlice pivot freshParameters_of_uncountable hF htF ht

end Erdos104.GenericSlice27
