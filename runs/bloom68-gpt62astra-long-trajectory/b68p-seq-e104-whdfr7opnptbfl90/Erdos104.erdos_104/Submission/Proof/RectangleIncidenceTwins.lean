import Submission.Proof.RectangleIncidenceRank
import Mathlib.Algebra.AlgebraicCard

/-! # Shared outputs in two successful rectangles (§4, rank step)

If either rectangle is generic, the union of both input lists lies in a
single four-clock closure. Over countable coefficients this rules out an
uncountable common-neighbor projection at three independent column clocks.
There is no genericity hypothesis on a finite data grid. -/
namespace Audit104.RectangleIncidence
noncomputable section
open Set IntermediateField
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Exchange for two lists of the same finite length, in their actual ambient
field. The conclusion is equality of *relative algebraic closures*. -/
theorem exchange_acl {ι : Type*} [Finite ι] {v o : ι → L} (hi : AlgebraicIndependent k o)
    (h : ∀ i, o i ∈ acl k (range v)) : acl k (range v) = acl k (range o) := by
  let F := acl k (range v)
  let V (i : ι) : F := ⟨v i,subset_acl _ ⟨i,rfl⟩⟩
  let O (i : ι) : F := ⟨o i,h i⟩
  have hv : AlgebraicIndependent k V := AlgebraicIndependent.of_comp F.val (independent_of_acl hi h)
  have ho : AlgebraicIndependent k O := AlgebraicIndependent.of_comp F.val hi
  have imageV : F.val '' range V = range v := by rw [← range_comp]; rfl
  have imageO : F.val '' range O = range o := by rw [← range_comp]; rfl
  have hspan : Algebra.IsAlgebraic (adjoin k (range V)) F := ⟨fun z ↦ mem_acl.mp <|
    (map_mem_acl_iff F.val (range V) z).mp (imageV ▸ z.2)⟩
  have hb := hv.isTranscendenceBasis_iff_isAlgebraic.mpr (IntermediateField.isAlgebraic_adjoin_iff_top.mp hspan)
  have hb' := ho.isTranscendenceBasis_of_lift_trdeg_le_of_finite hb.lift_cardinalMk_eq_trdeg.ge
  apply le_antisymm _ (acl_le (range_subset_iff.mpr h))
  intro a ha
  have hh := (map_mem_acl_iff F.val (range O) (⟨a,ha⟩ : F)).mpr <|
    mem_acl.mpr (hb'.isAlgebraic_field.isAlgebraic _)
  rwa [imageO] at hh

private def slot (i j : Fin 2) : Four := if i = 0 then .inr j else .inl j

omit [Field L] in
private theorem xmem (x y : Fin 2 → L) (i : Fin 2) : x i ∈ range (inputs x y) :=
  ⟨slot i 0,by fin_cases i <;> rfl⟩

omit [Field L] in
private theorem ymem (x y : Fin 2 → L) (i : Fin 2) : y i ∈ range (inputs x y) :=
  ⟨slot i 1,by fin_cases i <;> rfl⟩

/-- All outputs lie in the closure of their own four inputs, even on a
nongeneric rectangle. -/
theorem output_mem {x y : Fin 2 → L} {z : Fin 2 → Fin 2 → L}
    (h : ∀ i j, z i j ∈ acl k {x i,y j}) (l : Four) : outputs z l ∈ acl k (range (inputs x y)) := by
  have hh (i j) : z i j ∈ acl k (range (inputs x y)) :=
    acl_le (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro (subset_acl (k := k) _ (xmem x y i)) (subset_acl (k := k) _ (ymem x y j)) :
      ({x i,y j} : Set L) ⊆ acl k (range (inputs x y))) (h i j)
  cases l with | inl j => exact hh 1 j | inr j => exact hh 0 j

/-- The only rectangle-rank input of the twin argument. -/
def RankFour (k : Type*) [Field k] [Algebra k L] (S : L → L → L → Prop) : Prop :=
  ∀ (x y : Fin 2 → L) (z : Fin 2 → Fin 2 → L), AlgebraicIndependent k (inputs x y) →
    (∀ i j, S (x i) (y j) (z i j)) → AlgebraicIndependent k (outputs z)

/-- Just *one* side is required independent. Both resulting field equalities
refer to the same four actual readings. -/
theorem twin_closures {S : L → L → L → Prop} (hout : ∀ x y z, S x y z → z ∈ acl k {x,y})
    (hrank : RankFour k S) {x y x' y' : Fin 2 → L} {z : Fin 2 → Fin 2 → L}
    (hs : ∀ i j, S (x i) (y j) (z i j)) (hs' : ∀ i j, S (x' i) (y' j) (z i j))
    (hi : AlgebraicIndependent k (inputs x y) ∨ AlgebraicIndependent k (inputs x' y')) :
    acl k (range (inputs x y)) = acl k (range (outputs z)) ∧
    acl k (range (inputs x' y')) = acl k (range (outputs z)) := by
  have ho := hi.elim (fun h ↦ hrank _ _ _ h hs) (fun h ↦ hrank _ _ _ h hs')
  exact ⟨exchange_acl ho (output_mem (fun i j ↦ hout _ _ _ (hs i j))),
    exchange_acl ho (output_mem (fun i j ↦ hout _ _ _ (hs' i j)))⟩

/-- Two fixed columns of the common-output incidence graph. A point `(s,t)`
can choose a different witness in each column. -/
def Common (S : L → L → L → Prop) (y y' : Fin 2 → L) : Set (L × L) :=
  {p | ∀ j, ∃ z, S p.1 (y j) z ∧ S p.2 (y' j) z}

section Countable
variable {K M : Type} [Field K] [Field M] [Algebra K M] [Countable K]

theorem acl_countable {s : Set M} (hs : s.Countable) : (acl K s : Set M).Countable := by
  have : Countable (adjoin K s) := Cardinal.mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le K s).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Cardinal.le_aleph0_iff_set_countable.mpr hs)) le_rfl))
  convert Algebraic.countable (adjoin K s) M using 1
  ext a; exact mem_acl

/-- If the first pair of unprimed columns is independent and a primed column
is transcendental over it, the common-neighbor *scalar projection* is at most
countable. The reversed version is obtained by interchanging the two sides.
No input says the finite sample contains generic clocks. -/
theorem twin_projection_countable [CharZero M] {S : M → M → M → Prop}
    (hout : ∀ x y z, S x y z → z ∈ acl K {x,y}) (hrank : RankFour K S)
    {y y' : Fin 2 → M} (hi : AlgebraicIndependent K y) {j : Fin 2} (hj : y' j ∉ acl K (range y)) :
    (Prod.fst '' Common S y y').Countable := by
  classical
  by_contra hbig
  have pick {ι : Type} [Countable ι] (v : ι → M) : ∃ p ∈ Common S y y', p.1 ∉ acl K (range v) := by
    by_contra! h
    exact hbig ((acl_countable (K := K) (countable_range v)).mono (image_subset_iff.mpr h))
  let v₀ (i : Option (Fin 2)) := i.elim (y' j) y
  have h₀ : AlgebraicIndependent K v₀ := (hi.option_iff_transcendental _).mpr <|
    fun h ↦ hj (mem_acl.mpr (IntermediateField.isAlgebraic_adjoin_iff.mpr h))
  obtain ⟨p,hp,hp'⟩ := pick v₀
  let v₁ (i : Option (Option (Fin 2))) := i.elim p.1 v₀
  have h₁ : AlgebraicIndependent K v₁ := (h₀.option_iff_transcendental _).mpr <|
    fun h ↦ hp' (mem_acl.mpr (IntermediateField.isAlgebraic_adjoin_iff.mpr h))
  obtain ⟨q,hq,hq'⟩ := pick v₁
  let v₂ (i : Option (Option (Option (Fin 2)))) := i.elim q.1 v₁
  have h₂ : AlgebraicIndependent K v₂ := (h₁.option_iff_transcendental _).mpr <|
    fun h ↦ hq' (mem_acl.mpr (IntermediateField.isAlgebraic_adjoin_iff.mpr h))
  let x := ![p.1,q.1]
  let x' := ![p.2,q.2]
  have success (i l : Fin 2) : ∃ z, S (x i) (y l) z ∧ S (x' i) (y' l) z := by
    fin_cases i; exact hp l; exact hq l
  choose z hz using success
  let m : Four → Option (Option (Option (Fin 2))) := Sum.elim
    ![none,some (some (some 1))] ![some none,some (some (some 0))]
  have hm : v₂ ∘ m = inputs x y := by funext i; cases i with
    | inl l => fin_cases l <;> rfl
    | inr l => fin_cases l <;> rfl
  have hinj : Function.Injective m := by decide
  obtain ⟨hl,hr⟩ := twin_closures hout hrank (fun i l ↦ (hz i l).1) (fun i l ↦ (hz i l).2)
    (Or.inl (hm ▸ h₂.comp m hinj))
  have hy : y' j ∈ acl K (range (inputs x y)) := (hl.trans hr.symm) ▸ subset_acl _ (ymem x' y' j)
  obtain ⟨D,hD⟩ := unit_direction h₂ (some (some none))
  have hd : ∀ a ∈ range (inputs x y), D a = 0 := by
    rintro _ ⟨i,rfl⟩; rw [← hm]; change D (v₂ (m i)) = 0; rw [hD,if_neg]
    cases i with | inl l => fin_cases l <;> decide | inr l => fin_cases l <;> decide
  exact one_ne_zero ((show D (y' j) = 1 from hD (some (some none))).symm.trans (stationary D hd hy))

end Countable
end
end Audit104.RectangleIncidence
