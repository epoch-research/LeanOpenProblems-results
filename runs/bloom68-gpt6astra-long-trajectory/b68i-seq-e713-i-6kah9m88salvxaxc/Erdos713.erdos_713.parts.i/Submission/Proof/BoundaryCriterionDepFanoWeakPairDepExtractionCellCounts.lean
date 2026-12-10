import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionPadding
import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionHoles

/-!
# Actual finite cell counts and padding holes

The deficit is computed from the graph's filtered cells, not a hypothesized
chart error. Padding adds no entries and has exactly the stated hole count.
-/
noncomputable section
namespace FanoExtraction
open LatinRepair
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

lemma count_complement {A : Type*} [Fintype A] (P : A → Prop) :
    count P + count (fun a => ¬ P a) = Fintype.card A := by
  unfold count
  simpa only [Finset.card_univ] using
    @Finset.card_filter_add_card_filter_not A Finset.univ P
      (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)

lemma holes_plus_defined {R C S : Type*} [Fintype R] [Fintype C]
    (L : OptionPartialLatin R C S) :
    L.H + count (fun q : R × C => ∃ s, L.cell q.1 q.2 = some s) =
      Fintype.card R * Fintype.card C := by
  have he : (fun q : R × C => ¬ L.cell q.1 q.2 = none) =
      (fun q => ∃ s, L.cell q.1 q.2 = some s) := by
    funext q
    exact propext Option.ne_none_iff_exists'
  have h := count_complement (fun q : R × C => L.cell q.1 q.2 = none)
  rw [he,Fintype.card_prod] at h
  exact h

variable {V : Type*} {G : SimpleGraph V}
namespace Frame

/-- Count real ordered row/column pairs that pass every weak-pair cell filter. -/
def definedCells [Fintype V] (F : Frame G) : ℕ :=
  count (fun q : V × V => ∃ s p, F.Cell q.1 q.2 s p)

namespace Labeling
variable [Fintype V] {F : Frame G} {m : ℕ} (L : F.Labeling m)

lemma entry_count : F.definedCells =
    count (fun q : Fin m × Fin m => ∃ k, L.Entry q.1 q.2 k) := by
  let A := {q : V × V // ∃ s p, F.Cell q.1 q.2 s p}
  let B := {q : Fin m × Fin m // ∃ k, L.Entry q.1 q.2 k}
  let sym (q : A) : V := Classical.choose q.property
  let pt (q : A) : V := Classical.choose (Classical.choose_spec q.property)
  have hc (q : A) : F.Cell q.val.1 q.val.2 (sym q) (pt q) :=
    Classical.choose_spec (Classical.choose_spec q.property)
  let rr (q : A) : F.Row := ⟨q.val.1,(hc q).row⟩
  let cc (q : A) : F.Col := ⟨q.val.2,(hc q).col⟩
  let ss (q : A) : F.Sym := ⟨sym q,(hc q).sym⟩
  let e : A → B := fun q =>
    ⟨(L.row (rr q),L.col (cc q)), L.sym (ss q), rr q, cc q, ss q, rfl,rfl,rfl,pt q,hc q⟩
  have hi : Function.Injective e := by
    intro q z he
    have hr : L.row (rr q) = L.row (rr z) := congrArg (fun x : B => x.val.1) he
    have hc' : L.col (cc q) = L.col (cc z) := congrArg (fun x : B => x.val.2) he
    have hr' := congrArg Subtype.val (L.row.injective hr)
    have hc'' := congrArg Subtype.val (L.col.injective hc')
    exact Subtype.ext (Prod.ext hr' hc'')
  have hs : Function.Surjective e := by
    intro z
    obtain ⟨k,r,c,s,hr,hc',_,p,hp⟩ := z.property
    let q : A := ⟨(r.val,c.val),s.val,p,hp⟩
    refine ⟨q,?_⟩
    apply Subtype.ext
    exact Prod.ext hr hc'
  unfold definedCells count
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.ofBijective e ⟨hi,hs⟩)

/-- Exact hole accounting, including dummy rows and columns. -/
theorem H_add_definedCells : L.table.H + F.definedCells = m ^ 2 := by
  have he : (fun q : Fin m × Fin m => ∃ k, L.table.cell q.1 q.2 = some k) =
      (fun q => ∃ k, L.Entry q.1 q.2 k) := by
    funext q
    exact propext (exists_congr (fun k => L.table_some _ _ k))
  have h := holes_plus_defined L.table
  rw [he, ← L.entry_count, Fintype.card_fin] at h
  simpa only [pow_two] using h

lemma H_eq_deficit : L.table.H = m ^ 2 - F.definedCells := by
  have h := L.H_add_definedCells
  omega

include L in
lemma definedCells_le : F.definedCells ≤ m ^ 2 := by
  have h := L.H_add_definedCells
  omega

end Labeling
end Frame
end FanoExtraction
