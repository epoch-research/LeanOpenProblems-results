import Submission.E101.Weld.TileField

/-! # Countable ordered marks at fixed rank and their finite menus

A chart mark is a finite **ordered list** of literal columns, not the set
of distinct projective points on the block. For a countable ambient field
no bound on the list length is needed for countability. Apply the weighted
trim on the broad-list event (or on a base already restricted to it). -/
namespace E101.Weld.Arithmetic
open Local Finset MeasureTheory
open scoped Classical NumberField
noncomputable section
variable {L Ω : Type*} [Field L] {m : ℕ}

abbrev ListMark (L : Type*) (m : ℕ) := Σ n : ℕ, Fin n → Vec m L

def entry (t : ListMark L m) (i : ℕ) : Vec m L := if h : i < t.1 then t.2 ⟨i,h⟩ else 0

theorem entry_at (t : ListMark L m) (i : Fin t.1) : entry t i = t.2 i := dif_pos i.isLt

def listCatalogue (menu : Finset (ListMark L m)) : Catalogue (ListMark L m) ℕ L m :=
  ⟨menu,fun t => range t.1,entry⟩

/-- A literal, finite, broad, number-field-definable catalogue at the
chosen side. No crop/global integrality or bounded-denominator premise on
the input `k₀` columns. The ambient placements are not catalogue entries. -/
theorem trim_list_marks [Countable L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [MeasurableSpace Ω]
    {μ : Measure Ω} (mark : Ω → ListMark L m) (meas : ∀ t, MeasurableSet {ω | mark ω = t})
    {f : Ω → ℝ} (hf : Integrable f μ) {ε : ℝ} (he : 0 < ε) {b : ℕ}
    (broad : ∀ ω, Residue.HyperplaneCap L (range (mark ω).1) (entry (mark ω)) b) :
    ∃ menu : Finset (ListMark L m), (∫ ω in {ω | mark ω ∉ menu}, f ω ∂μ) < ε ∧
      (listCatalogue menu).Broad b ∧ Nonempty (Descent (listCatalogue menu)) := by
  obtain ⟨s,hs⟩ := trim_catalogue mark meas hf he
  let menu := s.filter fun t => t ∈ Set.range mark
  have same : {ω | mark ω ∉ menu} = {ω | mark ω ∉ s} := by ext ω; simp [menu]
  exact ⟨menu,same ▸ hs,fun _ ht => by obtain ⟨ω,rfl⟩ := (mem_filter.mp ht).2; exact broad ω,⟨(listCatalogue menu).descend⟩⟩

end
end E101.Weld.Arithmetic
