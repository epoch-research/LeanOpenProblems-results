import Submission.Prepared21
import Submission.FreqPatch21

/-! The finite first row catalogue controls any function of a marked rank site
which is unchanged along each actual retained row, in particular the entire
embedded rank mask of its connected component.  No equivariant choice of row
representatives in probability space is needed. -/
namespace Erdos101.Seed.Ordinal
open Filter MeasureTheory Set
open scoped Classical
noncomputable section

namespace Web
variable {L E : Type*} (W : Web L E)

lemma finite_marks (T : Telescope (fun l e => l ∈ W.rows e)) (hp : PairLinear (fun l e => l ∈ W.rows e))
    {V : Type*} (v : E → V) (share : ∀ {l e f}, l∈W.rows e → l∈W.rows f → v e=v f) :
    (Set.range v).Finite := by
  let a (l : L) := (W.active l).choose
  let b := fun l => v (a l)
  have h (l : L) {e : E} (he : l∈W.rows e) : b l=v e := share (W.active l).choose_spec he
  have hr := T.component_range hp b (fun h₁ h₂ => (h _ h₁).trans (h _ h₂).symm)
  have hf : (Set.range b).Finite := hr ▸ Finset.finite_toSet _
  refine hf.subset ?_
  rintro _ ⟨e,rfl⟩
  have h0 : 0 < (W.rows e).card := by rw [W.card_rows]; decide
  obtain ⟨l,hl⟩ := Finset.card_pos.mp h0
  exact ⟨l,h _ hl⟩
end Web

namespace Pointer.Ready
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Pointer Ω (Fin 4) μ}
variable {K : Set Ω} {U : P.Cut K} {x : Ω} {E : Type*} {Row : Fin 4 → Type*} {O : OrbitBase P x E Row} (A : P.Ready U O)

include A in
theorem finite_marks {V : Type*} (b : Rank → V) (covered : ∀g, P.shift g x∈K → P.shift g x∈P.hot)
    (share : ∀ e f, P.shift (O.site e) x∈K → P.shift (O.site f) x∈K →
      ∀i,O.row i e=O.row i f → b (O.site e)=b (O.site f)) :
    (b '' {g | P.shift g x∈K}).Finite := by
  let M := orbitFrame O
  obtain ⟨T⟩ := A.telescope
  have hf := A.data.web.finite_marks T A.simple (fun e => b (O.site e.val)) (by
    intro l e f he hf
    have h1 := (M.name_mem ..).mp ((A.data.web_rows ..).mp he)
    have h2 := (M.name_mem ..).mp ((A.data.web_rows ..).mp hf)
    exact share e.val f.val e.property f.property l.val.1 (h1.symm.trans h2))
  refine hf.subset ?_
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨e,rfl⟩ := O.covers g (covered g hg)
  exact ⟨⟨e,hg⟩,rfl⟩
end Pointer.Ready
end
end Erdos101.Seed.Ordinal
