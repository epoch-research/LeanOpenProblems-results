import Submission.Scratch7Core.Prepared
import Submission.VerticalWindows11

/-! # Actual moving windows and finite rulers on a prepared lattice law

The window parameters are chosen before the sample; the slab index, ranks and trees
need not be measurable choices. All coordinates and all four parents are read on the
active subtypes of the original sample of `A.model`. There is no further change of law.
-/

namespace Erdos101.Ordinary29
open MeasureTheory ClockBridge11 ClockBridge11Ordinary VerticalWindows11

namespace Sample
variable {I J : Type*} (D : Sample I J)

abbrev rulerRule := RulerSeed.fourParents (fun e => Set.range (D.edge e))
  (fun i => (D.coeff i).1) (fun e => (D.pos e).1)

noncomputable abbrev rulerFlex := RulerBridge.flexSpace (fun e => Set.range (D.edge e))
  (fun i => (D.coeff i).1)

noncomputable abbrev rulerField (S : Finset I) :=
  RulerBridge.seedField S (fun i => (D.coeff i).1) (fun i => (D.coeff i).2)

/-- Every conclusion concerns one and the same seed `S`. The field is finitely generated
as an intermediate field over ℚ, not asserted algebraic over ℚ. -/
structure SeedFacts (S : Finset I) : Prop where
  reached : ∀ i, RulerSeed.Reached S D.rulerRule i
  ranks : ∃ r, RulerSeed.RulerRanks S D.rulerRule r
  trees : ∀ i, Nonempty (Ruler.Built D.edge (Subtype.val : S → I) D.coeff i)
  fg : (D.rulerField S).FG
  coords : ∀ i, (D.coeff i).1 ∈ D.rulerField S ∧ (D.coeff i).2 ∈ D.rulerField S
  finiteDim : FiniteDimensional ℝ D.rulerFlex
  finrank_le : Module.finrank ℝ D.rulerFlex ≤ S.card

end Sample

namespace Prepared
variable (A : Prepared)

/-- The literal scaled slabs and Borel exception roster of `exists_windows`, on `A.law`. -/
theorem windows : ∃ q a β ρ : ℝ, 1 < q ∧ 0 < a ∧ 0 < β ∧ 0 < ρ ∧
    (∀ x, Parameters (A.model.geometry x) q a β ρ A.model.Δ A.model.M) ∧
    ∀ᵐ x ∂A.law, ∃ C : ℝ, 0 < C ∧ MovingSlabs (A.model.geometry x)
      (fun n => liveNames A.model.layout x (A.model.layout.slab x (q^n)))
      (fun n => liveNames A.model.layout x (badNames A.model.layout q a β ρ n x)) q a β ρ C :=
  exists_windows A.model intUp intUp_spec (A.rate.mono fun _ hx i hi => (hx i hi).2) A.pos

/-- A full true intercept slab generates the sample by strictly rank-decreasing parents. -/
theorem slab_ranks : ∃ q : ℝ, 1 < q ∧ ∀ᵐ x ∂A.law, ∃ n : ℕ,
    let S := liveNames A.model.layout x (A.model.layout.slab x (q^n))
    let p := (A.model.layout.sample x).rulerRule
    (∀ i, RulerSeed.Reached S p i) ∧ ∃ r, RulerSeed.RulerRanks S p r := by
  obtain ⟨q, a, β, ρ, hq, -, -, -, hP, hW⟩ := A.windows
  refine ⟨q, hq, ?_⟩
  filter_upwards [hW] with x hx
  obtain ⟨C, -, D⟩ := hx
  exact seed_ranks A.model x D (hP x)

theorem ranks : ∀ᵐ x ∂A.law, ∃ S : Finset (A.model.layout.line x),
    let p := (A.model.layout.sample x).rulerRule
    (∀ i, RulerSeed.Reached S p i) ∧ ∃ r, RulerSeed.RulerRanks S p r := by
  obtain ⟨q, -, H⟩ := A.slab_ranks
  filter_upwards [H] with x hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨_, hn⟩

/-- Definitionally the literal `ChartClosure29.Ruler (A.model.layout.sample x)`; clients
which only need ranks or finite dimension need not import arithmetic descent. -/
theorem ruler : ∀ᵐ x ∂A.law, ∃ S : Finset (A.model.layout.line x), ∀ i,
    RulerSeed.Reached S (A.model.layout.sample x).rulerRule i :=
  A.ranks.mono fun _ ⟨S, hS, _⟩ => ⟨S, hS⟩

theorem finiteDim : ∀ᵐ x ∂A.law, FiniteDimensional ℝ (A.model.layout.sample x).rulerFlex :=
  A.ruler.mono fun _ ⟨_, hS⟩ => RulerBridge.finiteDimensional_of_supported hS le_rfl

/-- The same actual slab supplies ranks, four-parent trees, both coordinates in the
seed field, and the dimension bound for the full (not just bounded) scalar flex space. -/
theorem seed_package : ∃ q : ℝ, 1 < q ∧ ∀ᵐ x ∂A.law, ∃ n : ℕ,
    (A.model.layout.sample x).SeedFacts (liveNames A.model.layout x (A.model.layout.slab x (q^n))) := by
  obtain ⟨q, hq, H⟩ := A.slab_ranks
  refine ⟨q, hq, ?_⟩
  filter_upwards [H] with x hx
  obtain ⟨n, hS, hr⟩ := hx
  let D := A.model.layout.sample x
  have hm : RulerBridge.Marked D.edge (fun i => (D.coeff i).1) (fun i => (D.coeff i).2)
      (fun e => (D.pos e).1) (fun e => (D.pos e).2) := fun e k => A.model.meet x e e.property k
  exact ⟨n, hS, hr, fun i => RulerBridge.nonempty_built_of_reached hm (hS i),
    RulerBridge.seedField_fg _ _ _, fun i => RulerBridge.mem_seedField hm (hS i),
    RulerBridge.finiteDimensional_of_supported hS le_rfl,
    RulerBridge.finrank_le_card_of_supported hS le_rfl⟩

end Prepared
end Erdos101.Ordinary29
