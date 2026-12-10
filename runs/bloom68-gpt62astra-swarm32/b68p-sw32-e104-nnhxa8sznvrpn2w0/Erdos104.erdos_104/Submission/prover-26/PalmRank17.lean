import Submission.PalmSteps17
import Submission.RankBits17

/-!
# Rank-code interface for Manhattan step Palm

`Rank.exists_step_system` starts from a stationary `Code` law with a.e. slot
successors/predecessors, positive mark density and finite expected Manhattan
jump cost. It produces the step Palm probability, its invertible p.m.p. step,
and a measurable signed lattice increment. The increment is recovered from
the edge tile, not from the shift's effect on a possibly periodic code.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace Erdos104.Stationary.Palm.Rank

/-- A raw nonzero displacement (not taken modulo a finite square). -/
abbrev Jump := Role × {d : Grid // d ≠ 0} × Role

def marks (_ : Role) : Set Code := {x | Marked x 0}

def jumps : Tiles Code Role Jump where
  src := Prod.fst
  dst := fun j => j.2.2
  disp := fun j => j.2.1.val
  event := fun j => {x | Next x (0,j.1) (j.2.1.val,j.2.2)}

private theorem measurable_bit (u : Grid) (k : Key) : MeasurableSet {x : Code | x u k = true} := by
  have h : Measurable fun x : Code => x u k := (measurable_pi_apply k).comp (measurable_pi_apply u)
  exact h (measurableSet_singleton true)

theorem measurable_marks (l : Role) : MeasurableSet (marks l) := measurable_bit 0 .mark

theorem measurable_jumps (j : Jump) : MeasurableSet (jumps.event j) :=
  measurable_bit 0 (.next j.1 (j.2.1.val - 0) j.2.2)

/-- The purely graph-theoretic input supplied on a single code. Distinct
sites exclude spatially zero jumps; acyclicity is not otherwise needed. -/
structure SlotMatching (x : Code) : Prop where
  endpoints : ∀ a b, Next x a b → Active x a ∧ Active x b ∧ a.1 ≠ b.1
  successor : ∀ a, Active x a → ∃! b, Next x a b
  predecessor : ∀ b, Active x b → ∃! a, Next x a b

theorem backward_event (x : Code) (j : Jump) :
    shift (-(jumps.disp j)) x ∈ jumps.event j ↔ Next x (-j.2.1.val,j.1) (0,j.2.2) := by
  change Next (shift (-j.2.1.val) x) .. ↔ _
  simp [move]

variable {μ : Measure Code} (stationary : ∀ u, MeasurePreserving (shift u) μ μ)

/-- Check both tagged partitions directly against the `RankBits17.Next` convention. -/
theorem matches_jumps {x : Code} (h : SlotMatching x) : jumps.Matches (Action.ofConf stationary) marks x := by
  constructor
  · intro l
    constructor
    · rintro ⟨i,d,j⟩ ⟨_,hn⟩
      exact (h.endpoints _ _ hn).1
    · intro hl
      obtain ⟨⟨d,j⟩,hn,hu⟩ := h.successor (0,l) hl
      have hd : d ≠ 0 := (h.endpoints _ _ hn).2.2.symm
      refine ⟨(l,⟨d,hd⟩,j),⟨rfl,hn⟩,?_⟩
      rintro ⟨i,⟨v,hv⟩,j'⟩ ⟨hil,hn'⟩
      change i = l at hil
      subst i
      have H : (v,j') = (d,j) := hu _ hn'
      cases H
      rfl
  · intro l
    constructor
    · intro j hj
      exact (h.endpoints _ _ ((backward_event x j).1 hj.2)).2.1
    · intro hl
      obtain ⟨⟨d,j⟩,hn,hu⟩ := h.predecessor (0,l) hl
      have hd : d ≠ 0 := (h.endpoints _ _ hn).2.2
      refine ⟨(j,⟨-d,neg_ne_zero.2 hd⟩,l),⟨rfl,(backward_event ..).2 ?_⟩,?_⟩
      · simpa only [neg_neg] using hn
      · rintro ⟨i,⟨v,hv⟩,j'⟩ ⟨hjl,hh⟩
        change j' = l at hjl
        subst j'
        have H : (-v,i) = (d,j) := hu _ ((backward_event ..).1 hh)
        have Hd : v = -d := by simpa using congrArg (fun b : Slot => -b.1) H
        have Hi : i = j := congrArg Prod.snd H
        subst i v
        rfl

def path : Subdivision jumps := manhattan (fun j => j.2.1.property)

abbrev Tag := StepRole Role path.inner

/-- Total expected Manhattan length sent from a site, summed over its slots. -/
noncomputable def jumpCost (μ : Measure Code) : ℝ≥0∞ := ∑' i, (taxiLength (jumps.disp i) : ℝ≥0∞) * μ (jumps.event i)

/-- Bridge to a sum over the full `Next` bit dictionary: displacement zero has zero cost. -/
theorem jumpCost_eq_raw : jumpCost μ = ∑' l : Role, ∑' d : Grid, ∑' j : Role,
    (taxiLength d : ℝ≥0∞) * μ {x | Next x (0,l) (d,j)} := by
  let w (l : Role) (d : Grid) (j : Role) := (taxiLength d : ℝ≥0∞) * μ {x | Next x (0,l) (d,j)}
  change (∑' e : Jump, w e.1 e.2.1.val e.2.2) = ∑' l, ∑' d, ∑' j, w l d j
  rw [ENNReal.tsum_prod (f := fun l (e : {d : Grid // d ≠ 0} × Role) => w l e.1.val e.2)]
  apply tsum_congr
  intro l
  rw [ENNReal.tsum_prod (f := fun (d : {d : Grid // d ≠ 0}) j => w l d.val j)]
  apply tsum_subtype_eq_of_support_subset (s := {d : Grid | d ≠ 0}) (f := fun d => ∑' j, w l d j)
  rintro d hd rfl
  simp [Function.mem_support, w, taxiLength] at hd

theorem jumpCost_eq_lintegral : jumpCost μ =
    ∫⁻ x, ∑' i, (jumps.event i).indicator (fun _ => (taxiLength (jumps.disp i) : ℝ≥0∞)) x ∂μ :=
  (lintegral_weighted_count _ measurable_jumps _).symm

theorem step_intensity [SFinite μ] (h : ∀ᵐ x ∂μ, SlotMatching x) :
    intensity μ (path.occurs (Action.ofConf stationary) marks) = jumpCost μ :=
  manhattan_intensity _ _ measurable_marks measurable_jumps (h.mono fun _ => matches_jumps stationary)

theorem mark_intensity : intensity μ marks = 3 * μ {x | Marked x 0} := by
  simp [intensity, marks, tsum_fintype, nsmul_eq_mul, Role]

/-- The normalized Palm law, the permuting step, and its geometric observable. -/
structure StepSystem (ν : ProbabilityMeasure (Code × Tag)) (T : (Code × Tag) ≃ᵐ (Code × Tag))
    (Δ : Code × Tag → Grid) : Prop where
  normalized : (ν : Measure _) = (jumpCost μ)⁻¹ • law μ (path.occurs (Action.ofConf stationary) marks)
  raw : (path.steps (Action.ofConf stationary)).Transport (Action.ofConf stationary)
    (path.occurs (Action.ofConf stationary) marks) T
  preserving : MeasurePreserving T (ν : Measure _) ν
  same_ae : ae (ν : Measure _) = ae (law μ (path.occurs (Action.ofConf stationary) marks))
  measurable_delta : Measurable Δ
  delta_on_tile : ∀ᵐ x ∂μ, ∀ i, x ∈ (path.steps (Action.ofConf stationary)).event i →
    Δ (x,(path.steps (Action.ofConf stationary)).src i) = (path.steps (Action.ofConf stationary)).disp i
  reroot : ∀ᵐ z ∂(ν : Measure _), taxiLength (Δ z) = 1 ∧ (T z).1 = shift (Δ z) z.1

/-- **Step Palm of a stationary rank code.** The only limit-law inputs are a.e.
slot matching, positive density at the origin and finite expected jump cost.
In particular no expected *squared* jump length or bounded multiplicity is used. -/
theorem exists_step_system [SFinite μ] (h : ∀ᵐ x ∂μ, SlotMatching x) (hmark : μ {x | Marked x 0} ≠ 0)
    (hcost : jumpCost μ ≠ ∞) :
    ∃ (ν : ProbabilityMeasure (Code × Tag)) (T : (Code × Tag) ≃ᵐ (Code × Tag)) (Δ : Code × Tag → Grid),
      StepSystem stationary ν T Δ := by
  let a := Action.ofConf stationary
  let A := path.occurs a marks
  let R := path.steps a
  have hj : ∀ᵐ x ∂μ, jumps.Matches a marks x := h.mono fun _ => matches_jumps stationary
  have hR : ∀ᵐ x ∂μ, R.Matches a A x := hj.mono fun _ => path.matches_steps a
  have mA := path.measurable_occurs a measurable_marks measurable_jumps
  have mR := path.measurable_steps a measurable_jumps
  obtain ⟨T,hT⟩ := path.transport a marks measurable_jumps hj
  obtain ⟨Δ,mΔ,hΔ⟩ := exists_observable a R mR hR 0 R.disp
  have hmass : intensity μ A = jumpCost μ := step_intensity stationary h
  have h0 : intensity μ A ≠ 0 := by
    refine (lt_of_lt_of_le ?_ (path.intensity_le a measurable_marks measurable_jumps hj)).ne'
    rw [mark_intensity]
    exact pos_iff_ne_zero.2 (mul_ne_zero (by norm_num) hmark)
  have hf : intensity μ A ≠ ∞ := hmass.trans_ne hcost
  let ν := probability μ A mA h0 hf
  have hν : ae (ν : Measure _) = ae (law μ A) := ae_probability mA h0 hf
  refine ⟨ν,T,Δ,⟨?_,hT,preserving_probability hT.preserving mA h0 hf,hν,mΔ,hΔ,?_⟩⟩
  · change (intensity μ A)⁻¹ • law μ A = (jumpCost μ)⁻¹ • law μ A
    rw [hmass]
  · rw [hν]
    apply ae_law_of_tiles a mA hR
    filter_upwards [hT.arrows, hΔ] with x ha hd i hi
    rw [hd i hi, ha.1 i hi]
    exact ⟨manhattan_unit _ a i,rfl⟩

end Erdos104.Stationary.Palm.Rank
