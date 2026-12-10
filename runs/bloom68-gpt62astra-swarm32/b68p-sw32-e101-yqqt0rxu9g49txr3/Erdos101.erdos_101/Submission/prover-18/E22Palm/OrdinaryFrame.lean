import Submission.OrdinaryRosterAPI29
import Submission.E22Palm.Core

/-! # The frozen ordinary-model interface supplies all Palm inputs

The active graph and counting first moments here come from `OrdinaryModel.layout`, without any
extra hypothesis about a Palm observer, placeholder coordinates, or the labels' ergodicity.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Erdos101.Ordinary29.OrdinaryModel
open LinePalm
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Site Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (O : OrdinaryModel lattice μ)

def observers : Observers Ω μ where
  shift n k x := ((n,k) : Site) +ᵥ x
  zero := zero_vadd Site
  add n k u j x := (add_vadd ((n,k) : Site) (u,j) x).symm
  preserving n k := O.preserving (n,k)

def roster {L : Ω → Set ℕ} (M : NameMove (Γ := Site) L) : Roster O.observers ℕ where
  perm n k := M.perm (n,k)
  meas _ _ i := (M.joint i).comp (measurable_const.prodMk measurable_id)
  zero := M.zero
  add n k u j x i := (M.add (n,k) (u,j) x i).symm

def active {L : Ω → Set ℕ} (M : NameMove (Γ := Site) L) (hm : ∀ i, MeasurableSet {x | i ∈ L x}) :
    Locus (labelled O.observers (O.roster M)) where
  carrier := {p | p.2 ∈ L p.1}
  meas := measurableSet_setOfPred.mpr <| measurable_from_prod_countable_left fun i =>
    measurableSet_setOfPred.mp (hm i)
  cov n k p := M.live (n,k) p.1 p.2

/-- No padding of geometric data: both loci, old→new permutations and every active read are
literally those of the ordinary model. -/
def frame : EventFrame O.observers (O.roster O.lineMove) (O.roster O.eventMove) where
  lines := O.active O.lineMove O.layout.hline
  events := O.active O.eventMove O.layout.hevent
  m p := O.layout.m p.1 p.2
  b p := O.layout.b p.1 p.2
  t p := (O.layout.pos p.1 p.2).1
  y p := (O.layout.pos p.1 p.2).2
  edge s p := O.layout.edge p.1 p.2 s
  m_meas := measurable_from_prod_countable_left O.layout.hm
  b_meas := measurable_from_prod_countable_left O.layout.hb
  t_meas := measurable_from_prod_countable_left fun i => (O.layout.hpos i).fst
  y_meas := measurable_from_prod_countable_left fun i => (O.layout.hpos i).snd
  edge_meas s := measurable_from_prod_countable_left fun e => O.layout.hedge e s
  slope n k p := O.m_cov (n,k) p.1 p.2
  intercept n k p hp := by
    rw [mul_comm (n : ℝ)]; exact O.b_cov (n,k) p.1 p.2 hp
  time n k p hp := congrArg Prod.fst (O.pos_cov (n,k) p.1 p.2 hp)
  ordinate n k p hp := congrArg Prod.snd (O.pos_cov (n,k) p.1 p.2 hp)
  parent_active s p hp := O.layout.live p.1 p.2 hp s
  slot s n k p hp := O.edge_cov (n,k) p.1 p.2 hp s

omit [StandardBorelSpace Ω] [AddAction Site Ω] [IsProbabilityMeasure μ] in
/-- The bridge between the physical finite roster and product-counting mass. -/
theorem prod_count_eq_integral_card {S : Set (Ω × ℕ)} (hS : MeasurableSet S) (names : Ω → Finset ℕ)
    (hf : Integrable (fun ω => ((names ω).card : ℝ)) μ)
    (hn : ∀ ω, Prod.mk ω ⁻¹' S = (names ω : Set ℕ)) :
    (μ.prod Measure.count) S = ENNReal.ofReal (∫ ω, ((names ω).card : ℝ) ∂μ) := by
  rw [Measure.prod_apply hS, ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ => Nat.cast_nonneg _)]
  simp only [hn, Measure.count_apply_finset, ENNReal.ofReal_natCast]

theorem frame_unit_mass : (μ.prod Measure.count) O.frame.unitMarks =
    ENNReal.ofReal (∫ ω, ((O.layout.cell ω).card : ℝ) ∂μ) := by
  apply prod_count_eq_integral_card O.frame.measurableSet_unitMarks _ O.integrable_cell
  intro ω
  ext j
  exact (O.layout.mem_cell (x := ω) (e := j)).symm

theorem frame_line_finite : (μ.prod Measure.count) (strip O.frame.b ∩ O.frame.lines.carrier) ≠ ∞ := by
  let S : Set (Ω × ℕ) := {p | p.2 ∈ O.layout.slab p.1 1}
  have hS : MeasurableSet S := measurableSet_setOfPred.mpr <|
    measurable_from_prod_countable_left (measurable_finset_iff.mp (O.layout.measurable_slab 1))
  have hf : Integrable (fun x => ((O.layout.slab x 1).card : ℝ)) μ := by
    simpa only [Nat.cast_one] using O.finite_first 1
  have h := prod_count_eq_integral_card hS _ hf (fun _ => rfl)
  apply ne_top_of_le_ne_top (h ▸ ENNReal.ofReal_ne_top) (measure_mono ?_)
  intro p hp
  apply (O.layout.mem_slab (x := p.1) (R := 1) (i := p.2)).mpr
  have hb : 0 ≤ O.frame.b p ∧ O.frame.b p < 1 := hp.1
  exact ⟨hp.2,(abs_of_nonneg hb.1).trans_le hb.2.le⟩

/-- Direct lattice interface: the only argument is the actual ordinary model. -/
theorem exists_thinning : Nonempty (O.frame.Thinning O.frame.unitMarks) := by
  apply O.frame.unit_thinning O.frame_line_finite <;> rw [O.frame_unit_mass]
  · exact (ENNReal.ofReal_pos.mpr O.positive_cell).ne'
  · exact ENNReal.ofReal_ne_top

end Erdos101.Ordinary29.OrdinaryModel
