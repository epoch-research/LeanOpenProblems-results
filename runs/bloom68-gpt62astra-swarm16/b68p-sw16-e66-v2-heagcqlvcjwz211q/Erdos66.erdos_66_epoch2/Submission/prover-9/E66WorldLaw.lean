import Submission.E66World
import Submission.E66Sampler
import Submission.Arcsine

/-! # The single global probability law on optional palettes -/

noncomputable section
namespace Erdos66.World
open Window Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory Real
open scoped Erdos66.Sampler
variable (G : Erdos66.World)

abbrev tileBase (v : Raw) : ℕ := v.top * G.U v.era

/-- The product of the target marginal and the reciprocal unthinned density.
In all sufficiently late relevant tiles the cap in `q` is inactive. -/
def wanted (v : Raw) : ℝ := (G.scale v.era : ℝ) * Density.weight (G.tileBase v)

def uncapped (v : Raw) : ℝ := Fintype.card (G.Palette v) * G.wanted v

def q (v : Raw) : ℝ := min 1 (G.uncapped v)

lemma wanted_nonneg (v : Raw) : 0 ≤ G.wanted v :=
  mul_nonneg (Nat.cast_nonneg _) (Density.weight_nonneg _)

lemma uncapped_nonneg (v : Raw) : 0 ≤ G.uncapped v :=
  mul_nonneg (Nat.cast_nonneg _) (G.wanted_nonneg v)

lemma q_mem (v : Raw) : G.q v ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (G.uncapped_nonneg v),min_le_left ..⟩

lemma q_le_uncapped (v : Raw) : G.q v ≤ G.uncapped v := min_le_right ..

/-- Single active color's marginal. -/
def marginal (v : Raw) := G.q v / (Fintype.card (G.Palette v) : ℝ)

lemma marginal_nonneg (v : Raw) : 0 ≤ G.marginal v := div_nonneg (G.q_mem v).1 (Nat.cast_nonneg _)

lemma marginal_eq_of_uncapped {v : Raw} (h : G.uncapped v ≤ 1) : G.marginal v = G.wanted v := by
  rw [marginal, q, min_eq_right h, uncapped, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Coordinate law on the optional palette of `v`. -/
abbrev coordLaw (v : Raw) : Measure (Option (G.Palette v)) :=
  (Sampler.draw (α := G.Palette v) (G.q v) (G.q_mem v)).toMeasure

/-- Global product measure on all raw vertices. -/
abbrev μ : Measure G.Ω := Sampler.law G.Palette G.q G.q_mem

lemma μ_eq : G.μ = infinitePi G.coordLaw := rfl

lemma μ_some (v : Raw) (k : G.Palette v) : G.μ.real {ω | ω v = some k} = G.marginal v :=
  Sampler.atom _ _ _ _ _

lemma μ_none (v : Raw) : G.μ.real {ω | ω v = none} = 1 - G.q v := Sampler.atom _ _ _ _ _

lemma μ_pair {v w : Raw} (h : v ≠ w) (k : G.Palette v) (l : G.Palette w) :
    G.μ.real {ω | ω v = some k ∧ ω w = some l} = G.marginal v * G.marginal w :=
  Sampler.atom_pair _ _ _ h _ _

@[simp] lemma coordLaw_none (v : Raw) : (G.coordLaw v).real {none} = 1 - G.q v := by
  simp [coordLaw, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Sampler.mass, ENNReal.toReal_ofReal (sub_nonneg.mpr (G.q_mem v).2)]

@[simp] lemma coordLaw_isSome (v : Raw) : G.coordLaw v {o | o.isSome} = ENNReal.ofReal (G.q v) := by
  have hs : {o : Option (G.Palette v) | o.isSome} = ({none} : Set (Option (G.Palette v)))ᶜ := by
    ext o; cases o <;> simp
  rw [hs, ← ofReal_measureReal (measure_ne_top (G.coordLaw v) _),
    probReal_compl_eq_one_sub (measurableSet_singleton _), G.coordLaw_none, sub_sub_cancel]

end Erdos66.World
