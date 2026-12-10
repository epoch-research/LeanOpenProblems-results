import Submission.Proof.PhysicalSeedCore
import Submission.Proof.PhysicalSeedSource
import Submission.Proof.PhysicalSeedModel

/-! # The compact physical front end
The field-free `Input` is a MatchedSlice presentation on exactly the scalar
coordinates of the purchased surviving pins. `Input.calibrate_slice` works on
any matched slice on those rows. `physical_front_end` also returns such a
slice, positive calibration, and the original germ-matched RealJet. -/
namespace Audit104.PhysicalSeed
noncomputable section
open Finset HeightCalibrate Physical Reading MatchedSlice Nonstationary SeedAmplify
open scoped Classical Audit104.MatchedSlice Audit104.JetDeform Audit104.SliceLine

def seedPrice (B r : ℕ) := if h : 0 < B ∧ 0 < r then (seed_budget h.1 r h.2).choose else 0

theorem seedPrice_nonneg (B r : ℕ) : 0 ≤ seedPrice B r := by
  rw [seedPrice]; split
  · rename_i h; exact (seed_budget h.1 r h.2).choose_spec.1
  · exact le_rfl

variable {scale : ℝ} (W : Located scale) {B : ℕ} (P : Parent W.slots B) (o : W.table.sites) (r : ℕ)

structure Input where
  seeds : Finset ℂ
  cost : (arity seeds : ℝ) ≤ seedPrice B r * (W.table.pins.card:ℝ)^((r:ℝ)⁻¹)
  gates : ∀ p ∈ used W.slots.slots (remaining P), Built MateGate.menu (survivingTable P) seeds (2*(r-1)) p
  coords : Programs W.slots (remaining P) o seeds (coordCost (2*(r-1)))

theorem make_input (hB : 0 < B) (small : (lost P).card ≤ exceptionCap B W.table.pins.card) (ho : o ∈ remaining P)
    (hr : 0 < r) : Nonempty (Input W P o r) := by
  have pos := And.intro hB hr
  obtain ⟨S,hS,c,run⟩ := (seed_budget hB r hr).choose_spec.2 P small
  obtain ⟨coords⟩ := programs W.slots ho hS run
  exact ⟨⟨S,by simpa only [seedPrice,dif_pos pos] using c,run,coords⟩⟩

variable {W P o r}
namespace Input
variable (K : Input W P o r)

/-- In fact *all* distinct surviving pairs move on the same field. -/
theorem moves {δ : Derivation ℚ ℂ ℂ} (extD : ∀ z, δ z = complexVelocity W.jet.D z) (M : K.coords.Slice δ)
    {e f : W.table.sites} (he : e ∈ remaining P) (hf : f ∈ remaining P) (ne : e ≠ f) :
    M.dt (HeightCalibrate.D ((K.coords.reading M).site e) ((K.coords.reading M).site f)) ≠ 0 :=
  K.coords.moves M extD he hf (W.detected e.property f.property (fun h => ne (Subtype.ext h)))

/-- Parent reuse, not a new call to the parent optimizer after seeing the
slice. The inequalities now concern the very field in which the chart rows
vanish, with no assumption that its ordinary mark fixes every complex scalar. -/
theorem calibrate_slice (robust : Robust P) (small : (lost P).card ≤ exceptionCap B W.table.pins.card)
    {δ : Derivation ℚ ℂ ℂ} (extD : ∀ z, δ z = complexVelocity W.jet.D z) (M : K.coords.Slice δ) :
    Nonempty (Calibrated B W.slots.slots (remaining P) (K.coords.reading M)) := by
  obtain ⟨e,he,f,hf,ne⟩ := one_lt_card.mp (two_sites P small)
  exact robust _ small _ _ (K.coords.good M) (K.coords.anchored M)
    (moving_of_derivative M.dt he hf (K.moves extD M he hf ne))

end Input

/-- Concrete client, bundled to keep the field, jet, reading and prices together. -/
structure Result (W : Located scale) {B : ℕ} (P : Parent W.slots B) (o : W.table.sites) (r : ℕ)
    (δ : Derivation ℚ ℂ ℂ) extends Input W P o r where
  model : coords.Slice δ
  calibration : Calibrated B W.slots.slots (remaining P) (coords.reading model)

/-- The robust parent, the canonical admissible deletion, and a surviving
reference site can all be frozen before even asking for a depth. Budget,
degree and depth are independent of the number of pins. -/
theorem uniform_front (ε : ℝ) (pos : 0 < ε) : ∃ B > 0, ∃ N : ℕ, ∀ {scale : ℝ} (W : Located scale),
    N ≤ W.table.pins.card → ε*(W.table.pins.card:ℝ)^2 ≤ W.table.sites.card →
    ∃ P : Parent W.slots B, Robust P ∧ (lost P).card ≤ exceptionCap B W.table.pins.card ∧
      ∃ o ∈ remaining P, ∃ δ : Derivation ℚ ℂ ℂ, (∀ z, δ z = complexVelocity W.jet.D z) ∧
        ∀ r : ℕ, 0 < r → Nonempty (Result W P o r δ) := by
  obtain ⟨B,hB,n,parent⟩ := robust_first ε pos
  obtain ⟨m,admitCut⟩ := admissible hB
  refine ⟨B,hB,max n m,?_⟩; intro scale W large mass
  obtain ⟨P,robust⟩ := parent W.table W.slots ((le_max_left ..).trans large) mass
  have small := admitCut P ((le_max_right ..).trans large)
  obtain ⟨o,ho,_,_,_⟩ := one_lt_card.mp (two_sites P small)
  obtain ⟨δ,extD⟩ := exists_complex_velocity W.jet.D
  refine ⟨P,robust,small,o,ho,δ,extD,?_⟩; intro r hr
  obtain ⟨K⟩ := make_input W P o r hB small ho hr
  obtain ⟨M⟩ := K.coords.exists_slice δ
  obtain ⟨O⟩ := K.calibrate_slice robust small extD M
  exact ⟨⟨K,M,O⟩⟩

/-- Entry point from collapsing templates. `n` is the trimmed numerical pin
count; the requested lower bound and ordinary readout scale are arbitrary. -/
theorem physical_front_end (dense : Patterns.DenseCollapsingTemplates) :
    ∃ ε > (0:ℝ), ∃ B > 0, ∀ N : ℕ, ∀ scale > (0:ℝ), ∃ W : Located scale,
      N ≤ W.table.pins.card ∧ ε*(W.table.pins.card:ℝ)^2 ≤ W.table.sites.card ∧
      ∃ P : Parent W.slots B, Robust P ∧ (lost P).card ≤ exceptionCap B W.table.pins.card ∧
        ∃ o ∈ remaining P, ∃ δ : Derivation ℚ ℂ ℂ, (∀ z, δ z = complexVelocity W.jet.D z) ∧
          ∀ r : ℕ, 0 < r → Nonempty (Result W P o r δ) := by
  obtain ⟨ε,pos,buy⟩ := dense_located dense
  obtain ⟨B,hB,n,run⟩ := uniform_front ε pos
  refine ⟨ε,pos,B,hB,?_⟩; intro N scale hs
  obtain ⟨W,large,mass⟩ := buy (max N n) scale hs
  exact ⟨W,(le_max_left ..).trans large,mass,run W ((le_max_right ..).trans large) mass⟩

end
end Audit104.PhysicalSeed
