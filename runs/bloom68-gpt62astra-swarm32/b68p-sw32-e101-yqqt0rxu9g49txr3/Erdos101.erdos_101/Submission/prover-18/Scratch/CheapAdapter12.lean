import Submission.Scratch.SlabPairMean12
import Submission.Scratch.PairOrdinary20
/-! Finite mean for the native closed-square pair count. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Erdos101.ClosedPairMean
open Ordinary29 PairAperture.Ordinary
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {O : OrdinaryModel (AddMonoidHom.id Plane) P}
  {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {m : A → ℝ} {k : B → ℝ}
  {j l : Fin 4} (L : Lane O j m) (J : Lane O l k)

lemma count_eq (x : Ω) : unitCount L J x = ∑' p, (hit O j l x 0).indicator (fun _ => (1:ℝ≥0∞)) p := by
  have eq : PairAperture.hits (L.names x (fun _ => ())) (J.names x (fun _ => ())) m k 0 = hit O j l x 0 := by
    ext p
    change (_ ∧ _ ∧ PairCross.cross (m (L.lab x p.1)) (k (J.lab x p.2)) _ _ - 0 ∈ _) ↔ _ ∧ _ ∧ cross _ _ _ _ - 0 ∈ _
    apply and_congr_right; intro h; apply and_congr_right; intro h'
    rw [L.slope _ _ h.1 h.2, J.slope _ _ h'.1 h'.2]; rfl
  exact congrArg (fun s : Set (ℕ×ℕ) => ∑' p, s.indicator (fun _ => (1:ℝ≥0∞)) p) eq

/-- Finite *unweighted* closed-window first moment; any marks whatsoever whose unary
empiricals tend to finite deterministic measures on these radii suffice. -/
theorem native_closed_mean_of_weak
    {K₁ K₂ : Type*} [MeasurableSpace K₁] [TopologicalSpace K₁] [OpensMeasurableSpace K₁]
    [MeasurableSpace K₂] [TopologicalSpace K₂] [OpensMeasurableSpace K₂]
    (hjl : j ≠ l) {q : Ω → ℕ → ℕ → K₁} {q' : Ω → ℕ → ℕ → K₂}
    {μ : FiniteMeasure K₁} {μ' : FiniteMeasure K₂}
    (h : ∀ᵐ x ∂P, Tendsto (β := FiniteMeasure K₁) (fun n =>
      ⟨(rad O.M n).toNNReal⁻¹ • ∑ i ∈ slotSlab O j (rad O.M n) x, Measure.dirac (q x n i), inferInstance⟩) atTop (𝓝 μ))
    (h' : ∀ᵐ x ∂P, Tendsto (β := FiniteMeasure K₂) (fun n =>
      ⟨(rad O.M n).toNNReal⁻¹ • ∑ i ∈ slotSlab O l (rad O.M n) x, Measure.dirac (q' x n i), inferInstance⟩) atTop (𝓝 μ')) :
    (∫⁻ x, unitCount L J x ∂P) ≠ ∞ := by
  simp_rw [count_eq L J]; apply lintegral_count_ne_top O hjl (a := (μ.mass+1)*((1+|O.M|)*2)) (b := (μ'.mass+1)*((1+|O.M|)*2)) (by positivity) (by positivity)
  filter_upwards [h,h'] with x hx hx'
  filter_upwards [event_card_le (rad_pos O.M) hx,event_card_le (rad_pos O.M) hx'] with n hn hn'
  change ((slotSlab O j _ x).card:ℝ) ≤ _ ∧ ((slotSlab O l _ x).card:ℝ) ≤ _
  simpa only [rad, mul_assoc] using And.intro hn hn'
end Erdos101.ClosedPairMean
