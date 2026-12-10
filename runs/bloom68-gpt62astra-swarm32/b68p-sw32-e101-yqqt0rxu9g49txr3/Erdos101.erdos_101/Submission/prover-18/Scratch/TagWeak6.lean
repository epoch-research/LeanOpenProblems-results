import Submission.Scratch.TagLine6
import Submission.Scratch.KSpectrumWeak6

/-! # The empirical weak law of the actual closed slot window

The partial slot-indexed registry is transported by the very same name permutation as the
ordinary physical model. No fake values on inactive indices, or any matching between slots,
are required to produce the counting kernel used for compact weak convergence.
-/
noncomputable section
open Set Function MeasureTheory Filter
open scoped Topology
namespace Erdos101.Ordinary29.OrdinaryModel
open KRoster

variable {Ω A : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] (D : OrdinaryModel (AddMonoidHom.id Plane) P)
  [MeasurableSpace A]
  {g : Ω → ℕ → A} {m : A → ℝ} (j : Fin 4) (hg : ∀ i, Measurable (g · i))

theorem slotRows_live_iff (z : Plane) (x : Ω) (i : ℕ) :
    (D.slotRows j g hg).active (z +ᵥ x) (D.lineMove.perm z x i) ↔ (D.slotRows j g hg).active x i := by
  change _ ∧ _ ↔ _ ∧ _
  rw [D.lineMove.live]
  exact and_congr_right fun hi ↦ by rw [D.slot_cov z x i hi]

def slotEquiv (z : Plane) (x : Ω) :
    (D.slotRows j g hg).Active x ≃ (D.slotRows j g hg).Active (z +ᵥ x) :=
  (D.lineMove.perm z x).subtypeEquiv (fun i ↦ (D.slotRows_live_iff j hg z x i).symm)

variable [MetricSpace A] [BorelSpace A] [CompactSpace A]

theorem slotRows_law (hm : Continuous m)
    (hs : ∀ x i, i ∈ D.layout.line x → D.layout.slot x i = j → m (g x i) = D.layout.m x i)
    (hc : ∀ t : Plane, ∀ᵐ x ∂P, D.SlotCovAt j g t x) :
    StripErgodic.Law P (D.slotRows j g hg).REAL_KERNEL m := by
  apply (D.slotRows j g hg).law_compact hm (D.slotRows_finite j hg) (D.slotRows_first j hg)
  intro t
  filter_upwards [hc t] with x hx
  refine ⟨D.slotEquiv j hg t x, fun i ↦ ⟨hx i i.prop.1 i.prop.2,?_⟩⟩
  change D.layout.b _ (D.lineMove.perm t x i) = D.layout.b x i + m (g x i)*t.1-t.2
  rw [hs x i i.prop.1 i.prop.2]
  exact D.b_cov t x i i.prop.1

theorem ae_slot_clamped_weak [ErgodicVAdd Plane Ω P] (hm : Continuous m)
    (hs : ∀ x i, i ∈ D.layout.line x → D.layout.slot x i = j → m (g x i) = D.layout.m x i)
    (hc : ∀ t : Plane, ∀ᵐ x ∂P, D.SlotCovAt j g t x)
    (W : ℕ → Ω → Finset ℕ) (hW : ∀ n x i, i ∈ W n x ↔
      (i ∈ D.layout.line x ∧ D.layout.slot x i = j) ∧ |D.layout.b x i| ≤ (n : ℝ)) :
    ∀ᵐ x ∂P, Tendsto (fun n ↦ (D.slotRows j g hg).clampedWindowEmpirical W n x) atTop
      (𝓝 ((D.slotRows j g hg).clampedWindowSpectrum (D.slotRows_law j hg hm hs hc))) := by
  let : MeasurableConstVAdd Plane Ω := ⟨fun t ↦ (D.preserving t).measurable⟩
  exact (D.slotRows j g hg).ae_tendsto_clampedWindowEmpirical (D.slotRows_finite j hg)
    (D.slotRows_law j hg hm hs hc) W hW

end Erdos101.Ordinary29.OrdinaryModel
