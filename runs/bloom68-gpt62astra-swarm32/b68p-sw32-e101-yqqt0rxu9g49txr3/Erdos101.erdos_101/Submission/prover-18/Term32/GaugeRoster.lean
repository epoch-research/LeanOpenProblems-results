import Submission.TerminalCells32
import Submission.Term32.GaugeTransport

/-! Consumer of the deterministic gauge in the integer-cell roster. This file is optional:
-/

open NumberField MeasureTheory Erdos101.TerminalCells
namespace Erdos101.GaugeTransport

variable {K d V I Ω : Type*} [Field K] [NumberField K] [Fintype d] [DecidableEq d]
  [AddCommGroup V] [Module K V] [MeasurableSpace Ω] {μ : Measure Ω}
  {P : Finset (FinitePlace K)} {g : Gauge K d P}

abbrev RosterTransport (L : Roster Ω I) (μ : Measure Ω) (g : Gauge K d P)
    (C : Ω → Chart K d V I P) : Prop :=
  ∀ z, ∀ᵐ x ∂μ, ∀ i j k, L.Triple (L.T z x) 0 i j k → ∀ a b : Kˣ,
    g.localNorm (C (L.T z x)) k = (a : K) • g.localNorm (C (L.T z x)) i +
      (b : K) • g.localNorm (C (L.T z x)) j →
    ∃ s ∈ g.menu, ∃ t ∈ g.menu, g.localNorm (C x) (L.parent z x k) =
      ((a : K) * s) • g.localNorm (C x) (L.parent z x i) +
      ((b : K) * t) • g.localNorm (C x) (L.parent z x j)


theorem Gauge.Sound.roster_transport_of_forward (hg : g.Sound V V I I) (L : Roster Ω I)
    (C : Ω → Chart K d V I P)
    (hr : ∀ z, ∀ᵐ x ∂μ, ∃ r : Rechart (C x) (C (L.T z x)) (L.parent z x).symm (L.active x),
      Function.Bijective r.full)
    (hv : ∀ᵐ x ∂μ, L.Valid x) (hn : ∀ᵐ x ∂μ, ∀ i, L.active x i → (C x).Genuine i) :
    RosterTransport L μ g C := by
  intro z
  filter_upwards [hr z, hv, hn] with x hx hxV hxN
  obtain ⟨r, hf⟩ := hx
  intro i j k h
  exact hg.of_forward r hf (fun i => (hxV.active_shift z i).mp) hxN i j k h.left h.right h.out


end Erdos101.GaugeTransport
