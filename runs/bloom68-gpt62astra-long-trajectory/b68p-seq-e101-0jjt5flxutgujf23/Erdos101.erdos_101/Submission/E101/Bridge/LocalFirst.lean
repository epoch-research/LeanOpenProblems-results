import Submission.E101.Bridge.LocalCover

/-! # Choosing the first paid run from the same fixed-rate entrance

The slack and the halo expectation are paid *before* choosing `s` or the
finite catalogue. Nothing in the choices refers to a field, prime or crop.
The endpoint is reusable for every deterministic radius and center. -/
namespace E101.Bridge.Local
open Camera Process Weld MeasureTheory Filter Finset
open scoped Classical ENNReal
noncomputable section

structure FirstRates (m : ℕ) (gap a B loss : ℝ) where
  D : ℕ
  port : 4 ≤ (D:ℝ)*gap
  ε : ℝ
  ε_pos : 0 < ε
  β : ℝ
  β_pos : 0 < β
  η : ℝ
  η_pos : 0 < η
  cutoff : η ≤ 1/32
  names : (m:ℝ)*ε ≤ a
  slack : (Patch.areaFactor D:ℝ)*(B*(m*ε)+η) < a^2*((1-η)/64)
  budget : 9*(Patch.haloFactor D:ℝ)*β ≤ η*loss^2

def firstRates (m : ℕ) {gap a B loss : ℝ} (hg : 0 < gap) (ha : 0 < a) (hB : 0 ≤ B) (hl : 0 < loss) :
    FirstRates m gap a B loss := by
  apply Classical.choice
  let D := ⌈4/gap⌉₊; have port : 4 ≤ (D:ℝ)*gap := (div_le_iff₀ hg).mp (Nat.le_ceil _)
  obtain ⟨w,hw,η,hη,cutoff,slack⟩ := Patch.exists_slack_rates (B := B) ha D
  let ε := min a w / ((m:ℝ)+1)
  have hε : 0 < ε := div_pos (lt_min ha hw) (by positivity)
  have small : (m:ℝ)*ε ≤ min a w := calc
    _ ≤ ((m:ℝ)+1)*ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
    _ = _ := by dsimp [ε]; field_simp
  let β := η*loss^2/(9*(Patch.haloFactor D:ℝ))
  have pos : (0:ℝ) < 9*(Patch.haloFactor D:ℝ) := by simp [Patch.haloFactor]; positivity
  refine ⟨⟨D,port,ε,hε,β,div_pos (mul_pos hη (pow_pos hl _)) pos,η,hη,cutoff,
    small.trans (min_le_left ..),?_,?_⟩⟩
  · apply lt_of_le_of_lt _ slack; gcongr; exact small.trans (min_le_right ..)
  · dsimp [β]; rw [mul_div_cancel₀ _ pos.ne']

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} {m : ℕ} {k : Subfield ℝ} [Countable k] {L : Law k μ gap X m}
  {A a B loss : ℝ} {s : ℕ}

/-- Off a set of probability at most `loss` there is a paid complete crop
in the actual sample. Its atlas is `hz.atlas C`, with exactly the matrix
and readout specified by `hz.atlas_read`. -/
theorem FirstRates.event (t : FirstRates m gap a B loss) (d : Data L A a B t.ε t.β s) (hg : 0 < gap)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hl : 0 < loss) (o : Weld.Tile) {R : ℕ} (hr : 0 < R) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1-loss ≤ μ.real E ∧ ∀ᵐ z ∂μ, z ∈ E →
      let H := square o (R+Patch.halo t.D R)
      d.At z ∧ ∃ P, Complete (X z) gap A s H P ∧
        P.Run A s (d.cut H z) d.r d.N d.e t.D R t.η ∧ P.Paid s (d.cut H z) o R t.D t.η loss := by
  obtain ⟨E,mE,pE,good⟩ := d.paid_event t.η_pos hl t.β_pos.le t.D R o t.budget
  refine ⟨E,mE,pE,?_⟩; filter_upwards [good] with z good pass
  obtain ⟨hz,paid⟩ := good pass
  obtain ⟨P,C⟩ := exists_complete hz.valid hg hz.loc A d.hs (square o (R+Patch.halo t.D R))
  exact ⟨hz,P,C,hz.run C ha hB t.port hr t.η_pos t.cutoff t.names t.slack,paid _ C⟩

/-- First side and finite catalogue; `exists_data` with the same rates can
then be used again with *new* tolerances for the second catalogue. -/
theorem first_and_reuse (L : Law k μ gap X m) (hg : 0 < gap) (hb : Breadth.Broad (Breadth.ofChart L) (m-1))
    (hA : 2 ≤ A) (hl : 0 < loss) : ∃ a > (0:ℝ), ∃ B > (0:ℝ),
    (∀ ε > (0:ℝ), ∀ β > (0:ℝ), ∀ᶠ s : ℕ in atTop, Nonempty (Data L A a B ε β s)) ∧
    ∃ t : FirstRates m gap a B loss, ∀ᶠ s : ℕ in atTop, Nonempty (Data L A a B t.ε t.β s) := by
  obtain ⟨a,ha,B,hB,prod⟩ := exists_data L hg hb hA
  let t := firstRates m hg ha hB.le hl
  exact ⟨a,ha,B,hB,prod,t,prod _ t.ε_pos _ t.β_pos⟩

end
end E101.Bridge.Local
