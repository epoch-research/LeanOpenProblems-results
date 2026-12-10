import Submission.E101.Camera.ChartChange
import Submission.E101.Linear.BundleErgodic

/-! # One deterministic rank on the existing ergodic extension

The rank test is a countable disjunction of Borel basis tests. Its invariance
uses the common parent transport, not invariance of a chosen tuple of flags.
There is no further conditioning, and hence no loss of the parent marginal.
-/
namespace E101.Camera
open Process Periods Periods.CodeGraph Periods.Crop Stationary MeasureTheory Module Submodule Function
noncomputable section
variable {k : Subfield ℝ} [Countable k] {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {Z : Ω → Base} {r : ℕ}

structure ParentGood (k : Subfield ℝ) (r : ℕ) (gap : ℝ) (z : Base) : Prop where
  valid : Valid gap z.1
  closed : ClosedIn k (edges (parent z.1)) z.1.vel
  ranked : Ranked k r z

/-- This hypothesis is on the full `Code × Bits` factor. Equivariance of
only the masked code would not compare the path gauges of its parents. -/
def ParentFactor (Z : Ω → Base) (μ : Measure Ω) : Prop :=
  ∀ g : Cell, ∀ᵐ z ∂μ, Z (g +ᵥ z) = reroot g (Z z)

theorem exists_basis_rank (erg : Bundle.ErgodicLaw μ) (hg : 0 < gap) (mZ : Measurable Z) (equiv : ParentFactor Z μ)
    (good : ∀ᵐ z ∂μ, ParentGood k r gap (Z z)) : ∃ m ≤ r, ∀ᵐ z ∂μ, ∃ b : Fin m → Flag, BasisTest k (raw (Z z)) b := by
  let P (z : Ω) (d : ℕ) := ∃ b : Fin d → Flag, BasisTest k (raw (Z z)) b
  have mp d : Measurable fun z => P z d := .exists fun b => measurable_basisTest (fun i => (measurable_raw i).comp mZ) b
  obtain ⟨n,mn,hn⟩ := countable_choice P mp
  have test (z : Ω) (h : ParentGood k r gap (Z z)) : P z (n z) := by
    apply hn; refine ⟨finrank k (NameSpan k (usedCol (Z z))), (basisTest_iff ..).mpr ?_⟩
    rw [raw_span]; exact ⟨h.ranked.finite,rfl⟩
  have inv (g : Cell) : n ∘ (g +ᵥ ·) =ᵐ[μ] n := by
    have := (pairInvariant_iff_z2 μ).mp erg.toPairInvariant
    filter_upwards [good,(measurePreserving_vadd g μ).quasiMeasurePreserving.tendsto_ae good,equiv g] with z hx hy he
    change ParentGood k r gap (Z (g +ᵥ z)) at hy
    have rx := ((basisTest_iff ..).mp (test _ hx)).2
    have ry := ((basisTest_iff ..).mp (test _ hy)).2
    rw [he] at ry hy
    obtain ⟨a,_,step⟩ := parent_step hx.valid hg hx.closed g hy.ranked
    have eqn := step_span step
    change n (g +ᵥ z) = n z; rw [← rx,← ry,← eqn,LinearEquiv.finrank_map_eq]
  obtain ⟨m,hm⟩ := erg.ae_eq_const mn (inv _) (inv _)
  have both : ∀ᵐ z ∂μ, m ≤ r ∧ P z m := by
    filter_upwards [good,hm] with z h he
    change n z = m at he; rw [← he]
    have hr := ((basisTest_iff ..).mp (test _ h)).2; rw [raw_span] at hr
    exact ⟨hr ▸ h.ranked.bound,test _ h⟩
  exact ⟨m,both.exists.choose_spec.1,both.mono fun _ h => h.2⟩

end
end E101.Camera
