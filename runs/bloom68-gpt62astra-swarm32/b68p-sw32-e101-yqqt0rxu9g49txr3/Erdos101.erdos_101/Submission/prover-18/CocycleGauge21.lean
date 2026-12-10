import Submission.SyncGauge21
import Submission.CocycleRepair21

/-! The final atlas is for the actual overlay cocycle, even if multiplication
holds only almost everywhere. The exact two-bin cut below may be supplied by
either actual arithmetic producer. -/
noncomputable section
namespace E101PhysicalChart21
open Set Function Filter MeasureTheory NumberField Erdos101.Ordinary29 E101QuotChart24 E101Minimal24 E101Kernel24
open E101OrdinaryDust21
open scoped Topology ENNReal MatrixGroups E101Minimal24 E101Ord24
variable {K : Type*} [Field K] {d r : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Site Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (O : OrdinaryModel lattice μ)
  [NumberField K] [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [AddAction Site X]
  {ν : Measure X} [IsProbabilityMeasure ν] (N : OrdinaryModel lattice ν)
  (C : Site → X → PGL(r,K)) (u : X → ℕ → Fin r → K) (loc : Ω → X × Flat K (Fin r) d)

local instance : MeasurableSpace (Module.Basis (Fin d) K (Fin d → K)) := ⊤

theorem fixed_atLoc_of_cut_ae [ErgodicVAdd Site Ω μ]
    (hC : ∀ g, Measurable (C g)) (mulC : ∀ g h, ∀ᵐ x ∂ν, C (g+h) x = C g (h +ᵥ x) * C h x)
    (hu : ∀ i, Measurable (u · i)) (move : ∀ᵐ x ∂ν, MovesAt N C u x)
    (hd : 0 < d) (hN : NoFlat (source N).T C ν d) (hloc : Measurable loc)
    (hπ : MeasurePreserving (Prod.fst ∘ loc) μ ν)
    (ht : ∀ g, loc ∘ (fun y => g +ᵥ y) =ᵐ[μ] qStep (source N).T C d g ∘ loc)
    (hs : ∀ᵐ y ∂μ, ∀ R : ℝ, O.layout.slab y R = N.layout.slab (loc y).1 R)
    (hl : ∀ᵐ y ∂μ, O.layout.line y ⊆ N.layout.line (loc y).1)
    (hp : ∀ g, ∀ᵐ y ∂μ, ∀ i ∈ O.layout.line y, O.lineMove.perm g y i = N.lineMove.perm g (loc y).1 i)
    (cut : ExactCut O (atLoc u loc)) :
    FixedFrame (μ := μ) (fun g y => quotientChange C g (loc y)) := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  apply fixedFrame_of_global
  exact E101OrdinaryWindow19.global_of_ergodic <| synchronized O _ _ (measurable_atLoc u loc hu hloc)
    (fun g => (quotientChange_measurable C g (hC g)).comp hloc) (movesAt_atLoc N O C u loc move hπ ht hl hp)
    (quotient_mul_base_ae C loc mulC hπ ht) cut
    (fun _ hθ => dust_atLoc_ae N C O u loc hC mulC hu move hd hN hloc hπ ht hs hθ) (by norm_num)

end E101PhysicalChart21
