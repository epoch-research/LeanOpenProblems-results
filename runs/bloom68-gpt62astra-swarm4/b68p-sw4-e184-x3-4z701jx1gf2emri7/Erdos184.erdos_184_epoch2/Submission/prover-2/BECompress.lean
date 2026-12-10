import Submission.CompressOracleBridge
import Submission.CompressSchedule
import Submission.CompressCharge

/-! Derive the compression oracle by routing and charging a pulled packing. -/

namespace Erdos184.BackupIntegration
open Local Finset

private theorem liftEstimate_of_denseLocal {V : Type*} [Fintype V] {C T₀ : ℕ}
    (hD : DenseLocal V C T₀) : LiftEstimate V (16*C) (max T₀ 1024) := by
  classical
  intro T hT k b U R supp coreLoop loop rSupp exp size cores away mass weak p q0
  have ht : 1024 ≤ T := (le_max_right _ _).trans hT
  have h₀ : T₀ ≤ T := (le_max_left _ _).trans hT
  let q : PulledPacking p.stars.R2 U p.owners.W p.f q0 := pullPacking
    (fun v h => loop v (p.stars.sub h)) (fun x y h => rSupp x y (p.stars.sub h))
    p.safe.edge_inj p.safe.no_loop (fun x _ y _ => p.safe.mates x y) q0
  obtain ⟨batch⟩ := schedulePulled (b := b) q ht p.owners.sub
    (fun i v hv => (card_le_card (route_neighbors_mono Subset.rfl (subset_univ U) v)).trans
      (p.stars.degree i v hv)) size exp
  exact routedPackingCharge hD h₀ ht supp coreLoop loop exp size cores away mass weak p q0 q batch

/-- A dense cost bound supplies the large-peak compression oracle. -/
theorem compresses {V : Type*} [Fintype V] {C To : ℕ} (hD : EG.DenseBound V C To) :
    EG.Compresses V (max 4 (16*C)) (max 1024 (max To 1024)) :=
  EG.compresses_of_lift (liftEstimate_of_denseLocal (EG.denseLocal_of_denseBound hD))

end Erdos184.BackupIntegration
