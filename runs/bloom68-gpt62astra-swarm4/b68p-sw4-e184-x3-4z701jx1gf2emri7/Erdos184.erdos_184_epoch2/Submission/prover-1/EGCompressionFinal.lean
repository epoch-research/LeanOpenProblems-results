import Submission.CompressCharge
import Submission.CompressSchedule
import Submission.CompressOracleBridge
import Submission.EGBanksDense

/-! # A uniform compression bound from dense-bank packings -/

namespace Erdos184.Local
open Finset

/-- Pull back the compressed packing, schedule its routes, and charge the old banks. -/
theorem liftEstimate_of_denseLocal {V : Type*} [Fintype V] {C T₀ : ℕ} (hD : DenseLocal V C T₀) :
    LiftEstimate V (16*C) (max T₀ 1024) := by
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

end Erdos184.Local

namespace Erdos184.EG
universe u

/-- The compression coefficient and threshold are uniform over all finite vertex types. -/
theorem exists_compresses : ∃ C T₀ : ℕ, ∀ {U : Type u} [Fintype U], Compresses U C T₀ := by
  obtain ⟨Td, hd⟩ := denseBound_48.{u}
  refine ⟨max 4 (16 * 48), max 1024 (max Td 1024), ?_⟩
  intro U _
  exact compresses_of_lift (Local.liftEstimate_of_denseLocal (denseLocal_of_denseBound (hd (V := U))))

end Erdos184.EG
