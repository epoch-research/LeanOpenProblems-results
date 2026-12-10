import Submission.CompressCharge
import Submission.CompressSchedule
import Submission.CompressOracleBridge
import Submission.EGBankDense

/-! # A uniform compression oracle from the dense bound -/

namespace Erdos184.Local
open Finset

/-- Pull back the compressed packing, route its virtual links, and charge the
resulting batch using the dense bound on the remaining bank edges. -/
theorem liftEstimate_of_denseLocal {V : Type*} [Fintype V] {C T₀ : ℕ} (hD : DenseLocal V C T₀) :
    LiftEstimate V (16 * C) (max T₀ 1024) := by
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

namespace Erdos184.CompressDone
universe u

/-- A dense cost bound on `V` gives compression on `V` without an additional packing hypothesis. -/
theorem of_denseBound {V : Type u} [Fintype V] {C T₀ : ℕ} (h : EG.DenseBound V C T₀) :
    EG.Compresses V (max 4 (16 * C)) (max 1024 T₀) := by
  have hT : max 1024 (max T₀ 1024) = max 1024 T₀ := by omega
  simpa only [hT] using
    EG.compresses_of_lift (Local.liftEstimate_of_denseLocal (EG.denseLocal_of_denseBound h))

/-- Both the compression constant and the scale threshold are independent of the vertex type. -/
theorem uniform : ∃ C T₀ : ℕ, ∀ {V : Type u} [Fintype V], EG.Compresses V C T₀ := by
  obtain ⟨T₀, hd⟩ := DenseLocal.denseBound.{u}
  refine ⟨768, max 1024 T₀, ?_⟩
  intro V _
  exact of_denseBound (hd (V := V))

end Erdos184.CompressDone
