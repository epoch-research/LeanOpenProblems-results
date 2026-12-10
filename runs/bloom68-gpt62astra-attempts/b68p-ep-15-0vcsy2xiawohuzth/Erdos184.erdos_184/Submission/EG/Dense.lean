import Submission.EG.Clients
import Submission.EG.Clusters
import Submission.EG.Switching
import Submission.EG.Shadows
import Submission.EG.Route
import Submission.EG.Cost

/-! # Retiring a positive fraction of the vertices of a locally dense graph -/
open SimpleGraph Filter
open scoped Classical
universe u
namespace Research184

theorem dense_retire : ∀ᶠ t : ℕ in atTop,
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (T : Finset V),
    t^1000 ≤ Fintype.card V → Fintype.card V ≤ t^1001 → Fintype.card V ≤ 6*T.card →
    (∀ v ∈ T, t^980 ≤ G.degree v) →
    ∃ (B : Finset V) (J : SimpleGraph V), B ⊆ T ∧ Fintype.card V ≤ 100*B.card ∧
      Retires G J B ∧ Good J (50 * Fintype.card V) := by
  filter_upwards [find_clusters.{u}, banks.{u}, find_shadow.{u}, route_paths.{u}]
    with t hclusters hbanks hshadow hroute
  intro V _ G T hmin hmax hT hdeg
  obtain ⟨q, C, hC⟩ := hclusters G T hmin hmax hT hdeg
  choose U hUC hUsize hswitch using fun i => hbanks G (C i) ((C i).card_le_univ.trans hmax)
    (hC.2.2.1 i).1 (hC.2.2.1 i).2
  obtain ⟨B, F, hBT, hB, hsize, hF⟩ := hshadow G T q C U hmin hmax hC (fun i => ⟨hUC i, hUsize i⟩)
  obtain ⟨k, P, hP⟩ := exists_clientSystem (inside G B)
  obtain ⟨L, hL⟩ := hroute G T B q C U F hmax hC (fun i => ⟨hUC i, hswitch i⟩) hB hF k P hP
  obtain ⟨J, hJ, hpay⟩ := pay_clients G B k P L hP hL
  exact ⟨B, J, hBT, hsize, hJ, hpay⟩

end Research184
