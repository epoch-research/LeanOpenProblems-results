import Submission.InvDeficit
import Submission.InvLiftLimit
import Submission.InvPruneLimit

namespace Inv713
open SimpleGraph Finset Filter
open scoped Classical Topology
noncomputable section

/-- At the critical density the graph contains an almost-mass-preserving full blowup. -/
theorem inv_end {ι : Type*} {l : Filter ι} (n : ι → ℕ)
    (G : (i : ι) → SimpleGraph (Fin (n i))) (r : ℕ) (hr : 0 < r) (hn : Tendsto n l atTop)
    (hm : Tendsto (fun i ↦ (mass (G i) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt r)))
    (hmom : Tendsto (fun i ↦ ((heavySum (G i) (invL (n i)) : ℝ) + lowSquares (G i) (invL (n i))) /
      (n i : ℝ)^2) l (𝓝 0))
    (hK : ∀ᶠ i in l, ∀ x v, (G i).Adj x v → h (G i) (invL (n i)) x v ≤ invK (n i))
    (hno : ∀ᶠ i in l, ∀ Q : Finset (Fin (n i)), Q.card = r + 1 →
      ¬rich (G i) (good (G i) (invL (n i)) r (invS (n i))) (invB (n i)) 5 Q)
    (hdis : ∀ᶠ i in l, (invCliques (G i) (good (G i) (invL (n i)) r (invS (n i)))
      (invB (n i)) r : Set (Finset (Fin (n i)))).PairwiseDisjoint id) :
    ∃ (m : ι → ℕ) (D : (i : ι) → SimpleGraph (Fin (m i))),
      Tendsto (fun i ↦ ((r^2 * mass (D i) : ℕ) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt r)) ∧
      ∀ᶠ i in l, (liftG (D i) r).IsContained (G i) ∧ r * m i ≤ n i := by
  let U i := good (G i) (invL (n i)) r (invS (n i))
  let R i := restrict (G i) (U i)
  let C i := invCliques (G i) (U i) (invB (n i)) r
  obtain ⟨hF,hR⟩ := inv_prune_limit n G r hr hn hm hmom hK hno
  have hE := deficit_limit_fin n G R U (fun i ↦ invB (n i)) r (.of_forall fun _ ↦ le_rfl) hn hF hR
  obtain ⟨hM,hC⟩ := inv_lift_limit n R C r hr hn
    (.of_forall fun _ _ hx ↦ (mem_invCliques.mp hx).1) hdis hR hE
  refine ⟨fun i ↦ (C i).card, fun i ↦ clusterFinG (R i) (C i), hM, ?_⟩
  filter_upwards [hC] with i hi
  exact ⟨hi.1.mono_right (fun _ _ he ↦ he.1), hi.2⟩

end
end Inv713
