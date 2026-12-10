import Submission.Layers
import Submission.Transversal

/-!
# A divergent repair budget forcing four-colorability

Invert the certificate-size bounds to make a single budget that can be tested at
each stage. This inversion needs no monotonicity of the bounds.
-/

namespace Erdos74Proof

open Filter SimpleGraph

private def threshold (k : ℕ) : ℕ := max k (certBound k (layerLength k))

/-- A budget small enough on each range of certificate sizes. -/
noncomputable def budget (n : ℕ) : ℕ := sInf {k : ℕ | n ≤ threshold k}

lemma tendsto_budget : Tendsto budget atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro k
  let m := (Finset.range k).sup threshold
  refine ⟨m + 1, fun n hn ↦ ?_⟩
  have hne : {i : ℕ | n ≤ threshold i}.Nonempty :=
    ⟨n, show n ≤ max n (certBound n (layerLength n)) from le_max_left ..⟩
  have hmem : n ≤ threshold (budget n) := Nat.sInf_mem hne
  by_contra! hlt
  have hle : threshold (budget n) ≤ m := Finset.le_sup (Finset.mem_range.mpr hlt)
  omega

private lemma budget_le {k n : ℕ} (hn : n ≤ certBound k (layerLength k)) : budget n ≤ k :=
  Nat.sInf_le (hn.trans (le_max_right ..) : n ≤ threshold k)

lemma colorable_of_budget {V : Type*} (G : SimpleGraph V)
    (h : ∀ s : Finset V, LocalRepair G s (budget s.card)) : G.Colorable 4 := by
  have hloc (k : ℕ) (s : Finset V) (hs : s.card ≤ certBound k (layerLength k)) :
      LocalRepair G s k := by
    obtain ⟨F, hF, hc⟩ := h s
    exact ⟨F, hF.trans (budget_le hs), hc⟩
  choose F hF hshort using fun k ↦ shortEven_after_repairs G k (layerLength k) (hloc k)
  exact colorable_of_transversals G F hF hshort

end Erdos74Proof
