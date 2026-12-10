import Submission.Basic

/-! Adding isolated vertices preserves freeness of a graph without isolated vertices. -/
noncomputable section
namespace Erdos571Proof.RootedPowerLower
open Classical SimpleGraph

variable {V W X : Type*} {H : SimpleGraph W} {G : SimpleGraph V}

/-- A copy of a graph without isolated vertices in a padded graph uses only old vertices. -/
theorem free_map (hH : ∀ v, ∃ u, H.Adj v u) (hfree : H.Free G) (f : V ↪ X) :
    H.Free (G.map f) := by
  rintro ⟨g⟩
  have hrange (v : W) : ∃ u, f u = g v := by
    obtain ⟨w,hw⟩ := hH v
    have h := g.toHom.map_rel hw
    obtain ⟨u,u',hu,hv,hu'⟩ := (SimpleGraph.map_adj f G _ _).mp h
    exact ⟨u,hv⟩
  choose g' hg' using hrange
  have hinj : Function.Injective g' := by
    intro v w h
    apply g.injective
    change g v = g w
    simpa only [hg'] using congrArg f h
  have hadj {v w : W} (h : H.Adj v w) : G.Adj (g' v) (g' w) := by
    obtain ⟨u,u',hu,hv,hw⟩ := (SimpleGraph.map_adj f G _ _).mp (g.toHom.map_rel h)
    have huv : u = g' v := f.injective (hv.trans (hg' v).symm)
    have huw : u' = g' w := f.injective (hw.trans (hg' w).symm)
    simpa only [huv,huw] using hu
  exact hfree ⟨{ toHom := { toFun := g', map_rel' := hadj }, injective' := hinj }⟩

/-- Edge count is unchanged by an injective placement, including isolated padding. -/
theorem edgeCount_map [Fintype V] (f : V ↪ X) : (G.map f).edgeSet.ncard = G.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_map]
  exact Set.ncard_image_of_injective _ f.sym2Map.injective

/-- A finite free host of order at most `n` provides a lower bound for `ex(n,H)`. -/
theorem edgeCount_le_extremal_of_card_le [Fintype V] (hH : ∀ v, ∃ u, H.Adj v u)
    (hfree : H.Free G) {n : ℕ} (hn : Fintype.card V ≤ n) :
    G.edgeSet.ncard ≤ SimpleGraph.extremalNumber n H := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hn :
    Fintype.card V ≤ Fintype.card (Fin n))
  have h := SimpleGraph.card_edgeFinset_le_extremalNumber (free_map hH hfree f)
  have hc : (G.map f).edgeSet.ncard = (G.map f).edgeFinset.card := by
    simpa only [SimpleGraph.coe_edgeFinset] using Set.ncard_coe_finset (G.map f).edgeFinset
  rw [Fintype.card_fin,← hc,edgeCount_map f] at h
  exact h

end Erdos571Proof.RootedPowerLower
