import Submission.BoundedPaths
import Submission.ClosePaths
import Submission.ColorLayers
import Submission.DenseCapacities
import Submission.DFSSplitter
import Submission.ThinSelector

/-! # Linear cycle decomposition in one large dense expanding region

Three sparse connector colors close bounded-end paths. The unused connector edges
are still biclique-free, so the hereditary sparse estimate pays for them linearly.
The constant in the result is independent of the ambient thinning scale.
-/

namespace E184

/-- A bounded-ends path oracle works on every subgraph of a graph on `v`. -/
theorem pathOracle_of_isGraph {v : Nodes} {e : Edges} (hg : IsGraph v e) :
    ColorLayers.PathOracle v e := by
  intro f hf
  obtain ⟨ps, hTile, hp, hn, hload⟩ := exists_bounded_paths (show IsGraph v f from
    fun {_ _} h => hg (hf h))
  exact ⟨ps, hTile, fun p hp' =>
    let ⟨⟨hn, hl, _⟩, hh⟩ := hp p hp'
    ⟨hn, hl, fun _ h => hh _ (List.mem_toFinset.mp h)⟩,
    hn, fun x => (sum_pathEndsAt_eq_counts ps x).trans_le (hload x)⟩

namespace Dense

set_option exponentiation.threshold 1024

open DenseCapacities

/-- One fixed coefficient, uniform in the base `b` and global cardinal bound `w`.
In particular a disjoint family pays for its total support, not once for each
copy of the ambient vertex set. -/
theorem single_core : ∃ K : ℕ, ∀ (v : Nodes) (e : Edges) (w b h : ℕ),
    IsGraph v e → Expand v e h → 2 ≤ v.card → v.card ≤ w → B ≤ b → w ≤ b^1001 →
    b^997 ≤ h → HasParts e (K * v.card) := by
  classical
  obtain ⟨β, A, hβ, hβ', hA, hfree⟩ := noBiclique_uniform_hereditarySparse T (by decide)
  obtain ⟨Ks, hsparse⟩ := sparse_hasParts hβ hβ' hA
  refine ⟨6 + Ks, ?_⟩
  intro v e w b h hg hexp htwo hcard hb hw hh
  obtain ⟨hh4, hm, _, hr⟩ := basic_bounds hb hh
  obtain ⟨R, hR, hF, χ, hroute⟩ := exists_thin_routes v e hg htwo hcard hexp hm hr hh4
    (rank_budget_sq hb hw hh) (by decide : 2 ≤ T) (thin_tolerance hb)
    (thin_edge_probability hb hw) (thin_color_probability hb hw)
  let e0 := e \ R
  have hg0 : IsGraph v e0 := fun {_ _} h => hg (Finset.mem_sdiff.mp h).1
  have hgR : IsGraph v R := fun {_ _} h => hg (hR h)
  obtain ⟨ps, hTile, hgood, hM, hload⟩ := exists_color_layer_paths χ hg0 (pathOracle_of_isGraph hg0)
  have hspace : 2 * (6 * v.card) * D b w ≤ b^950 * t0 b := by
    have hs := thin_space hb hw (length_le hb hw) (Nat.mul_le_mul_left 6 hcard)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hs
  obtain ⟨used, hus, hclose, _⟩ := close_paths χ ps hg0 hgR Finset.disjoint_sdiff.symm
    hroute (fun a ha =>
      let ⟨hn, hl, hv, hc⟩ := hgood a ha
      ⟨hn, hl, fun z hz => ⟨hv (List.mem_toFinset.mpr hz), hc z hz⟩⟩) hTile hM hload
    (show 1 ≤ b^950 from Nat.pow_pos ((by decide : 0 < B).trans_le hb))
    (show b^950+2+15 ≤ t0 b by have := thin_degree_lt hb; omega) hspace
  have hgr : IsGraph v (R \ used) := fun {_ _} h => hgR (Finset.mem_sdiff.mp h).1
  have hrest := hsparse v (R \ used) hgr ((hfree v R hF).mono Finset.Subset.rfl Finset.sdiff_subset)
  have hd : Disjoint (e0 ∪ used) (R \ used) := by
    apply Finset.disjoint_left.mpr
    intro q hq hrq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_sdiff.mp hrq).1
    · exact (Finset.mem_sdiff.mp hrq).2 hq
  have he : (e0 ∪ used) ∪ (R \ used) = e := by
    dsimp only [e0]
    ext q
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases h : q ∈ R
    · have hqe := hR h
      tauto
    · have : q ∉ used := fun hqu => h (hus hqu)
      tauto
  simpa only [he, add_mul] using hasParts_union hclose hrest hd

end Dense
end E184
