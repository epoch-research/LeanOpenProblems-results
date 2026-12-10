import Submission.Proof713.Seq713

/-! # Thinning extremal graphs to critical density -/

open Filter SimpleGraph
open scoped Classical Topology

namespace Erdos713.AliasThin

/-- Every edge count up to the extremal number is realized on the same vertex set. -/
private theorem realize_edges (N e : ℕ) (he : e ≤ extremalNumber N Alias.HFin) :
    ∃ G : SimpleGraph (Fin N), Alias.H.Free G ∧ G.edgeFinset.card = e := by
  have hH : Alias.H ≠ ⊥ := ne_bot_iff_exists_adj.mpr
    ⟨Alias.pt (.a 0), Alias.ln (.w 0), by simp⟩
  obtain ⟨G, d, hG⟩ := exists_isExtremal_free (V := Fin N) hH
  have hd : d = fun x y ↦ Classical.propDecidable (G.Adj x y) := Subsingleton.elim _ _
  subst d
  have hcard := card_edgeFinset_of_isExtremal_free hG
  rw [Fintype.card_fin, ← Alias.extremal_fin] at hcard
  have hle : e ≤ G.edgeFinset.card := he.trans_eq hcard.symm
  obtain ⟨s, hs, hsize⟩ := Finset.exists_subset_card_eq (Nat.sub_le G.edgeFinset.card e)
  refine ⟨G.deleteEdges s, fun h ↦ hG.1 (h.trans (.of_le (G.deleteEdges_le s))), ?_⟩
  rw [edgeFinset_deleteEdges, Finset.card_sdiff_of_subset hs, hsize, Nat.sub_sub_self hle]

/-- A lower asymptotic bound of `√2` on extremal density is enough to attain `√2`
by edge deletion, with no upper bound on the unthinned extremal densities. -/
theorem exists_critical {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (lo : ∀ a : ℝ, a < Real.sqrt 2 → ∀ᶠ k in atTop,
      a < 2 * (extremalNumber (n k) Alias.HFin : ℝ) / ((n k : ℝ) * Real.sqrt (n k))) :
    ∃ G : (k : ℕ) → SimpleGraph (Fin (n k)), (∀ k, Alias.H.Free (G k)) ∧
      Tendsto (fun k => Seq.density (G k)) atTop (𝓝 (Real.sqrt 2)) := by
  let d (k : ℕ) : ℝ := ((n k : ℝ) * Real.sqrt (n k)) / 2
  let ex (k : ℕ) := extremalNumber (n k) Alias.HFin
  let cap (k : ℕ) := ⌊Real.sqrt 2 * d k⌋₊
  choose G hf hsize using fun k ↦ realize_edges (n k) (min (ex k) (cap k)) (min_le_left ..)
  refine ⟨G, hf, ?_⟩
  have hN : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hd : Tendsto d atTop atTop :=
    (hN.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp hN)).atTop_div_const (by norm_num)
  have hcap : Tendsto (fun k ↦ (cap k : ℝ) / d k) atTop (𝓝 (Real.sqrt 2)) :=
    (tendsto_nat_floor_mul_div_atTop (Real.sqrt_nonneg 2)).comp hd
  have norm_eq (k : ℕ) (u : ℝ) : u / d k = 2 * u / ((n k : ℝ) * Real.sqrt (n k)) := by
    simp only [d, div_div_eq_mul_div, mul_comm u 2]
  have hden (k : ℕ) : Seq.density (G k) = min ((ex k : ℝ) / d k) ((cap k : ℝ) / d k) := by
    rw [Seq.density, Fintype.card_fin, hsize, Nat.cast_min,
      min_div_div_right (show 0 ≤ d k by dsimp [d]; positivity), norm_eq]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [lo a ha, (tendsto_order.mp hcap).1 a ha] with k h₁ h₂
    rw [hden, lt_min_iff]
    exact ⟨by rwa [norm_eq], h₂⟩
  · intro b hb
    filter_upwards [(tendsto_order.mp hcap).2 b hb] with k hk
    rw [hden]
    exact (min_le_right ..).trans_lt hk

end Erdos713.AliasThin
