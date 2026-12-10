import Submission.Seq713

/-! Thinning extremal `Alias.H`-free graphs to the critical density. -/

open SimpleGraph Filter
open scoped Classical Topology

namespace Erdos713.AliasThin

/-- Keep up to `cap` edges of an extremal graph, without changing its vertices. -/
private lemma exists_capped (m cap : ℕ) :
    ∃ G : SimpleGraph (Fin m), Alias.H.Free G ∧
      G.edgeFinset.card = min (extremalNumber m Alias.HFin) cap := by
  have hH : Alias.H ≠ ⊥ := ne_bot_iff_exists_adj.mpr
    ⟨Alias.pt (.a 0), Alias.ln (.w 0), by simp⟩
  obtain ⟨X, _, hX⟩ := exists_isExtremal_free (V := Fin m) hH
  have hXcard : X.edgeFinset.card = extremalNumber m Alias.HFin := by
    simpa only [Fintype.card_fin, Alias.extremal_fin] using card_edgeFinset_of_isExtremal_free hX
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq
    (show min (extremalNumber m Alias.HFin) cap ≤ X.edgeFinset.card by
      rw [hXcard]; exact min_le_left _ _)
  refine ⟨X.deleteEdges ↑(X.edgeFinset \ s), fun h => hX.prop (h.mono_right (deleteEdges_le _)), ?_⟩
  rw [edgeFinset_deleteEdges, Finset.sdiff_sdiff_eq_self hs]
  exact hcard

/-- A lower limit of at least `√2` for the normalized extremal numbers gives an
`H`-free sequence whose densities converge to `√2` on the same vertex sets. -/
theorem exists_critical {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (lo : ∀ a : ℝ, a < Real.sqrt 2 → ∀ᶠ k in atTop,
      a < 2 * (extremalNumber (n k) Alias.HFin : ℝ) / ((n k : ℝ) * Real.sqrt (n k))) :
    ∃ G : (k : ℕ) → SimpleGraph (Fin (n k)), (∀ k, Alias.H.Free (G k)) ∧
      Tendsto (fun k => Seq.density (G k)) atTop (𝓝 (Real.sqrt 2)) := by
  let d (k : ℕ) : ℝ := (n k : ℝ) * Real.sqrt (n k) / 2
  let cap (k : ℕ) : ℕ := ⌊Real.sqrt 2 * d k⌋₊
  choose G hfree hcard using fun k => exists_capped (n k) (cap k)
  refine ⟨G, hfree, ?_⟩
  have hn' : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hd : Tendsto d atTop atTop :=
    (hn'.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp hn')).atTop_div_const (by norm_num)
  have hcap : Tendsto (fun k => (cap k : ℝ) / d k) atTop (𝓝 (Real.sqrt 2)) :=
    (tendsto_nat_floor_mul_div_atTop (Real.sqrt_nonneg 2)).comp hd
  have rescale (k : ℕ) (e : ℝ) : e / d k = 2 * e / ((n k : ℝ) * Real.sqrt (n k)) := by
    dsimp [d]; rw [div_div_eq_mul_div, mul_comm e 2]
  have hdensity (k : ℕ) : Seq.density (G k) =
      min ((extremalNumber (n k) Alias.HFin : ℝ) / d k) ((cap k : ℝ) / d k) := by
    have hd0 : 0 ≤ d k := by dsimp [d]; positivity
    rw [min_div_div_right hd0, ← Nat.cast_min, ← hcard k, rescale]
    simp only [Seq.density, Fintype.card_fin]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [lo a ha, (tendsto_order.mp hcap).1 a ha] with k hex hc
    rw [hdensity]
    exact lt_min (by simpa only [rescale] using hex) hc
  · intro b hb
    filter_upwards [(tendsto_order.mp hcap).2 b hb] with k hc
    exact (hdensity k).trans_le (min_le_right _ _) |>.trans_lt hc

end Erdos713.AliasThin
