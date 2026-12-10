import Submission.NonFano.Compression
import Submission.NonFano.GadgetTrim
import Submission.NonFano.QuotLimits

/-! # Compressing and trimming a sequence of gadget-free graphs -/

namespace NonFano

open Filter SimpleGraph Topology

open scoped Classical in
private structure TrimBounds {n s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Q : SimpleGraph (Fin s)) (u : ℝ) : Prop where
  size_lo : 9 * s ≤ n
  size_hi : (n : ℝ) ≤ 9 * (s : ℝ) + 219 * u * n
  edge_lo : 81 * (Q.edgeFinset.card : ℝ) ≤ (G.edgeFinset.card : ℝ)
  edge_hi : (G.edgeFinset.card : ℝ) ≤ 81 * (Q.edgeFinset.card : ℝ) +
    30000 * u * n * Real.sqrt n + 9 * (n : ℝ) + 81 * 555 * (s : ℝ)
  excess_le : 729 * (TwinQuotient.excess Q 1 : ℝ) ≤ (TwinQuotient.excess G 9 : ℝ)

open scoped Classical in
/-- Compress at a positive order and charge the trimming cost to the upper edge bound. -/
private theorem exists_trimmed_at {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (hfree : Gadget.graph.Free G) (u : ℝ) (hu : 0 < u ∧ u ≤ 1 / 16)
    (hmax : ∀ w, (G.degree w : ℝ) ≤ 6 * Real.sqrt n)
    (hv : Favorite.degreeVariance G (3 * Real.sqrt n) ≤ 9 * u^3 * (n : ℝ)^2)
    (hf : Favorite.failureMass G ≤ 9 * u^2 * (n : ℝ)^2) :
    ∃ (s : ℕ) (Q : SimpleGraph (Fin s)), pattern.Free Q ∧ TrimBounds G Q u := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
  obtain ⟨s, R, hc, hs₁, hs₂, he₁, he₂, hx⟩ := Compression.exists_fin_sqrt G
    (Fintype.card_fin n) hn u hu.1 hu.2 (by rw [hw]; exact hmax w) hv hf
  obtain ⟨Q, hQR, hQ, htrim, hx'⟩ := Gadget.exists_pattern_free_trim_real R
    (fun h => hfree (h.trans hc))
  have heQR : Q.edgeFinset.card ≤ R.edgeFinset.card := Finset.card_le_card (edgeFinset_mono hQR)
  refine ⟨s, Q, hQ, ⟨hs₁, hs₂, ?_, ?_, ?_⟩⟩
  · exact_mod_cast (Nat.mul_le_mul_left 81 heQR).trans he₁
  · simp only [Fintype.card_fin] at htrim
    linarith only [he₂, htrim]
  · exact_mod_cast (Nat.mul_le_mul_left 729 hx').trans hx

private theorem pattern_free_empty : pattern.Free (⊥ : SimpleGraph (Fin 0)) := by
  rintro ⟨c⟩
  have h := Fintype.card_le_of_embedding c.toEmbedding
  norm_num [Fintype.card_sum] at h

open scoped Classical in
/-- A near-extremal gadget-free sequence with vanishing excess, degree variance,
and favorite-list failure mass has a pattern-free quotient sequence of order
asymptotic to `n/9`, normalized edge density tending to one, and vanishing
normalized codegree excess at one. -/
theorem exists_compressed_sequence {n : ℕ → ℕ} (G : ∀ t, SimpleGraph (Fin (n t)))
    [∀ t, DecidableRel (G t).Adj]
    (hn : Tendsto n atTop atTop) (hfree : ∀ t, Gadget.graph.Free (G t))
    (hmax : ∀ t w, ((G t).degree w : ℝ) ≤ 6 * Real.sqrt (n t))
    (hr : Tendsto (fun t => 2 * ((G t).edgeFinset.card : ℝ) /
      ((n t : ℝ) * Real.sqrt (n t))) atTop (𝓝 3))
    (he : Tendsto (fun t => (TwinQuotient.excess (G t) 9 : ℝ) / (n t : ℝ)^2) atTop (𝓝 0))
    (hv : Tendsto (fun t => Favorite.degreeVariance (G t) (3 * Real.sqrt (n t)) /
      (n t : ℝ)^2) atTop (𝓝 0))
    (hf : Tendsto (fun t => Favorite.failureMass (G t) / (n t : ℝ)^2) atTop (𝓝 0)) :
    ∃ (s : ℕ → ℕ) (Q : ∀ t, SimpleGraph (Fin (s t))),
      (∀ t, pattern.Free (Q t)) ∧ Tendsto s atTop atTop ∧
      Tendsto (fun t => (s t : ℝ) / ((n t : ℝ) / 9)) atTop (𝓝 1) ∧
      Tendsto (fun t => 2 * ((Q t).edgeFinset.card : ℝ) /
        ((s t : ℝ) * Real.sqrt (s t))) atTop (𝓝 1) ∧
      Tendsto (fun t => (TwinQuotient.excess (Q t) 1 : ℝ) / (s t : ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨u, hu, hcap, herr⟩ := QuotLimits.exists_error_scale hv hf
  have tail : ∀ᶠ t in atTop, ∃ (s : ℕ) (Q : SimpleGraph (Fin s)),
      pattern.Free Q ∧ TrimBounds (G t) Q (u t) := by
    filter_upwards [hn.eventually_gt_atTop 0, herr] with t hpos ht
    have hp : 0 < (n t : ℝ)^2 := by positivity
    exact exists_trimmed_at (G t) hpos (hfree t) (u t) (hcap t) (hmax t)
      ((div_le_iff₀ hp).mp ht.1) ((div_le_iff₀ hp).mp ht.2)
  -- Keep each trimmed graph paired with its order; use the empty graph before T.
  obtain ⟨T, hT⟩ := eventually_atTop.1 tail
  choose s Q hfreeQ hbounds using hT
  let C (t : ℕ) : Σ k : ℕ, SimpleGraph (Fin k) :=
    if h : T ≤ t then ⟨s t h, Q t h⟩ else ⟨0, ⊥⟩
  have C_tail (t : ℕ) (h : T ≤ t) : C t = ⟨s t h, Q t h⟩ := dif_pos h
  have freeC (t : ℕ) : pattern.Free (C t).2 := by
    by_cases h : T ≤ t
    · rw [C_tail t h]
      exact hfreeQ t h
    · rw [show C t = ⟨0, ⊥⟩ from dif_neg h]
      exact pattern_free_empty
  have bounds : ∀ᶠ t in atTop, TrimBounds (G t) (C t).2 (u t) := by
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [C_tail t ht]
    exact hbounds t ht
  refine ⟨fun t => (C t).1, fun t => (C t).2, freeC, ?_⟩
  exact QuotLimits.quotient_limits hn hu hr he
    (bounds.mono fun _ h => h.size_lo) (bounds.mono fun _ h => h.size_hi)
    (bounds.mono fun _ h => h.edge_lo) (bounds.mono fun _ h => h.edge_hi)
    (.of_forall fun _ => Nat.cast_nonneg _) (bounds.mono fun _ h => h.excess_le)

end NonFano
