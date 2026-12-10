import Submission.E713.TrimBounds

/-! # High-degree trimming in the bounded `3/2` branch

Take actual extremizers on `Fin n` and isolate the vertices of degree above
`√n log(2n)^12`. Under `Bdd32` the negligible deletion cost preserves `Sharp`.
-/

namespace E713
open SimpleGraph Filter
noncomputable section

namespace TrimProof

open Classical in
private lemma extremizer (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), J.Free G ∧ G.edgeFinset.card = extremalNumber n J := by
  -- One edge of J suffices: the empty graph is then admissible at every order.
  have hJ : J ≠ ⊥ := ne_bot_iff_exists_adj.mpr
    ⟨.inl (.inl (0, 0)), .inr ((0, 0), 0), Or.inl rfl⟩
  obtain ⟨G, inst, hG⟩ := exists_isExtremal_free (V := Fin n) hJ
  have eqinst : inst = fun a b ↦ propDecidable (G.Adj a b) := Subsingleton.elim _ _
  subst inst
  exact ⟨G, hG.prop, by simpa only [Fintype.card_fin] using card_edgeFinset_of_isExtremal_free hG⟩

open Classical in
lemma trimmed_sharp {F : Hosts} (hb : Bdd32) (hf : Avoids F) (hs : Sharp F) : Sharp (trimmed F) := by
  obtain ⟨C, hC, bound⟩ := hb
  intro ε hε
  let t := ε / (16 * C)
  have ht : 0 < t := by dsimp [t]; positivity
  have hCt : 8 * C * t = ε / 2 := by dsimp [t]; field_simp; norm_num
  filter_upwards [hs (ε / 2) (by positivity), cost_small ⟨C, hC, bound⟩ hf ht] with n hlo hcost
  let E : ℝ := (F n).edgeFinset.card
  let T : ℝ := (trimmed F n).edgeFinset.card
  let N := (n : ℝ) ^ ((3 : ℝ) / 2)
  change (3 - ε / 2) * (n : ℝ) ^ 3 ≤ (2 * E) ^ 2 at hlo
  change E - T ≤ t * N at hcost
  change (3 - ε) * (n : ℝ) ^ 3 ≤ (2 * T) ^ 2
  have hE : E ≤ C * N := (edges_le_ext (hf n)).trans (bound n)
  have hTE : T ≤ E := Nat.cast_le.mpr (Finset.card_le_card (edgeFinset_mono (prune_le (F n) (cutoff n))))
  have hN : N ^ 2 = (n : ℝ) ^ 3 := by
    dsimp [N]; rw [rpow_three_halves (Nat.cast_nonneg n), mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have hsum : E + T ≤ 2 * (C * N) := by linarith only [hTE, hE]
  have hdiff : (2 * E) ^ 2 - (2 * T) ^ 2 ≤ ε / 2 * (n : ℝ) ^ 3 := calc
    _ = 4 * ((E - T) * (E + T)) := by ring
    _ ≤ 4 * ((t * N) * (2 * (C * N))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hcost hsum (by dsimp [E, T]; positivity) (by dsimp [N]; positivity)
    _ = (8 * C * t) * N ^ 2 := by ring
    _ = _ := by rw [hCt, hN]
  nlinarith only [hlo, hdiff]

end TrimProof

open TrimProof in
/-- The bounded extremal branch admits sharp, fine-degree hosts of the same orders. -/
theorem trim (hb : Bdd32)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (3 - ε) * (n : ℝ) ^ 3 ≤ (2 * (extremalNumber n J : ℝ)) ^ 2) :
    ∃ G : Hosts, Avoids G ∧ FineDeg G ∧ Sharp G := by
  choose F hf hE using extremizer
  refine ⟨trimmed F, trimmed_avoids hf, trimmed_fineDeg F, trimmed_sharp hb hf ?_⟩
  intro ε hε
  filter_upwards [hl ε hε] with n hn
  rwa [hE n]

end
end E713
