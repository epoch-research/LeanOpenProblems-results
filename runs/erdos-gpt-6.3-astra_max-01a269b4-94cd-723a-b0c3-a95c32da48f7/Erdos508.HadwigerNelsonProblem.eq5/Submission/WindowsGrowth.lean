import Submission.Model

/-! # Almost translation-invariant finite windows -/

noncomputable section
namespace HN.Harm
open Finset

/-- A polynomial bound rules out uniform exponential growth at every step. -/
private lemma exists_slow_growth (f : ℕ → ℕ) (d : ℕ) (h0 : 1 ≤ f 0)
    (hbound : ∀ n, f n ≤ (n + 1) ^ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, (f (n + 1) : ℝ) ≤ (1 + ε) * f n := by
  have h1 : 1 < 1 + ε := lt_add_of_pos_right _ hε
  have hp : 0 < 1 + ε := zero_lt_one.trans h1
  by_contra! h
  have hlower (n : ℕ) : (1 + ε) ^ n ≤ (f n : ℝ) := by
    induction n with
    | zero => rw [pow_zero]; exact_mod_cast h0
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih hp.le).trans (h n).le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt d h1).eventually (gt_mem_nhds (inv_pos.mpr hp)))
  have hlt := (div_lt_iff₀ (pow_pos hp (N + 1))).mp (hN _ (Nat.le_succ N))
  rw [pow_succ', inv_mul_cancel_left₀ hp.ne'] at hlt
  exact hlt.not_ge ((hlower N).trans (by exact_mod_cast hbound N))

/-- Translation injects the points lost from `P` into the new points of `Q`. -/
private lemma overlap_of_growth {P Q : Finset A} {ε : ℝ} {z : A}
    (hP : P.Nonempty) (hPQ : P ⊆ Q) (hcard : (Q.card : ℝ) ≤ (1 + ε) * P.card)
    (hz : ∀ t ∈ P, t + z ∈ Q) : 1 - ε ≤ overlap P z := by
  have hlost : (P.filter fun t => t + z ∉ P).card ≤ (Q \ P).card := by
    refine card_le_card_of_injOn (· + z) ?_ (add_left_injective z).injOn
    intro t ht
    obtain ⟨ht, hout⟩ := mem_filter.mp ht
    exact mem_sdiff.mpr ⟨hz t ht, hout⟩
  have hcount : P.card + P.card ≤ (P.filter fun t => t + z ∈ P).card + Q.card := by
    have hsplit := card_filter_add_card_filter_not (s := P) (fun t => t + z ∈ P)
    have hdiff := card_sdiff_add_card_eq_card hPQ
    omega
  have hc := (Nat.cast_le (α := ℝ)).mpr hcount
  push_cast at hc
  rw [overlap, le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hP))]
  linarith only [hc, hcard]

/-- A single nonempty finite sample with large overlap for all the shifts in `S`. -/
theorem large_window (S : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset A, P.Nonempty ∧ ∀ z ∈ S, 1 - ε ≤ overlap P z := by
  let P (n : ℕ) := univ.image fun f : S → Fin (n + 1) => ∑ s : S, (f s).val • s.val
  have hne (n : ℕ) : (P n).Nonempty := univ_nonempty.image _
  have hsize (n : ℕ) : (P n).card ≤ (n + 1) ^ S.card := by
    refine card_image_le.trans ?_
    simp
  obtain ⟨n, hn⟩ := exists_slow_growth (fun n => (P n).card) S.card
    (card_pos.mpr (hne 0)) hsize hε
  have hsub : P n ⊆ P (n + 1) := by
    intro t ht
    obtain ⟨f, -, rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨fun s => (f s).castSucc, mem_univ _, rfl⟩
  refine ⟨P n, hne n, fun z hz => overlap_of_growth (hne n) hsub hn ?_⟩
  intro t ht
  obtain ⟨f, -, rfl⟩ := mem_image.mp ht
  -- Increment just the coordinate indexed by `z`.
  let i : S := ⟨z, hz⟩
  let g (s : S) : Fin (n + 1 + 1) :=
    ⟨(f s).val + if s = i then 1 else 0,
      Nat.add_lt_add_of_lt_of_le (f s).isLt (by split <;> simp)⟩
  refine mem_image.mpr ⟨g, mem_univ _, ?_⟩
  simp [g, add_smul, sum_add_distrib, ite_smul, i]

end HN.Harm
