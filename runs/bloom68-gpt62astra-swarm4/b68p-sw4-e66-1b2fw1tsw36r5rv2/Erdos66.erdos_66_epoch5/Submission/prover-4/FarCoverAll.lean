import Submission.FarCore

/-! Aggregate the startup and dyadic bins of the oriented distant-stage pool. -/

namespace Erdos66.Far.Global
open Geom Geom.Remote Assembly Finset

variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

/-- Either a small first coordinate or two stages and a dyadic exponent. -/
private abbrev BinIndex (N stageTop expTop : ℕ) :=
  Fin N ⊕ Fin (stageTop + 1) × Fin (stageTop + 1) × Fin (expTop + 1)

private noncomputable def binPool (N n : ℕ) : BinIndex N (j W n) n.log2 → Finset Pair
  | .inl x => (asc W.lay n).filter fun z => z.1 = (x : ℕ)
  | .inr (s, t, e) => (asc W.lay n).filter fun z =>
      z ∈ dyad W.lay s t n (2 ^ (e : ℕ)) ∧ N ≤ z.1

private theorem covers_bins (N n : ℕ) (hN : 0 < N) :
    GraphCover.Covers (asc W.lay n) univ (binPool W N n) := by
  intro z hz
  by_cases hx : z.1 < N
  · exact ⟨.inl ⟨z.1, hx⟩, mem_univ _, mem_filter.mpr ⟨hz, rfl⟩⟩
  · have hNx : N ≤ z.1 := Nat.le_of_not_lt hx
    obtain ⟨hsum, hsep, _, _⟩ := mem_asc.mp hz
    have ht : W.lay.stage z.2 ≤ j W n := W.S.occ_mono 32 (show z.2 ≤ n by omega)
    have hs : W.lay.stage z.1 ≤ j W n := by omega
    have hxn : z.1 ≤ n := by omega
    have hxpos := hN.trans_le hNx
    have hlo := Nat.log2_self_le hxpos.ne'
    have he : z.1.log2 ≤ n.log2 := (Nat.le_log2 (hxpos.trans_le hxn).ne').2 (hlo.trans hxn)
    have hhi : z.1 < 2 * 2 ^ z.1.log2 := by
      simpa only [pow_succ, mul_comm] using (Nat.lt_log2_self (n := z.1))
    refine ⟨.inr (⟨_, Nat.lt_succ_of_le hs⟩, ⟨_, Nat.lt_succ_of_le ht⟩,
      ⟨_, Nat.lt_succ_of_le he⟩), mem_univ _, ?_⟩
    exact mem_filter.mpr ⟨hz, mem_dyad.mpr ⟨asc_edges hz, hlo, hhi⟩, hNx⟩

private theorem stage_le_L {n : ℕ} (hn : W.S.B 32 ≤ n) : (j W n : ℝ) ≤ L n := by
  have hA : (1 : ℝ) ≤ W.S.A := by
    exact_mod_cast (show 1 ≤ W.S.A by have := W.S.offset_ge; omega)
  have hZ : 1 ≤ Z W n := hA.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  calc
    (j W n : ℝ) ≤ Z W n := le_add_of_nonneg_right (Nat.cast_nonneg _)
    _ ≤ (Z W n)^4 := le_self_pow₀ hZ (by decide)
    _ ≤ Real.log n := W.S.occ_quartic_le_log hn
    _ ≤ L n := Real.log_le_log (Nat.cast_pos.mpr ((W.S.B_pos _).trans_le hn))
      (le_add_of_nonneg_right zero_le_one)

private theorem log2_le_two_L {n : ℕ} (hn : 0 < n) : (n.log2 : ℝ) ≤ 2 * L n := by
  have hp : (2 : ℝ)^n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le hn.ne'
  have h : Real.log ((2 : ℝ)^n.log2) ≤ L n :=
    Real.log_le_log (by positivity) (hp.trans (le_add_of_nonneg_right zero_le_one))
  rw [Real.log_pow] at h
  have hhalf : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [h, mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg n.log2)]

private theorem bin_count (N : ℕ) {n : ℕ} (hn : W.S.B 32 ≤ n) :
    ((univ : Finset (BinIndex N (j W n) n.log2)).card : ℝ) ≤ ((N : ℝ) + 8) * (1 + L n)^3 := by
  let b := 1 + L n
  have hb : 1 ≤ b := le_add_of_nonneg_right (L_nonneg n)
  have hs : (j W n : ℝ) + 1 ≤ 2 * b := by
    dsimp only [b]; linarith only [stage_le_L W hn, L_nonneg n]
  have he : (n.log2 : ℝ) + 1 ≤ 2 * b := by
    dsimp only [b]; linarith only [log2_le_two_L ((W.S.B_pos _).trans_le hn)]
  calc
    _ = (N : ℝ) + ((j W n : ℝ) + 1) * (((j W n : ℝ) + 1) * ((n.log2 : ℝ) + 1)) := by
      simp [BinIndex]
    _ ≤ (N : ℝ) * b^3 + (2*b) * ((2*b) * (2*b)) := by
      apply add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg N) (one_le_pow₀ hb))
      gcongr
    _ = _ := by dsimp only [b]; ring

/-- Aggregate the common edge and nonfree-star budget on all ascending pairs.
The positive cutoff puts zero in a startup bin, so every large pair has a
positive first coordinate and belongs to an actual dyad. -/
theorem cover_all (N : ℕ) {n : ℕ} (hn : W.S.B 32 ≤ n) (hN : 0 < N)
    (hsmall : ∀ (x : ℕ) (Q : Finset Pair), x < N → Q.Nonempty → Q ⊆ asc W.lay n →
      (∀ z ∈ Q, z.1 = x) → edgeMass W.lay (θ W) Q ≤ binCap W n ∧
        ∀ v, starMass W.lay (θ W) n Q v ≤ binCap W n)
    (hbig : ∀ (s t u : ℕ) (Q : Finset Pair), Q.Nonempty → Q ⊆ asc W.lay n →
      Q ⊆ dyad W.lay s t n u → (∀ z ∈ Q, N ≤ z.1) → edgeMass W.lay (θ W) Q ≤ binCap W n ∧
        ∀ v, starMass W.lay (θ W) n Q v ≤ binCap W n) :
    edgeMass W.lay (θ W) (asc W.lay n) ≤ ((N : ℝ) + 8) * (1 + L n)^3 * binCap W n ∧
      ∀ v, starMass W.lay (θ W) n (asc W.lay n) v ≤ ((N : ℝ) + 8) * (1 + L n)^3 * binCap W n := by
  classical
  have h := GraphCover.bounds_of_nbrs (θ W) (left W.lay) (right W.lay) (free W.lay n)
    (covers_bins W N n hN) (binCap_nonneg W n) (binCap_nonneg W n) (by
      intro i _ hne
      rcases i with x | ⟨s, t, e⟩
      · exact hsmall x _ x.isLt hne (filter_subset ..) (fun _ hz => (mem_filter.mp hz).2)
      · exact hbig s t (2 ^ (e : ℕ)) _ hne (filter_subset ..)
          (fun _ hz => (mem_filter.mp hz).2.1) (fun _ hz => (mem_filter.mp hz).2.2))
  have budget := mul_le_mul_of_nonneg_right (bin_count W N hn) (binCap_nonneg W n)
  exact ⟨h.1.trans budget, fun v => (h.2 v).trans budget⟩

end Erdos66.Far.Global
