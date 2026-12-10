import Mathlib
import Submission.E101.Extract.JensenStops

/-!
# Selecting both a level block and a buffered top

`exists_block_top` is the finite test in the audit. Supply the endpoints of any
successive blocks: for a prescribed top exponent `G j` one uses `cut 0 = j₀` and
`cut (i+1) = G (cut i)`. No bound on block width enters the estimate. The error
`ε` is chosen *after* the two thresholds. The optional `ban J` discards whole tops
(e.g. boundary tops); take it empty when no such restriction is needed.
-/

namespace E101.Jensen

noncomputable section

open Finset

variable {α : Type*} {board : Finset α} {b w : α → ℝ} {d U : ℝ}

/-- Board-scale input, not a hypothesis about the supply of good tops. A site bit
is the special case `b ∈ {0,1}`. If the site mean is at least `δ > 0` and the flag
mean at most `W`, one may use `d = δ/4` and `U = max 1 (2*W/d)`. -/
structure Bounds (board : Finset α) (b w : α → ℝ) (d U : ℝ) : Prop where
  site_nonneg : ∀ x ∈ board, 0 ≤ b x
  site_le_one : ∀ x ∈ board, b x ≤ 1
  flag_nonneg : ∀ x ∈ board, 0 ≤ w x
  density_pos : 0 < d
  one_le_cap : 1 ≤ U
  site_mean : 4*d ≤ mean board b
  flag_mean : mean board w ≤ d*U/2

/-- Fix thresholds from just a lower site density and a finite flag mean. None of
these constants uses the eventual failure tolerance or the depth of the tree. -/
lemma Bounds.of_means {δ W : ℝ} (hδ : 0 < δ) (hb : ∀ x ∈ board, 0 ≤ b x)
    (hb₁ : ∀ x ∈ board, b x ≤ 1) (hw : ∀ x ∈ board, 0 ≤ w x)
    (hs : δ ≤ mean board b) (hf : mean board w ≤ W) :
    Bounds board b w (δ/4) (max 1 (2*W/(δ/4))) := by
  have hd : 0 < δ/4 := by positivity
  refine ⟨hb, hb₁, hw, hd, le_max_left .., by linarith, ?_⟩
  have h := (div_le_iff₀ hd).mp (le_max_right 1 (2*W/(δ/4)))
  linarith

/-- Total area in a family of (normally disjoint) nodes. -/
def area (K : Finset (Finset α)) : ℝ := ∑ H ∈ K, (H.card : ℝ)

variable [DecidableEq α]

/-- For any subfamily at a single level, `area` really counts its covered atoms. -/
lemma area_eq_card_union {Q : Finpartition board} {K : Finset (Finset α)} (hK : K ⊆ Q.parts) :
    area K = (K.biUnion id).card := by
  have hd := Q.disjoint.subset (show (K : Set (Finset α)) ⊆ Q.parts from hK)
  unfold area
  exact_mod_cast (card_biUnion hd).symm

/-- Tops having both safety margins, prior to the test on their descendants. -/
def bufferedTops (Q : Finpartition board) (b w : α → ℝ) (d U : ℝ) : Finset (Finset α) := by
  classical exact Q.parts.filter fun H => Buffered H b w d U

lemma mem_bufferedTops {Q : Finpartition board} {H : Finset α} :
    H ∈ bufferedTops Q b w d U ↔ H ∈ Q.parts ∧ Buffered H b w d U := by
  classical exact mem_filter

/-- At *each* top level, a fraction at least `d` of the area has both margins.
The flag cost is a first-moment (Markov) estimate, not a bound on cell values. -/
theorem buffered_area (Q : Finpartition board) (h : Bounds board b w d U) :
    d * board.card ≤ area (bufferedTops Q b w d U) := by
  classical
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one h.one_le_cap
  let k : ℝ := 2/U
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have piece (H : Finset α) (hH : H ∈ Q.parts) :
      mean H b ≤ 2*d + mean H w * k + (if Buffered H b w d U then 1 else 0) := by
    have hw := mean_nonneg fun x hx => h.flag_nonneg x (Q.le hH hx)
    have hb := mean_le_of_le zero_le_one fun x hx => h.site_le_one x (Q.le hH hx)
    by_cases hs : 2*d ≤ mean H b
    · by_cases hf : mean H w ≤ U/2
      · rw [if_pos (show Buffered H b w d U from ⟨hs, hf⟩)]
        linarith [mul_nonneg hw hk, h.density_pos]
      · have cost : 1 ≤ mean H w * k := by
          rw [show mean H w * k = (mean H w * 2)/U by dsimp [k]; ring, le_div_iff₀ hU]
          linarith
        rw [if_neg (fun h' : Buffered H b w d U => hf h'.2)]
        linarith [h.density_pos]
    · rw [if_neg (fun h' : Buffered H b w d U => hs h'.1)]
      linarith [mul_nonneg hw hk]
  have htotal (f : α → ℝ) : ∑ H ∈ Q.parts, H.card * mean H f = board.card * mean board f := by
    simp only [card_mul_mean, sum_parts]
  have cards : ∑ H ∈ Q.parts, (H.card : ℝ) = board.card := by exact_mod_cast Q.sum_card_parts
  have hsum : board.card * mean board b ≤
      board.card * (2*d) + board.card * mean board w * k + area (bufferedTops Q b w d U) := calc
    _ = ∑ H ∈ Q.parts, H.card * mean H b := (htotal b).symm
    _ ≤ ∑ H ∈ Q.parts, H.card * (2*d + mean H w * k + (if Buffered H b w d U then 1 else 0)) :=
      sum_le_sum fun H hH => mul_le_mul_of_nonneg_left (piece H hH) (by positivity)
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← mul_assoc, mul_ite, mul_one, mul_zero, ← sum_mul,
        cards, htotal, area, bufferedTops, sum_filter]
  have flag_cost : mean board w * k ≤ d := by
    rw [show mean board w * k = (mean board w * 2)/U by dsimp [k]; ring, div_le_iff₀ hU]
    linarith [h.flag_mean]
  have hf := mul_le_mul_of_nonneg_left flag_cost (Nat.cast_nonneg board.card (α := ℝ))
  have hb := mul_le_mul_of_nonneg_left h.site_mean (Nat.cast_nonneg board.card (α := ℝ))
  linarith only [hsum, hf, hb]

/-- Losing a forbidden family costs at most its area (there is no disjointness
assumption between it and the buffered tops). -/
lemma area_le_sdiff_add (K Z : Finset (Finset α)) : area K ≤ area (K \ Z) + area Z := by
  have heq : area (K \ Z) + area (K ∩ Z) = area K := by
    unfold area
    rw [← sum_union (disjoint_sdiff_inter K Z), sdiff_union_inter]
  have hle : area (K ∩ Z) ≤ area Z := sum_le_sum_of_subset_of_nonneg inter_subset_right
    fun _ _ _ => Nat.cast_nonneg _
  linarith

/-- Total bounded test potential for the two bills together. -/
def bothEnergy (Q : Finpartition board) (b w : α → ℝ) : ℝ := energy Q b + energy Q w

/-- Within a prescribed quiet block, average the within-top budgets over buffered
tops, after discarding an arbitrary family `Z` of small total area. -/
theorem exists_top_of_gap {P : ℕ → Finpartition board} (hP : Monotone P)
    (hs : board.Nonempty) (h : Bounds board b w d U) {j J : ℕ} (hj : j ≤ J)
    {ε : ℝ} (hε : 0 ≤ ε) (Z : Finset (Finset α)) (hZ : area Z ≤ (d/2)*board.card)
    (hgap : bothEnergy (P J) b w - bothEnergy (P j) b w ≤
      (rate d U * ε * (d/2)) * board.card) :
    ∃ H ∈ (P J).parts, H ∉ Z ∧ Buffered H b w d U ∧ (bad P j J H b w d U).card ≤ ε * H.card := by
  let K := bufferedTops (P J) b w d U \ Z
  have hK {H} (hH : H ∈ K) := mem_bufferedTops.mp (mem_sdiff.mp hH).1
  have hKsub : K ⊆ (P J).parts := fun _ hH => (hK hH).1
  have hmass : (d/2)*board.card ≤ area K := by
    have h₁ := area_le_sdiff_add (bufferedTops (P J) b w d U) Z
    have h₂ := buffered_area (P J) h
    dsimp only [K]
    linarith
  have hne : K.Nonempty := by
    have hd := h.density_pos
    have hn : 0 < (board.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hpos : 0 < area K := lt_of_lt_of_le (by positivity) hmass
    rcases K.eq_empty_or_nonempty with h0 | hne
    · simp [h0, area] at hpos
    · exact hne
  let cost := fun H => gap H (levelMean (P j) b) + gap H (levelMean (P j) w)
  have hr := rate_pos h.density_pos h.one_le_cap
  have hsum : ∑ H ∈ K, cost H ≤ ∑ H ∈ K, rate d U * (ε * H.card) := calc
    _ ≤ ∑ H ∈ (P J).parts, cost H :=
      sum_le_sum_of_subset_of_nonneg hKsub fun H _ _ => add_nonneg
        (gap_nonneg fun x _ => levelMean_nonneg (P j) h.site_nonneg x)
        (gap_nonneg fun x _ => levelMean_nonneg (P j) h.flag_nonneg x)
    _ = bothEnergy (P J) b w - bothEnergy (P j) b w := by
      dsimp only [cost, bothEnergy]
      rw [sum_add_distrib, sum_gaps (hP hj), sum_gaps (hP hj)]
      ring
    _ ≤ (rate d U * ε * (d/2)) * board.card := hgap
    _ ≤ (rate d U * ε) * area K := by rw [mul_assoc]; gcongr
    _ = _ := by simp only [area, mul_sum, mul_assoc]
  obtain ⟨H, hH, hc⟩ := exists_le_of_sum_le hne hsum
  obtain ⟨hp, hok⟩ := hK hH
  exact ⟨H, hp, (mem_sdiff.mp hH).2, hok, le_of_mul_le_mul_left
    ((bad_budget hP hj hp h.site_nonneg h.site_le_one h.flag_nonneg h.density_pos h.one_le_cap hok).trans hc) hr⟩

/-- Telescoping over consecutive blocks costs at most `2 * board.card` in total.
No convergence argument nor bound on the largest flag value is used. -/
theorem exists_quiet_block (P : ℕ → Finpartition board) (cut : ℕ → ℕ)
    (hb : ∀ x ∈ board, 0 ≤ b x) (hw : ∀ x ∈ board, 0 ≤ w x) {M : ℕ} {τ : ℝ}
    (hM : 2 ≤ M * τ) : ∃ i < M,
    bothEnergy (P (cut (i+1))) b w - bothEnergy (P (cut i)) b w ≤ τ * board.card := by
  let e := fun i => bothEnergy (P (cut i)) b w
  have h0 : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hM)
  have ht : e M - e 0 ≤ 2 * board.card := by
    dsimp [e, bothEnergy]
    linarith [(energy_bounds (P (cut M)) hb).2, (energy_bounds (P (cut M)) hw).2,
      (energy_bounds (P (cut 0)) hb).1, (energy_bounds (P (cut 0)) hw).1]
  have hsum : ∑ i ∈ range M, (e (i+1) - e i) ≤ ∑ _i ∈ range M, τ * board.card := by
    rw [sum_range_sub, sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_right hM (by positivity))
  obtain ⟨i, hi, he⟩ := exists_le_of_sum_le (show (range M).Nonempty from ⟨0, mem_range.mpr h0⟩) hsum
  exact ⟨i, mem_range.mp hi, he⟩

/-- Joint selection: some block has a single unbanned top with buffered means and
failed fraction at most `ε` over its *entire* interval of descendants. Input concerns
only the board, partitions, endpoints, and area of the forbidden tops. -/
theorem exists_block_top {P : ℕ → Finpartition board} (hP : Monotone P) (hs : board.Nonempty)
    (h : Bounds board b w d U) (cut : ℕ → ℕ) {M : ℕ} (hcut : ∀ i < M, cut i ≤ cut (i+1))
    {ε : ℝ} (hε : 0 ≤ ε) (hM : 2 ≤ M * (rate d U * ε * (d/2)))
    (ban : ℕ → Finset (Finset α)) (hban : ∀ i < M, area (ban (cut (i+1))) ≤ (d/2)*board.card) :
    ∃ i < M, ∃ H ∈ (P (cut (i+1))).parts, H ∉ ban (cut (i+1)) ∧ Buffered H b w d U ∧
      (bad P (cut i) (cut (i+1)) H b w d U).card ≤ ε * H.card := by
  obtain ⟨i, hi, hq⟩ := exists_quiet_block P cut h.site_nonneg h.flag_nonneg hM
  exact ⟨i, hi, exists_top_of_gap hP hs h (hcut i hi) hε _ (hban i hi) hq⟩

end

end E101.Jensen
