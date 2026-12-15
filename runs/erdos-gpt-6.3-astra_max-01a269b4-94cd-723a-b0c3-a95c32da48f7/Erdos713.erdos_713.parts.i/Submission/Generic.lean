import Submission.TestDef

namespace EP713.Tower
open Finset Filter
open scoped Classical

/-- The union of a finite family of small sets still has size strictly below
some power with exponent less than `r`, on a set of sites in `uf`. -/
private lemma generic_small_union {W : ℕ → Type} {B : Type}
    (T : Tower) (r : ℝ) (avoid : B → ∀ i, Finset (W i))
    (hs : ∀ b, ∃ s : ℝ, s < r ∧ T.sizeAtMost (avoid b) s) (D : Finset B) :
    ∃ t : ℝ, t < r ∧ ∀ᶠ i in uf,
      ((D.biUnion fun b => avoid b i).card : ℝ) < (T.q i : ℝ)^t := by
  choose e her he using hs
  obtain ⟨s, hsr, hub⟩ : ∃ s : ℝ, s < r ∧ ∀ b ∈ D, e b ≤ s := by
    rcases D.eq_empty_or_nonempty with h | h
    · obtain ⟨s, hs⟩ := exists_lt r
      exact ⟨s, hs, by simp [h]⟩
    obtain ⟨b, _, hb⟩ := D.exists_max_image e h
    exact ⟨e b, her b, hb⟩
  have small : ∀ᶠ i in uf, ∀ b ∈ D, ((avoid b i).card : ℝ) ≤ (T.q i : ℝ)^s := by
    rw [eventually_all_finset]
    intro b hb
    exact Eventually.mono (he b) fun i hi =>
      hi.trans (Real.rpow_le_rpow_of_exponent_le (T.q_gt i).le (hub b hb))
  obtain ⟨t, hst, htr⟩ := exists_between hsr
  refine ⟨t, htr, ?_⟩
  have large : Tendsto (fun i => (T.q i : ℝ)^(t-s)) uf atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hst)).comp (T.large.mono_left Nat.hyperfilter_le_atTop)
  filter_upwards [small, large.eventually (eventually_gt_atTop (D.card : ℝ))] with i hsmall hi
  rw [Real.rpow_sub (T.q_pos i), lt_div_iff₀ (Real.rpow_pos_of_pos (T.q_pos i) s)] at hi
  calc
    _ ≤ ((∑ b ∈ D, (avoid b i).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _b ∈ D, (T.q i : ℝ)^s := by rw [Nat.cast_sum]; exact sum_le_sum hsmall
    _ = (D.card : ℝ) * (T.q i : ℝ)^s := by rw [sum_const, nsmul_eq_mul]
    _ < _ := hi

/-- At each site realize the longest feasible initial segment of the two
families of requirements, with length bounded by the site index. -/
private lemma generic_diagonal {W : ℕ → Type} [∀ i, Nonempty (W i)]
    {A B : Type} [Countable A] [Countable B]
    (keep : A → ∀ i, Finset (W i)) (avoid : B → ∀ i, Finset (W i))
    (h : ∀ (S : Finset A) (D : Finset B), ∀ᶠ i in uf,
      ∃ x : W i, (∀ a ∈ S, x ∈ keep a i) ∧ ∀ b ∈ D, x ∉ avoid b i) :
    ∃ x : ∀ i, W i, (∀ a, ∀ᶠ i in uf, x i ∈ keep a i) ∧
      (∀ b, ∀ᶠ i in uf, x i ∉ avoid b i) := by
  obtain ⟨f, hf⟩ := exists_injective_nat A
  obtain ⟨g, hg⟩ := exists_injective_nat B
  let S (n : ℕ) := (range n).preimage f hf.injOn
  let D (n : ℕ) := (range n).preimage g hg.injOn
  let P (i n : ℕ) := ∃ x : W i, (∀ a ∈ S n, x ∈ keep a i) ∧ ∀ b ∈ D n, x ∉ avoid b i
  let k (i : ℕ) := Nat.findGreatest (P i) i
  have feasible (i : ℕ) : P i (k i) := by
    apply Nat.findGreatest_spec (P := P i) (Nat.zero_le i)
    exact ⟨Classical.choice (inferInstance : Nonempty (W i)), by simp [S, D]⟩
  have grows (n : ℕ) : ∀ᶠ i in uf, n < k i := by
    filter_upwards [(eventually_gt_atTop n).filter_mono Nat.hyperfilter_le_atTop,
      h (S (n+1)) (D (n+1))] with i hi hp
    exact Nat.le_findGreatest (P := P i) hi hp
  choose x hx using feasible
  refine ⟨x, fun a => (grows (f a)).mono fun i hi => ?_, fun b => (grows (g b)).mono fun i hi => ?_⟩
  · exact (hx i).1 a (mem_preimage.mpr (mem_range.mpr hi))
  · exact (hx i).2 b (mem_preimage.mpr (mem_range.mpr hi))

/-- Countably many internal requirements, and countably many small sets to avoid. -/
theorem generic {W : ℕ → Type} [∀ i, Nonempty (W i)] {A B : Type} [Countable A] [Countable B]
    (T : Tower) (r : ℝ) (keep : A → ∀ i, Finset (W i)) (avoid : B → ∀ i, Finset (W i))
    (hs : ∀ b, ∃ s : ℝ, s < r ∧ T.sizeAtMost (avoid b) s)
    (hl : ∀ (S : Finset A) (s : ℝ), s < r → ∀ᶠ i in uf,
          ∃ U : Finset (W i), (T.q i:ℝ)^s ≤ U.card ∧ ∀ a ∈ S, U ⊆ keep a i) :
    ∃ x : ∀ i, W i, (∀ a, ∀ᶠ i in uf, x i ∈ keep a i) ∧
      (∀ b, ∀ᶠ i in uf, x i ∉ avoid b i) := by
  apply generic_diagonal keep avoid
  intro S D
  obtain ⟨t, htr, hD⟩ := T.generic_small_union r avoid hs D
  filter_upwards [hl S t htr, hD] with i hS hD
  obtain ⟨U, hu, hk⟩ := hS
  obtain ⟨x, hx, hnot⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp (hD.trans_le hu))
  exact ⟨x, fun a ha => hk a ha hx, fun b hb h => hnot (mem_biUnion.mpr ⟨b, hb, h⟩)⟩

end EP713.Tower
