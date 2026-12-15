import Submission.Caps
import Submission.Greedy
/-! # Cost of promoting one batch to its carriers -/
noncomputable section
namespace Erdos1083.Inc
open Module Finset
variable {I : Type} [Fintype I] {Q : Form I} {A B C T : Family I} {d a b k : ℕ} {L D ε : ℝ}

omit [Fintype I] in
private lemma count_lifts (s : Edges I) (f : Pair I → Family I) {m : ℝ}
    (h : ∀ p ∈ s, count (f p) ≤ m) :
    count (s.biUnion fun p => f p ×ˢ ({p.2} : Family I)) ≤ count s * m := by
  rw [← cnt_sum]
  refine (cnt_biUnion _ _).trans (sum_le_sum ?_)
  intro p hp
  rw [cnt_product, show count ({p.2} : Family I) = 1 by simp [count], mul_one]
  exact h p hp

lemma batch_cost (sp : Split Q d) (he : 0 < ε) (hd : 1 < D) (hk : 1 ≤ k) (hka : k < a)
    (ih : Bound Q d k b ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℝ), D ≤ L → ∀ (A B C : Family I) (g : P I → Family I),
    Reg Q d a L A → Reg Q d b L B → Batch Q d a k L D A C g →
      count ((clean Q d a b L A B).filter fun e => e.1 ∈ pack C g) ≤ K * fee L a b ε := by
  classical
  obtain ⟨K, hK, hih⟩ := ih
  have hD : 0 < D^d := pow_pos (zero_lt_one.trans hd) _
  refine ⟨2 * (D^d)^k + K * fee (D^d) k b ε + 20 * (20 + 10 * (4 * D^d)), ?_, ?_⟩
  · have := fee_pos hD k b ε
    positivity
  intro L hL A B C g hA hB h
  let R := D^d * L
  have hL0 := hA.Lpos
  have hC := h.reg hA hd hL hk hka
  have hBR := hB.raise (show L ≤ R from le_mul_of_one_le_left hL0.le (one_le_pow₀ hd.le))
  obtain ⟨T, hT, ht, _⟩ := hC.list sp
  let parent := clean Q d a b L A B
  let cuts : Edges I := (C ×ˢ B).filter fun p => ¬ Perp Q p.1 p.2
  let promoted := clean Q d k b R C B
  let S₁ := cuts.biUnion fun p => occupants A (p.1 ⊓ ann Q p.2) ×ˢ ({p.2} : Family I)
  let S₂ := promoted.biUnion fun p => g p.1 ×ˢ ({p.2} : Family I)
  have cover : (parent.filter fun e => e.1 ∈ pack C g) ⊆ S₁ ∪ S₂ ∪ covered T parent := by
    intro e he
    obtain ⟨hc, hx⟩ := mem_filter.mp he
    obtain ⟨U, hu, hg⟩ := mem_biUnion.mp hx
    obtain ⟨ha, hxu⟩ := mem_occupants.mp (h.sub U hu hg)
    obtain ⟨_, hy, hxy, _⟩ := mem_clean.mp hc
    by_cases hp : Perp Q U e.2
    · by_cases hguard : Guard Q d k b R C B (U, e.2)
      · refine mem_union_left _ (mem_union_right _ ?_)
        exact mem_biUnion.mpr ⟨(U, e.2), mem_clean.mpr ⟨hu, hy, hp, hguard⟩,
          mem_product.mpr ⟨hg, mem_singleton.mpr rfl⟩⟩
      -- Failing the promoted guard puts both original labels in a listed plane.
      unfold Guard at hguard
      push Not at hguard
      obtain ⟨M, hm, hum, hym, hr, _⟩ := hguard
      exact mem_union_right _ (mem_covered.mpr
        ⟨hc, M, (hT M).mpr ⟨hm, hr⟩, hxu.trans hum, hym⟩)
    · refine mem_union_left _ (mem_union_left _ ?_)
      exact mem_biUnion.mpr ⟨(U, e.2), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hy⟩, hp⟩,
        mem_product.mpr ⟨mem_occupants.mpr ⟨ha, le_inf hxu hxy⟩, mem_singleton.mpr rfl⟩⟩
  -- Nonorthogonal carriers lose one power of L in the intersection.
  have h₁ : count S₁ ≤ 2 * (D^d)^k * fee L a b ε := by
    have hc : count cuts ≤ (D^d * L)^k * L^b := by
      refine (cnt_mono (filter_subset _ _)).trans ?_
      rw [cnt_product]
      exact mul_le_mul hC.size hB.size (cnt0 _) (by positivity)
    calc
      _ ≤ count cuts * (2 * L^(a-k-1)) := by
        apply count_lifts cuts (fun p => occupants A (p.1 ⊓ ann Q p.2))
        intro p hp
        obtain ⟨hp, hn⟩ := mem_filter.mp hp
        exact hA.partial sp.sym hka (h.labels p.1 (mem_product.mp hp).1) hn
      _ ≤ ((D^d * L)^k * L^b) * (2 * L^(a-k-1)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 2 * (D^d)^k * (L^k * L^b * L^(a-k-1)) := by rw [mul_pow]; ring
      _ = 2 * (D^d)^k * L^(a+b-1) := by
        rw [← pow_add, ← pow_add, show k+b+(a-k-1) = a+b-1 by omega]
      _ ≤ _ := mul_le_mul_of_nonneg_left (fee_le hA.one he a b) (by positivity)
  -- A clean promoted edge lifts to at most one group's worth of edges.
  have h₂ : count S₂ ≤ K * fee (D^d) k b ε * fee L a b ε := by
    calc
      _ ≤ count promoted * L^(a-k) := by
        apply count_lifts promoted (fun p => g p.1)
        intro p hp
        have hu := (mem_clean.mp hp).1
        exact (cnt_mono (h.sub p.1 hu)).trans (hA.cap k hk hka _ (h.labels p.1 hu))
      _ ≤ K * fee (D^d * L) k b ε * L^(a-k) :=
        mul_le_mul_of_nonneg_right (hih R C B hC hBR) (by positivity)
      _ = _ := by
        rw [fee_mul hL0 hD, ← fee_shift L hka.le hk b ε]
        ac_rfl
  have h₃ : count (covered T parent) ≤ 20 * (20 + 10 * (4 * D^d)) * fee L a b ε := by
    have hmax : ∀ M ∈ T, MaxIso Q d M := fun M hm => ((hT M).mp hm).1
    have ht' : count T ≤ (4 * D^d) * L := by rw [mul_assoc]; exact ht
    exact (charge sp hA hB hmax ht').trans
      (mul_le_mul_of_nonneg_left (fee_le hA.one he a b) (by positivity))
  rw [add_mul, add_mul]
  exact (cnt_mono cover).trans ((cnt_union _ _).trans
    (add_le_add ((cnt_union _ _).trans (add_le_add h₁ h₂)) h₃))

end Erdos1083.Inc
