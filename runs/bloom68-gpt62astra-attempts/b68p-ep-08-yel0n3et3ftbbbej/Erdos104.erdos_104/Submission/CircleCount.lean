import Submission.TwoCenters

/-! # Bounds from counting incidences with ordered pairs of distinct points -/

open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

def richUnitCircles (P : Finset ℝ²) (k : ℕ) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ k ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}

theorem richUnitCircles_finite (P : Finset ℝ²) {k : ℕ} (hk : 2 ≤ k) :
    (richUnitCircles P k).Finite := by
  classical
  let covers (b : ℝ² × ℝ²) := {s : Sphere ℝ² | s.radius = 1 ∧ b.1 ∈ s ∧ b.2 ∈ s}
  have hcov : (⋃ b ∈ (P.offDiag : Set (ℝ² × ℝ²)), covers b).Finite :=
    P.offDiag.finite_toSet.biUnion fun b hb =>
      (unitCirclesThroughPair_finite_ncard_le_two (Finset.mem_offDiag.mp hb).2.2).1
  refine hcov.subset ?_
  rintro s ⟨hs, hc⟩
  have hf : 1 < (P.filter (· ∈ s)).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    exact lt_of_lt_of_le (by omega : 1 < k) hc
  rcases Finset.one_lt_card_iff.mp hf with ⟨p, q, hp, hq, hpq⟩
  obtain ⟨hpP, hps⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqP, hqs⟩ := Finset.mem_filter.mp hq
  exact Set.mem_iUnion₂.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hpP, hqP, hpq⟩, hs, hps, hqs⟩

/-- Each `k`-rich unit circle contributes at least `k * (k - 1)` incidences
with ordered pairs, and each ordered pair contributes at most two. -/
theorem richUnitCircles_pair_bound (P : Finset ℝ²) {k : ℕ} (hk : 2 ≤ k) :
    (richUnitCircles P k).ncard * (k * (k-1)) ≤ P.card * (P.card-1) * 2 := by
  classical
  let hfin := richUnitCircles_finite P hk
  let s := hfin.toFinset
  let r (c : Sphere ℝ²) (b : ℝ² × ℝ²) := b.1 ∈ c ∧ b.2 ∈ c
  rw [Set.ncard_eq_toFinset_card _ hfin, Nat.mul_sub_one P.card, ← Finset.offDiag_card]
  apply Finset.card_mul_le_card_mul r
  · intro c hc
    obtain ⟨hcr, hck⟩ := hfin.mem_toFinset.mp hc
    let t := P.filter (· ∈ c)
    have htc : k ≤ t.card := by
      dsimp [t]
      rw [← Set.ncard_coe_finset, Finset.coe_filter]
      exact hck
    calc
      k * (k-1) ≤ t.card * (t.card-1) := Nat.mul_le_mul htc (Nat.sub_le_sub_right htc 1)
      _ = t.offDiag.card := by rw [Nat.mul_sub_one, Finset.offDiag_card]
      _ ≤ _ := by
        apply Finset.card_le_card
        rintro ⟨a, b⟩ hab
        obtain ⟨ha, hb, hn⟩ := Finset.mem_offDiag.mp hab
        obtain ⟨haP, hac⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbP, hbc⟩ := Finset.mem_filter.mp hb
        exact (Finset.mem_bipartiteAbove r).mpr ⟨Finset.mem_offDiag.mpr ⟨haP, hbP, hn⟩, hac, hbc⟩
  · intro b hb
    obtain ⟨h, hn⟩ := unitCirclesThroughPair_finite_ncard_le_two (Finset.mem_offDiag.mp hb).2.2
    have hsub : ((s.bipartiteBelow r b : Finset _) : Set _) ⊆
        {c : Sphere ℝ² | c.radius = 1 ∧ b.1 ∈ c ∧ b.2 ∈ c} := by
      intro c hc
      obtain ⟨hcs, hcr⟩ := (Finset.mem_bipartiteBelow r).mp hc
      exact ⟨(hfin.mem_toFinset.mp hcs).1, hcr⟩
    exact (Set.ncard_coe_finset _).ge.trans ((Set.ncard_le_ncard hsub h).trans hn)

end Erdos104
