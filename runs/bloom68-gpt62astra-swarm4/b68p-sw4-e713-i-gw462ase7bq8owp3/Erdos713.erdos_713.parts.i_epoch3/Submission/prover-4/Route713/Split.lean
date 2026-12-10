import Submission.Route713.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Heavy and light ports of a large clean row

Partition the row at `M ^ 12` clean witnesses per port. A large heavy sum counts
edges in a rectangle with one side `N(h)`; a large light sum must be spread over
many ports even after discarding the ones with no witnesses.
-/

namespace Route713

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A large clean sum on `R` forces a large side in the rectangle `N(h) × R`. -/
private theorem card_of_large_clean_sum {M : ℕ} (hM : 1 < M) (hrect : Rect.RectBound G (M : ℝ))
    {U : Finset V} {ref : V → Finset V} {h : V} (hdeg : G.degree h ≤ M ^ 513) (R : Finset V)
    (hmass : M ^ 1017 ≤ ∑ w ∈ R, (commonClean G U ref h w).card) : M ^ 756 ≤ R.card := by
  let N := G.neighborFinset h
  have he : M ^ 1017 ≤ Rect.edgeCount G N R := calc
    _ ≤ ∑ w ∈ R, (commonClean G U ref h w).card := hmass
    _ ≤ ∑ w ∈ R, Rect.codegree G h w :=
      sum_le_sum fun _ _ => card_le_card ((filter_subset ..).trans inter_subset_right)
    _ = _ := (Rect.edgeCount_neighbors G h R).symm
  have hs : (Rect.edgeCount G N R) ^ 2 ≤ M * (max N.card R.card) ^ 2 * min N.card R.card := by
    exact_mod_cast hrect N R
  by_contra! hsmall
  have hn : N.card ≤ M ^ 513 := hdeg
  have hmax : max N.card R.card ≤ M ^ 756 :=
    max_le (hn.trans (pow_le_pow_right' (a := M) hM.le (by decide))) hsmall.le
  have hmin : min N.card R.card ≤ M ^ 513 := (min_le_left ..).trans hn
  have hbad : M ^ 2034 ≤ M ^ 2026 := calc
    M ^ 2034 = (M ^ 1017) ^ 2 := by rw [← pow_mul]
    _ ≤ (Rect.edgeCount G N R) ^ 2 := Nat.pow_le_pow_left he 2
    _ ≤ _ := hs
    _ ≤ M * (M ^ 756) ^ 2 * M ^ 513 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hmax 2)) hmin
    _ = _ := by rw [← pow_mul, ← pow_succ', ← pow_add]
  exact (pow_lt_pow_right₀ hM (by decide : 2026 < 2034)).not_ge hbad

/-- A row of mass at least `M ^ 1018` has either `M ^ 756` heavy ports or
`M ^ 1005` ports with a clean witness. -/
theorem heavy_or_light_of_rowMass {M : ℕ} (hM : 16 ≤ M) (hΔ : ∀ v, G.degree v ≤ M ^ 513)
    (hrect : Rect.RectBound G (M : ℝ)) {U : Finset V} {ref : V → Finset V} {h : V}
    (hmass : M ^ 1018 ≤ rowMass G M U ref h) :
    (∃ R : Finset V, R ⊆ ports G M h ∧ M ^ 756 ≤ R.card ∧
      ∀ w ∈ R, M ^ 12 ≤ (commonClean G U ref h w).card) ∨
    (∃ R : Finset V, R ⊆ ports G M h ∧ M ^ 1005 ≤ R.card ∧
      ∀ w ∈ R, (commonClean G U ref h w).Nonempty) := by
  let c (w : V) := (commonClean G U ref h w).card
  let H := (ports G M h).filter fun w => M ^ 12 ≤ c w
  let L := (ports G M h).filter fun w => ¬ M ^ 12 ≤ c w
  by_cases hH : M ^ 1017 ≤ ∑ w ∈ H, c w
  · exact Or.inl ⟨H, filter_subset .., card_of_large_clean_sum G (by omega) hrect (hΔ h) H hH,
      fun _ hw => (mem_filter.mp hw).2⟩
  · have split : (∑ w ∈ H, c w) + ∑ w ∈ L, c w = rowMass G M U ref h :=
      sum_filter_add_sum_filter_not (ports G M h) (fun w => M ^ 12 ≤ c w) c
    have hroom : 2 * M ^ 1017 ≤ M ^ 1018 := by
      rw [pow_succ' M 1017]
      exact Nat.mul_le_mul_right _ (by omega)
    have hL : M ^ 1017 ≤ ∑ w ∈ L, c w := by omega
    let R := L.filter fun w => c w ≠ 0
    have hRL : R ⊆ L := filter_subset ..
    refine Or.inr ⟨R, hRL.trans (filter_subset ..), ?_, fun _ hw =>
      card_ne_zero.mp (mem_filter.mp hw).2⟩
    apply (mul_le_mul_iff_left₀ (pow_pos (by omega : 0 < M) 12)).mp
    calc
      M ^ 1005 * M ^ 12 = M ^ 1017 := by rw [← pow_add]
      _ ≤ ∑ w ∈ L, c w := hL
      _ = ∑ w ∈ R, c w := (sum_filter_ne_zero L).symm
      _ ≤ R.card * M ^ 12 := by
        simpa only [nsmul_eq_mul, Nat.cast_id] using R.sum_le_card_nsmul c (M ^ 12)
          (fun _ hw => (lt_of_not_ge (mem_filter.mp (hRL hw)).2).le)

end Route713
