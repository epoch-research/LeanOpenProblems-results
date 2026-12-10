import Submission.Proof.Supply126Scales

/-! # Per-band matching masks as in the forced-defect rerun -/
namespace Erdos970.Research.Supply126
open Finset Real Filter
open scoped Topology
noncomputable section

/-- Assembly of allowed reciprocals under disjoint numerical cuts. -/
theorem assembled_slots {s : ℕ} {F : ℕ → Finset ℕ} {S : Finset ℕ} {c : ℝ}
    (disj : ((range s : Finset ℕ):Set ℕ).PairwiseDisjoint F) (inc : ∀ i<s, F i ⊆ S)
    (each : ∀ i<s, c ≤ recip (F i)) : s*c ≤ recip S := by
  calc _ = ∑ _i ∈ range s, c := by simp
       _ ≤ ∑ i ∈ range s, recip (F i) := sum_le_sum fun i hi => each _ (mem_range.mp hi)
       _ = recip ((range s).biUnion F) := (sum_biUnion disj).symm
       _ ≤ _ := recip_mono (biUnion_subset.mpr fun i hi => inc i (mem_range.mp hi))

/-- Build matching small slots from the fixed `s` exponent bands
`[α*2^i, α*2^(i+1)]`. Even `.1` lost *in each band* leaves at least `s/2`
on disjoint full dyads. No assumption of independence of the masks. -/
theorem matched_bands {α : ℝ} (ha : 0<α) (s : ℕ) : ∀ᶠ L : ℝ in atTop,
    ∀ (F : ℕ → Finset ℕ),
      (∀ i<s, F i ⊆ fullBank L (α*2^i) (α*2^(i+1))) →
      (∀ i<s, recip (fullBank L (α*2^i) (α*2^(i+1)) \ F i) ≤ 1/10) →
      let S := (range s).biUnion F
      S ⊆ fullBank L α (α*2^s) ∧ (s:ℝ)/2 ≤ recip S := by
  have hev : ∀ᶠ L : ℝ in atTop, ∀ i ∈ range s, 3/5 ≤ recip (fullBank L (α*2^i) (α*2^(i+1))) := by
    apply (range s).eventually_all.mpr; intro i _
    filter_upwards [target_bank (show 0 < α*(2:ℝ)^i by positivity)] with L h
    simpa only [pow_succ,mul_left_comm,mul_comm,mul_assoc] using h.1
  filter_upwards [hev,eventually_ge_atTop (1:ℝ)] with L hm hL
  intro F sub loss; dsimp only
  have mono {i j : ℕ} (h : i ≤ j) : α*2^i ≤ α*2^j := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) ha.le
  have dis {i j : ℕ} (hi : i<s) (hj : j<s) (hij : i<j) : Disjoint (F i) (F j) := by
    apply disjoint_left.mpr; intro p h₁ h₂
    have lo := (mem_band.mp (mem_filter.mp (sub _ hj h₂)).1).2.1
    have hu := (mem_band.mp (mem_filter.mp (sub _ hi h₁)).1).2.2
    exact (not_lt_of_ge (hu.trans (rpow_le_rpow_of_exponent_le hL (mono hij)))) lo
  constructor
  · intro p hp; obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hp,hf₁,hf₂⟩ := mem_filter.mp (sub _ (mem_range.mp hi) hp)
    obtain ⟨pr,lo,up⟩ := mem_band.mp hp
    have hl := rpow_le_rpow_of_exponent_le hL (mono (Nat.zero_le i))
    simp only [pow_zero,mul_one] at hl
    have hu := rpow_le_rpow_of_exponent_le hL (mono (mem_range.mp hi))
    exact mem_filter.mpr ⟨mem_band.mpr ⟨pr,hl.trans_lt lo,up.trans hu⟩,hl.trans hf₁,hf₂.trans hu⟩
  · have hd : ((range s:Finset ℕ):Set ℕ).PairwiseDisjoint F := fun i hi j hj hne =>
      (lt_or_gt_of_ne hne).elim (dis (mem_range.mp hi) (mem_range.mp hj)) fun h => (dis (mem_range.mp hj) (mem_range.mp hi) h).symm
    have H := assembled_slots (c:=1/2) hd (fun i hi => subset_biUnion_of_mem F (mem_range.mpr hi)) (by
      intro i hi
      have he : recip (fullBank L (α*2^i) (α*2^(i+1)) \ F i) + recip (F i) = recip (fullBank L (α*2^i) (α*2^(i+1))) := sum_sdiff (sub i hi)
      linarith only [he,loss i hi,hm i (mem_range.mpr hi)])
    linarith only [H]

end
end Erdos970.Research.Supply126
