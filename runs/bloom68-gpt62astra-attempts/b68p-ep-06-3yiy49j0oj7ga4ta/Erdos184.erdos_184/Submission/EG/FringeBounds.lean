import Submission.EG.DenseDefs

/-! Bounds for sums over unions. Only an upper bound is needed, so no
injectivity of the indexing of batches is required. -/
namespace EG.Fringe
open Filter

lemma sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x :=
  (Nat.le_add_right _ _).trans_eq (Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f))

lemma sum_biUnion_le {ι α : Type*} [DecidableEq α] (s : Finset ι) (T : ι → Finset α) (f : α → ℕ) :
    ∑ x ∈ s.biUnion T, f x ≤ ∑ i ∈ s, ∑ x ∈ T i, f x := by
  rw [← Finset.sup_eq_biUnion]
  exact Finset.apply_sup_le_sum (f := fun t : Finset α => t.sum f) (by simp)
    (fun {a b} => sum_union_le a b f) s

lemma two_bound {n a b : ℕ} {k : ℝ} (h : n ≤ a + b) (ha : (a : ℝ) ≤ k) (hb : (b : ℝ) ≤ k) :
    (n : ℝ) ≤ 2 * k := calc
  _ ≤ (a : ℝ) + b := by exact_mod_cast h
  _ ≤ k + k := add_le_add ha hb
  _ = _ := (two_mul k).symm

lemma three_bound {n : ℕ} {a : Fin 3 → ℕ} {k : ℝ} (h : n ≤ ∑ i, a i)
    (ha : ∀ i, (a i : ℝ) ≤ k) : (n : ℝ) ≤ 3 * k := calc
  _ ≤ ∑ i, (a i : ℝ) := by exact_mod_cast h
  _ ≤ ∑ _ : Fin 3, k := Finset.sum_le_sum fun i _ => ha i
  _ = _ := by simp

lemma pw_mono {N a b : ℕ} (hN : 1 ≤ N) (hab : a ≤ b) : pw N a ≤ pw N b :=
  Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by norm_num))

/-- The three primary colors fit in the single pin budget. -/
lemma eventually_pin_slack : ∀ᶠ N : ℕ in atTop, 3 * pw N 720 ≤ pw N 740 := by
  have ht : Tendsto (fun N : ℕ => pw N 20) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (20 : ℝ)/1000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 3, eventually_gt_atTop (0 : ℕ)] with N h hn
  calc
    _ ≤ pw N 20 * pw N 720 := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg N.cast_nonneg _)
    _ = pw N 740 := by unfold pw; rw [← Real.rpow_add (Nat.cast_pos.mpr hn)]; norm_num

end EG.Fringe
