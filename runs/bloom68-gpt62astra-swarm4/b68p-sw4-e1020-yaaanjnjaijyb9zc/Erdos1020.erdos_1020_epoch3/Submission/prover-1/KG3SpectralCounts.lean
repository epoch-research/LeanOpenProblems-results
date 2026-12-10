import Submission.KG3Base

/-! # Incidence counts on uniform slices

`ratio t r j` is the probability that a uniform `r`-subset of a `t`-set
contains a prescribed `j`-subset (for `j ≤ r ≤ t`). The same probability
with `t = n - r` gives the magnitude of the degree-`j` Kneser eigenvalue.
-/
namespace K3Flags.Johnson
open Finset
noncomputable section
variable {n r t j : ℕ}

def ratio (t r j : ℕ) : ℝ := ((t-j).choose (r-j) : ℝ) / (t.choose r : ℝ)

def mon (r : ℕ) (s : Finset (Fin n)) (A : Slice n r) : ℝ := if s ⊆ A.val then 1 else 0

lemma mean_mon (s : Finset (Fin n)) (hs : s.card ≤ r) :
    mean (mon r s) = ratio n r s.card := by
  unfold mean mon ratio
  rw [sum_coe_sort _ (fun x ↦ if s ⊆ x then (1:ℝ) else 0), sum_boole,
    card_filter_powersetCard_subset _ _ _ (subset_univ _) hs]
  simp

lemma K_mon (s : Finset (Fin n)) (hs : s.card ≤ r) (A : Slice n r) :
    K (mon r s) A = if Disjoint A.val s then ratio (n-r) r s.card else 0 := by
  classical
  unfold K mon
  rw [sum_coe_sort _ (fun x ↦ if Disjoint A.val x then (if s ⊆ x then (1:ℝ) else 0) else 0)]
  by_cases h : Disjoint A.val s
  · rw [if_pos h]
    have hfilter : ((univ : Finset (Fin n)).powersetCard r).filter (Disjoint A.val) =
        A.valᶜ.powersetCard r := by
      ext x
      simp [mem_powersetCard, subset_compl_iff_disjoint_left, and_comm]
    rw [← sum_filter, hfilter, sum_boole,
      card_filter_powersetCard_subset _ _ _ (subset_compl_iff_disjoint_left.mpr h) hs]
    simp [ratio, card_compl]
  · rw [if_neg h]
    have hz (B : Finset (Fin n)) :
        (if Disjoint A.val B then (if s ⊆ B then (1:ℝ) else 0) else 0) = 0 := by
      by_cases hd : Disjoint A.val B
      · simp [hd, show ¬ s ⊆ B from fun hsB ↦ h (hd.mono_right hsB)]
      · simp [hd]
    simp [hz]

/-- The disjointness indicator is the alternating subset expansion. -/
lemma inclusion_exclusion (s : Finset (Fin n)) (A : Slice n r) :
    (∑ u ∈ s.powerset, (-1:ℝ)^u.card * mon r u A) =
      if Disjoint A.val s then 1 else 0 := by
  classical
  have hf : s.powerset.filter (· ⊆ A.val) = (A.val ∩ s).powerset := by
    ext u
    simp only [mem_filter, mem_powerset, subset_inter_iff, and_comm]
  simp only [mon, mul_ite, mul_one, mul_zero, ← sum_filter, hf,
    disjoint_iff_inter_eq_empty]
  have h := sum_powerset_neg_one_pow_card (x := A.val ∩ s)
  split_ifs at h ⊢ with he <;> exact_mod_cast h

lemma ratio_nonneg (t r j : ℕ) : 0 ≤ ratio t r j := by unfold ratio; positivity

lemma ratio_zero (h : r ≤ t) : ratio t r 0 = 1 := by
  have hpos : (t.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  simp [ratio, hpos]

lemma ratio_succ (hj : j < r) (hr : r ≤ t) : ratio t r (j+1) =
    ratio t r j * (r-j : ℕ) / (t-j : ℕ) := by
  have ht : t - (j+1) + 1 = t-j := by omega
  have hk : r - (j+1) + 1 = r-j := by omega
  have hc := Nat.add_one_mul_choose_eq (t-(j+1)) (r-(j+1))
  rw [ht, hk] at hc
  have hc' : ((t-j : ℕ) : ℝ) * ((t-(j+1)).choose (r-(j+1)) : ℝ) =
      ((t-j).choose (r-j) : ℝ) * (r-j : ℕ) := by exact_mod_cast hc
  have hn : ((t-j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show t-j ≠ 0 by omega)
  unfold ratio
  apply (eq_div_iff hn).2
  linear_combination hc' / (t.choose r : ℝ)

lemma ratio_one (hr : 0 < r) (ht : r ≤ t) : ratio t r 1 = (r:ℝ)/t := by
  simpa [ratio_zero ht] using ratio_succ (j := 0) hr ht

end
end K3Flags.Johnson
