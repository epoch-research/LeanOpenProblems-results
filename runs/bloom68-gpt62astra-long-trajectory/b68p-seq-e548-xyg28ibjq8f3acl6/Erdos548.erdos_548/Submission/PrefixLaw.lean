import Submission.TreeFamilies

/-!
# The random-prefix failure law

Sample a uniform order of a finite resource set together with a marker. If the
marker comes first, the prefix is empty. If a resource comes first, grant it
and continue on the remaining resources. We define failure by this recursion.
To condition instead on the last item, we commute the two choices of distinct
resources at the ends of the order.
-/

open Finset

namespace Erdos548.Lists

variable {V : Type} [DecidableEq V]

private noncomputable def failure (W : Finset V) : Fam V → ℚ :=
  W.strongInductionOn (p := fun _ => Fam V → ℚ) fun W rec A =>
    (miss (A ∅) + ∑ z ∈ W.attach, rec (W.erase z.1) (erase_ssubset z.2) (grant A z.1)) /
      ((W.card : ℚ) + 1)

private theorem failure_eq (W : Finset V) (A : Fam V) :
    failure W A = (miss (A ∅) + ∑ z ∈ W, failure (W.erase z) (grant A z)) /
      ((W.card : ℚ) + 1) := by
  rw [failure, Finset.strongInductionOn_eq]
  change (miss (A ∅) + ∑ z ∈ W.attach, failure (W.erase z.1) (grant A z.1)) / _ = _
  rw [Finset.sum_attach W (fun z => failure (W.erase z) (grant A z))]

private theorem failure_first (W : Finset V) (A : Fam V) :
    ((W.card : ℚ) + 1) * failure W A =
      miss (A ∅) + ∑ z ∈ W, failure (W.erase z) (grant A z) := by
  rw [mul_comm]
  exact (eq_div_iff (by positivity)).mp (failure_eq W A)

private theorem erased_card {W : Finset V} {z : V} (hz : z ∈ W) :
    ((W.erase z).card : ℚ) + 1 = W.card := by
  exact_mod_cast Finset.card_erase_add_one hz

/-- Choose the first resource, then a different last resource, or vice versa. -/
private theorem swap_distinct_sum (W : Finset V) (f : V → V → ℚ) :
    ∑ z ∈ W, ∑ w ∈ W.erase z, f z w = ∑ w ∈ W, ∑ z ∈ W.erase w, f z w := by
  apply Finset.sum_comm'
  intro z w
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨hz, hne, hw⟩
    exact ⟨⟨hne.symm, hz⟩, hw⟩
  · rintro ⟨⟨hne, hz⟩, hw⟩
    exact ⟨hz, hne.symm, hw⟩

private theorem failure_last (W : Finset V) : ∀ A : Fam V,
    ((W.card : ℚ) + 1) * failure W A =
      miss (A W) + ∑ z ∈ W, failure (W.erase z) A := by
  induction W using Finset.eraseInduction with
  | _ W ih =>
    intro A
    rw [failure_first]
    rcases W.eq_empty_or_nonempty with rfl | hW
    · simp
    -- Condition on the last item after the first one has been granted.
    have hlast (z : V) (hz : z ∈ W) :
        (W.card : ℚ) * failure (W.erase z) (grant A z) =
          miss (A W) + ∑ w ∈ W.erase z, failure ((W.erase z).erase w) (grant A z) := by
      simpa only [erased_card hz, grant, insert_erase hz] using ih z hz (grant A z)
    -- Condition on the first item after the last one has been omitted.
    have hfirst (w : V) (hw : w ∈ W) :
        (W.card : ℚ) * failure (W.erase w) A =
          miss (A ∅) + ∑ z ∈ W.erase w, failure ((W.erase w).erase z) (grant A z) := by
      simpa only [erased_card hw] using failure_first (W.erase w) A
    have swap : (∑ z ∈ W, ∑ w ∈ W.erase z, failure ((W.erase z).erase w) (grant A z)) =
        ∑ w ∈ W, ∑ z ∈ W.erase w, failure ((W.erase w).erase z) (grant A z) := by
      rw [swap_distinct_sum W (fun z w => failure ((W.erase z).erase w) (grant A z))]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => by
        rw [Finset.erase_right_comm]
    apply mul_left_cancel₀ (a := (W.card : ℚ)) (by exact_mod_cast hW.card_pos.ne')
    simp only [mul_add, Finset.mul_sum]
    rw [Finset.sum_congr rfl hlast, Finset.sum_congr rfl hfirst, Finset.sum_add_distrib,
      Finset.sum_add_distrib, swap]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring

private theorem grant_swap (A : Fam V) (z w : V) :
    grant (grant A z) w = grant (grant A w) z := by
  funext S
  exact congrArg A (Finset.insert_comm z w S)

/-- Forgetting a resource that cannot change membership preserves the law. -/
private theorem failure_drop (W : Finset V) : ∀ (A : Fam V) (z : V),
    z ∈ W → grant A z = A → failure W A = failure (W.erase z) A := by
  induction W using Finset.eraseInduction with
  | _ W ih =>
    intro A z hz hA
    have pair (w : V) (hwz : w ∈ W.erase z) :
        failure (W.erase w) (grant A w) = failure ((W.erase z).erase w) (grant A w) := by
      obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hwz
      rw [ih w hw (grant A w) z (Finset.mem_erase.mpr ⟨hne.symm, hz⟩)
        (by rw [grant_swap A w z, hA]), Finset.erase_right_comm]
    apply mul_left_cancel₀ (a := (W.card : ℚ) + 1) (by positivity)
    rw [failure_first, ← Finset.add_sum_erase W (fun w => failure (W.erase w) (grant A w)) hz,
      hA, Finset.sum_congr rfl pair, add_mul, one_mul]
    have h := failure_first (W.erase z) A
    rw [erased_card hz] at h
    linarith only [h]

private theorem miss_nonneg (p : Prop) : 0 ≤ miss p := by
  by_cases h : p <;> simp [miss, h]

private theorem miss_anti {p q : Prop} (h : p → q) : miss q ≤ miss p := by
  by_cases hp : p
  · simp [miss, hp, h hp]
  · by_cases hq : q <;> simp [miss, hp, hq]

private theorem failure_nonneg (W : Finset V) : ∀ A : Fam V, 0 ≤ failure W A := by
  induction W using Finset.eraseInduction with
  | _ W ih =>
    intro A
    rw [failure_eq]
    exact div_nonneg (add_nonneg (miss_nonneg _) (Finset.sum_nonneg fun z hz => ih z hz _))
      (by positivity)

private theorem failure_const (p : Prop) (W : Finset V) :
    failure W (fun _ => p) = miss p := by
  induction W using Finset.eraseInduction with
  | _ W ih =>
    have h (z : V) (hz : z ∈ W) : failure (W.erase z) (grant (fun _ => p) z) = miss p :=
      ih z hz
    apply mul_left_cancel₀ (a := (W.card : ℚ) + 1) (by positivity)
    rw [failure_first, Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
    ring

private theorem failure_anti (W : Finset V) : ∀ (A B : Fam V),
    (∀ S ⊆ W, A S → B S) → failure W B ≤ failure W A := by
  induction W using Finset.eraseInduction with
  | _ W ih =>
    intro A B hAB
    rw [failure_eq W B, failure_eq W A]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine add_le_add (miss_anti (hAB ∅ (Finset.empty_subset _))) (Finset.sum_le_sum ?_)
    intro z hz
    apply ih z hz (grant A z) (grant B z)
    exact fun S hS => hAB (insert z S) (Finset.insert_subset hz (hS.trans (Finset.erase_subset z W)))

private theorem failure_grant_le (W : Finset V) (A : Fam V) (z : V) (hA : Up A) (hz : z ∈ W) :
    failure (W.erase z) (grant A z) ≤ failure W A := by
  have hirr : grant (grant A z) z = grant A z := by
    funext S
    simp [grant]
  rw [← failure_drop W (grant A z) z hz hirr]
  exact failure_anti W A (grant A z) fun S _ => hA (Finset.subset_insert z S)

private theorem failure_le_omit (W : Finset V) (A : Fam V) (z : V) (hA : Up A) (hz : z ∈ W) :
    failure W A ≤ failure (W.erase z) A := by
  let B : Fam V := fun S => A (S.erase z)
  have hirr : grant B z = B := by
    funext S
    exact congrArg A (Finset.erase_insert_eq_erase S z)
  calc
    failure W A ≤ failure W B := failure_anti W B A fun S _ => hA (Finset.erase_subset z S)
    _ = failure (W.erase z) B := failure_drop W B z hz hirr
    _ ≤ failure (W.erase z) A := failure_anti (W.erase z) A B fun S hS h => by
      simpa only [B, Finset.erase_eq_of_notMem (Finset.subset_erase.mp hS).2] using h

/-- The probability that the resources preceding a uniform marker fail to belong to a family. -/
noncomputable def prefixLaw (V : Type) [DecidableEq V] : PrefixLaw V where
  d := failure
  nonneg := failure_nonneg
  none W := by simpa [miss] using failure_const False W
  all W := by simpa [miss] using failure_const True W
  anti := failure_anti
  first := failure_first
  last := failure_last
  grant_le := failure_grant_le
  le_omit := failure_le_omit

end Erdos548.Lists
