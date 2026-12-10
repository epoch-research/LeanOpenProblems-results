import Submission.KernelBound

/-!
# Purification of finite signed laminar kernels

Deleting the monochromatic clusters preserves the distance and can only decrease
its signed kernel. The remaining indicator outer products are positive, retain
the laminar tree inequality, and have their diagonals controlled by distance.
No compatibility between the laminar families at different indices is needed.
-/

noncomputable section

namespace Erdos126Aux

open scoped BigOperators

variable {P V N : Type*} [Fintype P] [Fintype V]

namespace SignedFamily

variable (F : SignedFamily P V N)

/-- A node is mixed when its cluster contains two vertices with different signs. -/
def Mixed (p : P) (t : N) : Prop :=
  ∃ u ∈ F.cluster p t, ∃ v ∈ F.cluster p t, F.sign p u ≠ F.sign p v

/-- Purification deletes precisely the monochromatic nodes. -/
def purify : SignedFamily P V N := by
  classical
  exact
    { nodes := fun p => (F.nodes p).filter (F.Mixed p)
      cluster := F.cluster
      weight := F.weight
      weight_nonneg := fun p t ht => F.weight_nonneg p t (Finset.mem_filter.mp ht).1
      laminar := fun p t ht r hr h =>
        F.laminar p t (Finset.mem_filter.mp ht).1 r (Finset.mem_filter.mp hr).1 h
      sign := F.sign
      sign_sq := F.sign_sq }

lemma kernel_nonneg (p : P) (u v : V) : 0 ≤ F.kernel p u v := by
  classical
  apply Finset.sum_nonneg
  intro t ht
  split_ifs
  · exact F.weight_nonneg p t ht
  · exact le_rfl

lemma kernel_symm (p : P) (u v : V) : F.kernel p u v = F.kernel p v u := by
  classical
  unfold kernel
  apply Finset.sum_congr rfl
  intro t _
  simp only [and_comm]

/-- Each node contributes one nonnegative multiple of an indicator outer product. -/
lemma quadratic_kernel (p : P) (x : V → ℝ) :
    quadratic (F.kernel p) x =
      ∑ t ∈ F.nodes p, F.weight p t * (∑ v ∈ F.cluster p t, x v) ^ 2 := by
  classical
  unfold quadratic kernel
  simp only [Finset.mul_sum]
  calc
    (∑ u, ∑ v, ∑ t ∈ F.nodes p,
        x u * x v * (if u ∈ F.cluster p t ∧ v ∈ F.cluster p t then F.weight p t else 0)) =
        ∑ u, ∑ t ∈ F.nodes p, ∑ v,
          x u * x v * (if u ∈ F.cluster p t ∧ v ∈ F.cluster p t then F.weight p t else 0) := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = ∑ t ∈ F.nodes p, ∑ u, ∑ v,
          x u * x v * (if u ∈ F.cluster p t ∧ v ∈ F.cluster p t then F.weight p t else 0) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      calc
        (∑ u, ∑ v, x u * x v *
            (if u ∈ F.cluster p t ∧ v ∈ F.cluster p t then F.weight p t else 0)) =
            ∑ u ∈ F.cluster p t, ∑ v ∈ F.cluster p t, x u * x v * F.weight p t := by
          simp [mul_ite, ite_and, Finset.sum_ite_irrel]
        _ = F.weight p t * (∑ v ∈ F.cluster p t, x v) ^ 2 := by
          simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          ring

lemma kernel_positive (p : P) : PositiveKernel (F.kernel p) := by
  intro x
  rw [F.quadratic_kernel]
  exact Finset.sum_nonneg fun t ht =>
    mul_nonneg (F.weight_nonneg p t ht) (sq_nonneg _)

private lemma kernel_le_of_mem_imp (p : P) (a b u v : V)
    (h : ∀ t ∈ F.nodes p,
      a ∈ F.cluster p t ∧ b ∈ F.cluster p t →
      u ∈ F.cluster p t ∧ v ∈ F.cluster p t) :
    F.kernel p a b ≤ F.kernel p u v := by
  classical
  apply Finset.sum_le_sum
  intro t ht
  by_cases hab : a ∈ F.cluster p t ∧ b ∈ F.cluster p t
  · simp only [if_pos hab, if_pos (h t ht hab), le_refl]
  · rw [if_neg hab]
    split_ifs
    · exact F.weight_nonneg p t ht
    · exact le_rfl

/-- The common-member formulation of laminarity gives the tree inequality. -/
lemma kernel_tree (p : P) (u v w : V) :
    min (F.kernel p u w) (F.kernel p v w) ≤ F.kernel p u v := by
  classical
  by_cases h : ∀ t ∈ F.nodes p,
      u ∈ F.cluster p t → w ∈ F.cluster p t → v ∈ F.cluster p t
  · exact (min_le_left _ _).trans
      (F.kernel_le_of_mem_imp p u w u v fun t ht hmem =>
        ⟨hmem.1, h t ht hmem.1 hmem.2⟩)
  · push Not at h
    obtain ⟨t, ht, hu, hw, hv⟩ := h
    apply (min_le_right _ _).trans
    apply F.kernel_le_of_mem_imp p v w u v
    intro r hr hmem
    rcases F.laminar p t ht r hr ⟨w, hw, hmem.2⟩ with htr | hrt
    · exact ⟨htr hu, hmem.1⟩
    · exact False.elim (hv (hrt hmem.1))

lemma sign_mul_eq_neg_one (p : P) (u v : V) (h : F.sign p u ≠ F.sign p v) :
    F.sign p u * F.sign p v = -1 := by
  rcases mul_self_eq_one_iff.mp (F.sign_sq p u) with hu | hu <;>
    rcases mul_self_eq_one_iff.mp (F.sign_sq p v) with hv | hv <;>
    simp_all

/-- Distance is the sum of the kernels at exactly the indices of opposite sign. -/
lemma distance_eq_sum (u v : V) :
    F.toRawKernel.distance u v =
      ∑ p, if F.sign p u = F.sign p v then 0 else F.kernel p u v := by
  classical
  change ((∑ p, F.kernel p u v) -
    ∑ p, F.sign p u * F.sign p v * F.kernel p u v) / 2 = _
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : F.sign p u = F.sign p v
  · rw [if_pos h, ← h, F.sign_sq]
    ring
  · rw [if_neg h, F.sign_mul_eq_neg_one p u v h]
    ring

lemma kernel_le_distance_of_sign_ne (p : P) (u v : V)
    (h : F.sign p u ≠ F.sign p v) :
    F.kernel p u v ≤ F.toRawKernel.distance u v := by
  classical
  rw [F.distance_eq_sum]
  have hnonneg (q : P) :
      0 ≤ if F.sign q u = F.sign q v then 0 else F.kernel q u v := by
    split_ifs
    · exact le_rfl
    · exact F.kernel_nonneg q u v
  simpa only [if_neg h] using
    (Finset.single_le_sum (fun q _ => hnonneg q) (Finset.mem_univ p))

lemma purify_kernel_le (p : P) (u v : V) :
    F.purify.kernel p u v ≤ F.kernel p u v := by
  classical
  unfold kernel purify
  simp only [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro t ht
  by_cases h : F.Mixed p t
  · simp only [if_pos h, le_refl]
  · rw [if_neg h]
    split_ifs
    · exact F.weight_nonneg p t ht
    · exact le_rfl

/-- A node contributing to an opposite-sign pair is necessarily retained. -/
lemma purify_kernel_eq_of_sign_ne (p : P) (u v : V)
    (h : F.sign p u ≠ F.sign p v) :
    F.purify.kernel p u v = F.kernel p u v := by
  classical
  unfold kernel purify
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hm : u ∈ F.cluster p t ∧ v ∈ F.cluster p t
  · have ht : F.Mixed p t := ⟨u, hm.1, v, hm.2, h⟩
    simp only [if_pos ht]
  · simp only [if_neg hm, ite_self]

lemma purify_distance (u v : V) :
    F.purify.toRawKernel.distance u v = F.toRawKernel.distance u v := by
  classical
  rw [F.purify.distance_eq_sum, F.distance_eq_sum]
  change (∑ p, if F.sign p u = F.sign p v then 0 else F.purify.kernel p u v) = _
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : F.sign p u = F.sign p v
  · simp only [if_pos h]
  · simp only [if_neg h, F.purify_kernel_eq_of_sign_ne p u v h]

lemma purify_signed_le (u v : V) :
    F.purify.toRawKernel.signed u v ≤ F.toRawKernel.signed u v := by
  classical
  change (∑ p, F.sign p u * F.sign p v * F.purify.kernel p u v) ≤
    ∑ p, F.sign p u * F.sign p v * F.kernel p u v
  apply Finset.sum_le_sum
  intro p _
  by_cases h : F.sign p u = F.sign p v
  · rw [← h, F.sign_sq, one_mul, one_mul]
    exact F.purify_kernel_le p u v
  · rw [F.purify_kernel_eq_of_sign_ne p u v h]

/-- In a wholly mixed family, the smallest cluster through a vertex supplies
an opposite-sign vertex with the same kernel overlap as the diagonal. -/
lemma diagonal_of_mixed (hmixed : ∀ p t, t ∈ F.nodes p → F.Mixed p t)
    (p : P) (v : V) : ∃ u, F.kernel p v v ≤ F.toRawKernel.distance v u := by
  classical
  let S := (F.nodes p).filter fun t => v ∈ F.cluster p t
  by_cases hS : S.Nonempty
  · obtain ⟨t, ht, hmin⟩ := S.exists_min_image (fun t => (F.cluster p t).card) hS
    have ht' : t ∈ F.nodes p ∧ v ∈ F.cluster p t := Finset.mem_filter.mp ht
    have hsub (r : N) (hr : r ∈ F.nodes p) (hv : v ∈ F.cluster p r) :
        F.cluster p t ⊆ F.cluster p r := by
      rcases F.laminar p t ht'.1 r hr ⟨v, ht'.2, hv⟩ with htr | hrt
      · exact htr
      · have hcard := hmin r (Finset.mem_filter.mpr ⟨hr, hv⟩)
        have heq := Finset.eq_of_subset_of_card_le hrt hcard
        rw [heq]
    obtain ⟨a, ha, b, hb, hab⟩ := hmixed p t ht'.1
    have hop : ∃ u ∈ F.cluster p t, F.sign p v ≠ F.sign p u := by
      by_cases hva : F.sign p v = F.sign p a
      · exact ⟨b, hb, fun hvb => hab (hva.symm.trans hvb)⟩
      · exact ⟨a, ha, hva⟩
    obtain ⟨u, hu, hsign⟩ := hop
    have heq : F.kernel p v v = F.kernel p v u := by
      unfold kernel
      apply Finset.sum_congr rfl
      intro r hr
      by_cases hv : v ∈ F.cluster p r
      · simp only [hv, hsub r hr hv hu, and_self, if_true]
      · simp only [hv, false_and, if_false]
    refine ⟨u, ?_⟩
    rw [heq]
    exact F.kernel_le_distance_of_sign_ne p v u hsign
  · refine ⟨v, ?_⟩
    have hz : F.kernel p v v = 0 := by
      unfold kernel
      apply Finset.sum_eq_zero
      intro t ht
      have hv : v ∉ F.cluster p t := fun hv =>
        hS ⟨t, Finset.mem_filter.mpr ⟨ht, hv⟩⟩
      simp only [hv, false_and, if_false]
    rw [hz, F.distance_eq_sum]
    simp

/-- The mixed-node subfamily satisfies every hypothesis of the abstract bound. -/
def toGoodKernel : GoodKernel P V where
  toRawKernel := F.purify.toRawKernel
  nonneg := F.purify.kernel_nonneg
  symm := F.purify.kernel_symm
  positive := F.purify.kernel_positive
  tree := F.purify.kernel_tree
  diagonal := F.purify.diagonal_of_mixed (by
    classical
    intro p t ht
    exact (Finset.mem_filter.mp ht).2)

lemma toGoodKernel_distance (u v : V) :
    F.toGoodKernel.toRawKernel.distance u v = F.toRawKernel.distance u v :=
  F.purify_distance u v

lemma toGoodKernel_signed_le (u v : V) :
    F.toGoodKernel.toRawKernel.signed u v ≤ F.toRawKernel.signed u v :=
  F.purify_signed_le u v

/-- Generic purification, with exactly preserved distances and decreased signed entries. -/
theorem exists_goodKernel : ∃ K : GoodKernel P V,
    (∀ u v, K.toRawKernel.distance u v = F.toRawKernel.distance u v) ∧
      (∀ u v, K.toRawKernel.signed u v ≤ F.toRawKernel.signed u v) :=
  ⟨F.toGoodKernel, F.toGoodKernel_distance, F.toGoodKernel_signed_le⟩

/-- The cubic bound applies to arbitrary signed laminar families after purification. -/
theorem card_le_cube (hn : 1 < Fintype.card V)
    (hG : ∀ u v, u ≠ v → F.toRawKernel.signed u v < 0)
    (htri : ∀ a b v, F.toRawKernel.distance a b ≤
      2 * (F.toRawKernel.distance a v + F.toRawKernel.distance b v)) :
    Fintype.card V ≤ 16 * (Fintype.card P) ^ 3 := by
  apply F.toGoodKernel.card_le_cube hn
  · intro u v huv
    exact (F.toGoodKernel_signed_le u v).trans_lt (hG u v huv)
  · intro a b v
    simpa only [F.toGoodKernel_distance] using htri a b v

end SignedFamily

end Erdos126Aux
