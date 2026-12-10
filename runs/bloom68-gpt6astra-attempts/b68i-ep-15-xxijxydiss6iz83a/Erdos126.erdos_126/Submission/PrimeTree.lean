import Submission.KernelDefs

/-! A finite nested-partition construction, with all one-sign classes removed. -/

open scoped BigOperators

namespace Erdos126Kernel.PrimeTree

noncomputable section

variable {ι β : Type*}

/-- A class is retained exactly when it contains both signs. -/
def Mixed (bit : ι → Bool) (f : ι → β) (b : β) : Prop :=
  ∃ i j, f i = b ∧ f j = b ∧ bit i ≠ bit j

lemma mixed_iff (bit : ι → Bool) (f : ι → β) (i : ι) :
    Mixed bit f (f i) ↔ ∃ j, bit i ≠ bit j ∧ f i = f j := by
  constructor
  · rintro ⟨j, k, hj, hk, hbit⟩
    by_cases h : bit i = bit j
    · exact ⟨k, by simpa [h] using hbit, hk.symm⟩
    · exact ⟨j, h, hj.symm⟩
  · rintro ⟨j, hbit, h⟩
    exact ⟨i, j, rfl, h.symm, hbit⟩

/-- The Gram kernel of the retained classes in one partition. -/
def level (bit : ι → Bool) (f : ι → β) (i j : ι) : ℝ := by
  classical
  exact if Mixed bit f (f i) ∧ f i = f j then 1 else 0

lemma level_nonneg (bit : ι → Bool) (f : ι → β) (i j : ι) :
    0 ≤ level bit f i j := by
  classical
  unfold level
  split_ifs <;> norm_num

lemma level_symm (bit : ι → Bool) (f : ι → β) (i j : ι) :
    level bit f i j = level bit f j i := by
  classical
  by_cases h : f i = f j
  · simp [level, h]
  · simp [level, h, Ne.symm h]

open Classical in
lemma level_opposite (bit : ι → Bool) (f : ι → β) (i j : ι)
    (hbit : bit i ≠ bit j) :
    level bit f i j = if f i = f j then 1 else 0 := by
  classical
  by_cases h : f i = f j
  · have hm := (mixed_iff bit f i).mpr ⟨j, hbit, h⟩
    simp [level, ← h, hm]
  · simp [level, h]

open Classical in
lemma level_le (bit : ι → Bool) (f : ι → β) (i j : ι) :
    level bit f i j ≤ if f i = f j then 1 else 0 := by
  classical
  by_cases h : f i = f j <;> simp [level, h]
  split_ifs <;> norm_num

variable [Fintype ι]

open Classical in
/-- The usual sum-of-rank-one representation, indexed by the finite image. -/
lemma level_gram (bit : ι → Bool) (f : ι → β) (i j : ι) :
    level bit f i j =
      ∑ b ∈ Finset.univ.image f,
        (if Mixed bit f b ∧ f i = b then (1 : ℝ) else 0) *
        (if Mixed bit f b ∧ f j = b then (1 : ℝ) else 0) := by
  classical
  rw [Finset.sum_eq_single (f i)]
  · by_cases h : f i = f j
    · simp only [level, ← h, and_true]
      split_ifs <;> norm_num
    · simp [level, h, Ne.symm h]
  · intro b hb hbi
    have hi : f i ≠ b := Ne.symm hbi
    simp [hi]
  · simp

lemma quad_gram {γ : Type*} (s : Finset γ) (v : γ → ι → ℝ) (x : ι → ℝ) :
    quad (fun i j ↦ ∑ b ∈ s, v b i * v b j) x =
      ∑ b ∈ s, (∑ i, x i * v b i) ^ 2 := by
  classical
  unfold quad
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma level_psd (bit : ι → Bool) (f : ι → β) (x : ι → ℝ) :
    0 ≤ quad (level bit f) x := by
  classical
  have heq : level bit f = fun i j ↦
      ∑ b ∈ Finset.univ.image f,
        (if Mixed bit f b ∧ f i = b then (1 : ℝ) else 0) *
        (if Mixed bit f b ∧ f j = b then (1 : ℝ) else 0) := by
    funext i j
    exact level_gram bit f i j
  rw [heq, quad_gram]
  exact Finset.sum_nonneg fun b hb ↦ sq_nonneg _

/-- Sum over depths; repeated classes at different depths remain distinct terms. -/
def kernel (bit : ι → Bool) (f : ℕ → ι → β) (N : ℕ) (i j : ι) : ℝ :=
  ∑ t ∈ Finset.range N, level bit (f t) i j

omit [Fintype ι] in
lemma kernel_nonneg (bit : ι → Bool) (f : ℕ → ι → β) (N : ℕ) (i j : ι) :
    0 ≤ kernel bit f N i j := by
  exact Finset.sum_nonneg fun t ht ↦ level_nonneg bit (f t) i j

omit [Fintype ι] in
lemma kernel_symm (bit : ι → Bool) (f : ℕ → ι → β) (N : ℕ) (i j : ι) :
    kernel bit f N i j = kernel bit f N j i := by
  exact Finset.sum_congr rfl fun t ht ↦ level_symm bit (f t) i j

lemma quad_sum {γ : Type*} (s : Finset γ) (M : γ → ι → ι → ℝ) (x : ι → ℝ) :
    quad (fun i j ↦ ∑ b ∈ s, M b i j) x = ∑ b ∈ s, quad (M b) x := by
  unfold quad
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

lemma kernel_psd (bit : ι → Bool) (f : ℕ → ι → β) (N : ℕ) (x : ι → ℝ) :
    0 ≤ quad (kernel bit f N) x := by
  unfold kernel
  rw [quad_sum]
  exact Finset.sum_nonneg fun t ht ↦ level_psd bit (f t) x

omit [Fintype ι] in
/-- In a nested sequence of partitions, the deepest retained class supplies
an opposite-sign witness for the entire diagonal. -/
lemma kernel_diag_control (bit : ι → Bool) (f : ℕ → ι → β) (N : ℕ)
    (nested : ∀ s t, s ≤ t → ∀ i j, f t i = f t j → f s i = f s j)
    (i : ι) :
    kernel bit f N i i = 0 ∨
      ∃ j, bit i ≠ bit j ∧ kernel bit f N i i = kernel bit f N i j := by
  classical
  let S := (Finset.range N).filter fun t ↦ Mixed bit (f t) (f t i)
  by_cases hS : S.Nonempty
  · let m := S.max' hS
    have hm : m ∈ S := Finset.max'_mem S hS
    have hmm : Mixed bit (f m) (f m i) := (Finset.mem_filter.mp hm).2
    obtain ⟨j, hbit, hlabel⟩ := (mixed_iff bit (f m) i).mp hmm
    right
    refine ⟨j, hbit, Finset.sum_congr rfl ?_⟩
    intro t ht
    by_cases hmix : Mixed bit (f t) (f t i)
    · have htm : t ≤ m := Finset.le_max' S t (Finset.mem_filter.mpr ⟨ht, hmix⟩)
      have heq := nested t m htm i j hlabel
      simp [level, heq]
    · simp [level, hmix]
  · left
    apply Finset.sum_eq_zero
    intro t ht
    have hmix : ¬Mixed bit (f t) (f t i) := by
      intro h
      exact hS ⟨t, Finset.mem_filter.mpr ⟨ht, h⟩⟩
    simp [level, hmix]

end
end Erdos126Kernel.PrimeTree
