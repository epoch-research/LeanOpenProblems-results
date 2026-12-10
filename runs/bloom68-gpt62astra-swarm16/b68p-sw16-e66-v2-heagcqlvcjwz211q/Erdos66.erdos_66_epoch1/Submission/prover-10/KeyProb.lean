import Submission.ProductBernoulli

/-! Elementary union inequalities and Markov estimates for the finite Bernoulli law. -/
namespace Erdos66.ProductBernoulli
open Finset
variable {V ι : Type*} [DecidableEq V]

lemma expect_hit {U T : Finset V} (hT : T ⊆ U) (p : V → ℝ) :
    Expect U p (hit T) = coeff p T := by
  simpa using expect_hit_mul hT p (fun _ ↦ (1 : ℝ))

lemma prob_nonneg {U : Finset V} {p : V → ℝ} (hp : Legal p) (E : Set (Finset V)) :
    0 ≤ prob U p E := by
  classical
  exact expect_nonneg hp (fun s _ ↦ by split <;> norm_num)

lemma prob_le_one {U : Finset V} {p : V → ℝ} (hp : Legal p) (E : Set (Finset V)) :
    prob U p E ≤ 1 := by
  classical
  unfold prob
  rw [← expect_one U p]
  apply expect_mono hp
  intro s hs
  split <;> norm_num

lemma prob_subsets (U : Finset V) (p : V → ℝ) : prob U p {s | s ⊆ U} = 1 := by
  classical
  unfold prob
  rw [← expect_one U p]
  apply expect_congr
  intro s hs; simp [hs]

lemma prob_mono {U : Finset V} {p : V → ℝ} (hp : Legal p) {A B : Set (Finset V)}
    (h : ∀ s ⊆ U, s ∈ A → s ∈ B) : prob U p A ≤ prob U p B := by
  classical
  apply expect_mono hp
  intro s hs
  by_cases ha : s ∈ A
  · simp [ha, h s hs ha]
  · simp [ha]; split <;> norm_num

lemma prob_cylinder {U T : Finset V} (hTU : T ⊆ U) (p : V → ℝ) :
    prob U p {s | T ⊆ s} = coeff p T := by
  classical
  rw [← expect_hit hTU p, prob]
  apply expect_congr; intro s hs; simp only [hit, Set.mem_setOf_eq]

lemma prob_finUnion_le (U : Finset V) {p : V → ℝ} (hp : Legal p) (E : Finset ι)
    (F : ι → Set (Finset V)) :
    prob U p {s | ∃ i ∈ E, s ∈ F i} ≤ ∑ i ∈ E, prob U p (F i) := by
  classical
  simp only [prob, ← expect_sum]
  apply expect_mono hp
  intro s hs
  split_ifs with h
  · obtain ⟨i,hi,hs⟩ := h
    exact le_trans (by simp [hs] : 1 ≤ (if s ∈ F i then 1 else 0 : ℝ))
      (Finset.single_le_sum (f := fun j ↦ (if s ∈ F j then (1:ℝ) else 0)) (fun j hj ↦ by positivity) hi)
  · exact Finset.sum_nonneg (fun j _ ↦ by positivity)

lemma exists_of_prob_lt_one (U : Finset V) {p : V → ℝ} (hp : Legal p) (A : Set (Finset V))
    (hA : prob U p A < 1) : ∃ s ⊆ U, s ∉ A := by
  classical
  by_contra! hn
  have h : prob U p {s | s ⊆ U} ≤ prob U p A := prob_mono hp (fun s hs _ ↦ hn s hs)
  rw [prob_subsets] at h
  linarith

/-- A `Finset`-expectation bound on an indicator majorized by a nonnegative random variable. -/
lemma markov_of_event {U : Finset V} {p : V → ℝ} (hp : Legal p)
    {f : Finset V → ℝ} (hpos : ∀ s ⊆ U, 0 ≤ f s) (t : ℝ) (A : Set (Finset V))
    (hf : ∀ s ⊆ U, s ∈ A → t ≤ f s) : t * prob U p A ≤ Expect U p f := by
  classical
  rw [prob, ← expect_const_mul]
  apply expect_mono hp
  intro s hs
  split_ifs with h <;> simp
  · exact hf s hs h
  · exact hpos s hs

lemma prob_le_exp_sub_of_exp_bound {U : Finset V} {p : V → ℝ} {f : Finset V → ℝ}
    (hp : Legal p) (hpos : ∀ s ⊆ U, 0 ≤ f s) (logt logE : ℝ) (A : Set (Finset V))
    (hf : ∀ s ⊆ U, s ∈ A → Real.exp logt ≤ f s) (hE : Expect U p f ≤ Real.exp logE) :
    prob U p A ≤ Real.exp (logE - logt) := by
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact (markov_of_event hp hpos _ A hf).trans hE

end Erdos66.ProductBernoulli
