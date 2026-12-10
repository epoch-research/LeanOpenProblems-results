import Submission.E713.LatinMatching

/-! Good rows, short words in good rows, and the separation gap for short words. -/
namespace E713.LatinRound
noncomputable section
variable {X : Type*} [Fintype X] [Nonempty X]

private lemma pick_four (f g h j : X → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hh : ∀ i, 0 ≤ h i) (hj : ∀ i, 0 ≤ j i) {t : ℝ}
    (ht : avg f + avg g + avg h + avg j ≤ t) :
    ∃ i, f i ≤ t ∧ g i ≤ t ∧ h i ≤ t ∧ j i ≤ t := by
  obtain ⟨i, hi⟩ := exists_le_avg fun i => f i + g i + h i + j i
  simp only [avg_add] at hi
  have := hf i; have := hg i; have := hh i; have := hj i
  exact ⟨i, by linarith, by linarith, by linarith, by linarith⟩

namespace Rows
variable (R : Rows X)

/-- Fixed quantitative hypotheses after normalization. -/
structure Accurate : Prop where
  cell : avg R.cell ≤ 1/10^15
  invErr : avg R.invErr ≤ 1/10^15
  total : R.totalComm ≤ 3/10^15

def weight (i : X) := R.cell i + R.invErr i + R.central (R.u i)
def Good (i : X) : Prop := R.weight i ≤ 1/1000000

def Gen (a : P X) : Prop := a = 1 ∨ ∃ i, R.Good i ∧ a = R.u i
/-- Two-letter differences; the identity is allowed as either letter. -/
def Word (g : P X) : Prop := ∃ a b, R.Gen a ∧ R.Gen b ∧ g = a*b⁻¹

omit [Nonempty X] in
lemma bad_mass (H : R.Accurate) : (avg fun i => bit (¬R.Good i)) ≤ 1/10000 := by
  have h := markov (f := R.weight) (fun i => add_nonneg (add_nonneg (R.cell_nn i)
    (R.invErr_nn i)) (R.central_nn _)) (by norm_num : (0:ℝ) < 1/1000000)
  change 1/1000000 * (avg fun i => bit (¬R.Good i)) ≤ avg (fun i => R.cell i + R.invErr i + R.central (R.u i)) at h
  simp only [avg_add] at h
  change _ ≤ _ + _ + R.totalComm at h
  linarith [H.cell, H.invErr, H.total]

omit [Nonempty X] in
lemma good_components {i : X} (hi : R.Good i) :
    R.cell i ≤ 1/1000000 ∧ R.invErr i ≤ 1/1000000 ∧ R.central (R.u i) ≤ 1/1000000 := by
  change R.cell i + R.invErr i + R.central (R.u i) ≤ _ at hi
  have := R.cell_nn i; have := R.invErr_nn i; have := R.central_nn (R.u i)
  exact ⟨by linarith, by linarith, by linarith⟩

lemma good_dist {i j : X} (hi : R.Good i) (hj : R.Good j) (h : i ≠ j) :
    99/100 ≤ d (R.u i) (R.u j) := by
  linarith [R.separation h, (R.good_components hi).1, (R.good_components hj).1]

omit [Nonempty X] in
private lemma good_of_small {i : X} (h : bit (¬R.Good i) ≤ 1/100) : R.Good i :=
  Classical.not_not.mp (not_of_bit_lt (lt_of_le_of_lt h (by norm_num)))

lemma gen_central {a : P X} (ha : R.Gen a) : R.central a ≤ 1/1000000 := by
  rcases ha with rfl | ⟨i, hi, rfl⟩
  · simp
  · exact (R.good_components hi).2.2

omit [Nonempty X] in
lemma word_one : R.Word 1 := ⟨1, 1, Or.inl rfl, Or.inl rfl, by simp⟩
omit [Nonempty X] in
lemma word_good {i : X} (hi : R.Good i) : R.Word (R.u i) :=
  ⟨R.u i, 1, Or.inr ⟨i, hi, rfl⟩, Or.inl rfl, by simp⟩

lemma word_central {g : P X} (hg : R.Word g) : R.central g ≤ 2/1000000 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hg
  have h := R.central_mul a b⁻¹
  rw [central_inv] at h
  linarith [R.gen_central ha, R.gen_central hb]

lemma small_matching (H : R.Accurate) {g : P X} (hg : R.central g ≤ 4/1000000) :
    ∃ σ : P X, (avg fun i => d (g*R.u i) (R.u (σ i))) ≤ 1/100000 := by
  obtain ⟨σ, hσ⟩ := R.matching g
  exact ⟨σ, by linarith [H.cell, H.total]⟩

private lemma partner (H : R.Accurate) {g : P X} (hg : R.central g ≤ 4/1000000) :
    ∃ i j, R.Good i ∧ R.Good j ∧ d (g*R.u i) (R.u j) ≤ 1/100 ∧ cd g (R.u i) ≤ 1/100 := by
  obtain ⟨σ, hσ⟩ := R.small_matching H hg
  have hσ' := avg_perm σ (fun i => bit (¬R.Good i))
  obtain ⟨i, hi, hj, hd, hc⟩ := pick_four (fun i => bit (¬R.Good i)) (fun i => bit (¬R.Good (σ i)))
    (fun i => d (g*R.u i) (R.u (σ i))) (fun i => cd g (R.u i)) (fun _ => bit_nonneg _)
    (fun _ => bit_nonneg _) (fun _ => d_nonneg ..) (fun _ => cd_nonneg ..) (t := 1/100) (by
      rw [hσ']; change _ + _ + _ + R.central g ≤ _; linarith [R.bad_mass H])
  exact ⟨i, σ i, R.good_of_small hi, R.good_of_small hj, hd, hc⟩

lemma word_closed (H : R.Accurate) {g h : P X} (hg : R.Word g) (hh : R.Word h) :
    ∃ z, R.Word z ∧ d z (g*h) ≤ 1/100 := by
  obtain ⟨i,j,hi,hj,hm,_⟩ := R.partner H (g := g*h) (by
    linarith [R.central_mul g h, R.word_central hg, R.word_central hh])
  refine ⟨R.u j * (R.u i)⁻¹, ⟨R.u j, R.u i, Or.inr ⟨j, hj, rfl⟩, Or.inr ⟨i, hi, rfl⟩, rfl⟩, ?_⟩
  rw [← d_right _ _ (R.u i), inv_mul_cancel_right, d_symm]
  exact hm

/-- Match `g*a` to `b` with `a,b` good and `a` nearly commuting with `g`.
Then the square of `g` is near the identity since both row squares are. -/
lemma word_square (H : R.Accurate) {g : P X} (hg : R.Word g) : d (g*g) 1 ≤ 4/100 := by
  obtain ⟨i,j,hi,hj,hm,hc⟩ := R.partner H (g := g) (by linarith [R.word_central hg])
  have hi' : d (R.u i) (R.u i)⁻¹ ≤ 1/1000000 := (R.good_components hi).2.1
  have hj' : d (R.u j) (R.u j)⁻¹ ≤ 1/1000000 := (R.good_components hj).2.1
  linarith [square_bound g (R.u i) (R.u j)]

lemma word_gap (H : R.Accurate) {g h : P X} (hg : R.Word g) (hh : R.Word h) :
    d g h ≤ 2/100 ∨ 9/10 ≤ d g h := by
  obtain ⟨σ, hs⟩ := R.small_matching H (g := g) (by linarith [R.word_central hg])
  obtain ⟨ρ, hr⟩ := R.small_matching H (g := h) (by linarith [R.word_central hh])
  obtain ⟨i, hi, hj, hd, he⟩ := pick_four (fun i => bit (¬R.Good (σ i))) (fun i => bit (¬R.Good (ρ i)))
    (fun i => d (g*R.u i) (R.u (σ i))) (fun i => d (h*R.u i) (R.u (ρ i)))
    (fun _ => bit_nonneg _) (fun _ => bit_nonneg _) (fun _ => d_nonneg ..) (fun _ => d_nonneg ..)
    (t := 1/100) (by rw [avg_perm σ (fun i => bit (¬R.Good i)), avg_perm ρ (fun i => bit (¬R.Good i))]; linarith [R.bad_mass H])
  by_cases hij : σ i = ρ i
  · left
    rw [hij] at hd
    have ht := d_tri (g*R.u i) (R.u (ρ i)) (h*R.u i)
    rw [d_right, d_symm (R.u (ρ i))] at ht
    linarith
  · right
    have ht := d_tri (R.u (σ i)) (g*R.u i) (R.u (ρ i))
    rw [d_symm (R.u (σ i)) (g*R.u i)] at ht
    have ht' := d_tri (g*R.u i) (h*R.u i) (R.u (ρ i))
    rw [d_right] at ht'
    linarith [R.good_dist (R.good_of_small hi) (R.good_of_small hj) hij]

end Rows
end
end E713.LatinRound
