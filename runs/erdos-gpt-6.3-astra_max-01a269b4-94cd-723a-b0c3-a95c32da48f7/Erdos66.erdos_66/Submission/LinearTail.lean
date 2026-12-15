import Submission.GraphBase

/-! Exponential tails and counting bounds for independent Bernoulli draws. -/
namespace Erdos66
open Finset Real
noncomputable section

variable {V : Type}

open scoped Classical in
/-- Resampling one factor leaves all the other factors unchanged. -/
private lemma indep_avg_prod {X : Type} {μ : Law (V → X)} {s : Finset V} {L : V → Law X}
    (hi : μ.Indep s L) (f : V → X → ℝ) :
    μ.avg (fun ω ↦ ∏ i ∈ s, f i (ω i)) = ∏ i ∈ s, (L i).avg (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hs : μ.Indep s L := fun j hj ↦ hi j (mem_insert_of_mem hj)
    rw [hi i (mem_insert_self ..), prod_insert his, ← ih hs, mul_comm, ← μ.avg_mul]
    refine congrArg μ.avg (funext fun ω ↦ ?_)
    rw [mul_comm, ← (L i).avg_mul]
    refine congrArg (L i).avg (funext fun b ↦ ?_)
    rw [prod_insert his, Function.update_self]
    refine congrArg (f i b * ·) (prod_congr rfl fun j hj ↦ ?_)
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj his)]

/-- The tangent bound at `-x` gives `(1-x) exp x ≤ 1`. For negative `x`
we also use the tangent bound at `x` itself. -/
private lemma exp_upper_quadratic {x M : ℝ} (hM : 0 ≤ M) (hx : x ≤ M) :
    exp x ≤ 1 + x + x^2 * exp M := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  rcases le_total 0 x with h₀ | h₀
  · linear_combination (1 + x) * h + x^2 * exp_le_exp.mpr hx
  · have hn : 0 ≤ -x := neg_nonneg.mpr h₀
    linear_combination h + (-x) * add_one_le_exp x + x^2 * one_le_exp hM

private lemma exp_weight_bound {a lam w W : ℝ} (ha : |a| = lam) (hw : w ∈ Set.Icc 0 W) :
    exp (a*w) ≤ 1 + a*w + lam^2 * W * exp (lam*W) * w := by
  obtain ⟨hw₀, hwW⟩ := hw
  have hl : 0 ≤ lam := (abs_nonneg a).trans_eq ha
  have h : a*w ≤ lam*W := mul_le_mul ((le_abs_self a).trans_eq ha) hwW hw₀ hl
  refine (exp_upper_quadratic (mul_nonneg hl (hw₀.trans hwW)) h).trans ?_
  rw [mul_pow, ← sq_abs a, ha]
  linear_combination (lam^2 * exp (lam*W) * w) * hwW

/-- A single estimate for both signs of the exponential moment. -/
private lemma linear_mgf {μ : Law (V → Bool)} {s : Finset V} {w p : V → ℝ} {W a lam : ℝ}
    (hi : μ.Indep s (Law.bern p)) (hp : ∀ i ∈ s, p i ∈ Set.Icc 0 1)
    (hw : ∀ i ∈ s, w i ∈ Set.Icc 0 W) (ha : |a| = lam) :
    μ.avg (fun ω ↦ exp (a * linSum s w (draw ω))) ≤
      exp ((a + lam^2 * W * exp (lam*W)) * linSum s w p) := by
  simp only [linSum, draw, mul_sum, exp_sum]
  rw [indep_avg_prod hi (fun i b ↦ exp (a * (w i * bit b)))]
  apply prod_le_prod
  · intro i _
    rw [← (Law.bern p i).avg_const 0]
    exact (Law.bern p i).avg_mono fun _ ↦ (exp_pos _).le
  · intro i his
    rw [Law.bern_avg (hp i his)]
    simp [bit]
    refine le_trans ?_ (add_one_le_exp _)
    have hp₀ := (hp i his).1
    linear_combination p i * exp_weight_bound ha (hw i his)

private lemma exp_markov {Ω : Type} (μ : Law Ω) (X : Ω → ℝ) (c : ℝ) :
    μ.prob (fun ω ↦ c < X ω) ≤ μ.avg (fun ω ↦ exp (X ω)) * exp (-c) := by
  rw [← μ.avg_mul]
  refine μ.avg_mono fun ω ↦ ?_
  rw [← exp_add, ← sub_eq_add_neg]
  split
  · rename_i h
    exact one_le_exp (sub_nonneg.mpr h.le)
  · exact (exp_pos _).le

theorem linear_tail : LinearTail := by
  intro V μ s w p W t lam hi hp hw _ _ hl
  let P (a : ℝ) (ω : V → Bool) := lam*t + a * linSum s w p < a * linSum s w (draw ω)
  have hside (a : ℝ) (ha : |a| = lam) :
      μ.prob (P a) ≤ exp (-lam*t + lam^2 * W * exp (lam*W) * linSum s w p) := by
    refine (exp_markov μ (fun ω ↦ a * linSum s w (draw ω)) (lam*t + a * linSum s w p)).trans ?_
    refine (mul_le_mul_of_nonneg_right (linear_mgf hi hp hw ha) (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  rw [two_mul]
  refine (μ.prob_mono ?_).trans ((μ.prob_or_le (P lam) (P (-lam))).trans
    (add_le_add (hside lam (abs_of_pos hl)) (hside (-lam) (by rw [abs_neg, abs_of_pos hl]))))
  intro ω h
  rcases lt_abs.mp h with h | h
  · left
    dsimp only [P]
    linear_combination lam * h
  · right
    dsimp only [P]
    linear_combination lam * h

private lemma bern_all_true {μ : Law (V → Bool)} {s : Finset V} {p : V → ℝ}
    (hi : μ.Indep s (Law.bern p)) (hp : ∀ i ∈ s, p i ∈ Set.Icc 0 1) :
    μ.prob (fun ω ↦ ∀ i ∈ s, ω i = true) = ∏ i ∈ s, p i := by
  calc
    _ = μ.avg (fun ω ↦ ∏ i ∈ s, bit (ω i)) := by
      refine congrArg μ.avg (funext fun ω ↦ ?_)
      simp only [bit, Finset.prod_boole]
      split_ifs <;> rfl
    _ = ∏ i ∈ s, (Law.bern p i).avg bit := indep_avg_prod hi (fun _ ↦ bit)
    _ = _ := by
      refine prod_congr rfl fun i his ↦ ?_
      simp [Law.bern_avg (hp i his), bit]

/-- If there are at least `K` successes, some `K`-subset consists entirely of successes. -/
theorem bern_count {V : Type} (μ : Law (V → Bool)) (s : Finset V) (p : V → ℝ) (q : ℝ) (K : ℕ)
    (hi : μ.Indep s (Law.bern p)) (hp : ∀ i ∈ s, p i ∈ Set.Icc 0 q) (hp1 : q ≤ 1) (hq : 0 ≤ q) :
    μ.prob (fun ω ↦ K ≤ (s.filter fun i ↦ ω i = true).card) ≤ (s.card * q)^K := by
  let P (t : Finset V) (ω : V → Bool) := ∀ i ∈ t, ω i = true
  calc
    _ ≤ μ.prob (fun ω ↦ ∃ t ∈ s.powersetCard K, P t ω) := by
      refine μ.prob_mono fun ω h ↦ ?_
      obtain ⟨t, ht, hcard⟩ := exists_subset_card_eq h
      exact ⟨t, mem_powersetCard.mpr ⟨ht.trans (filter_subset _ _), hcard⟩,
        fun i hit ↦ (mem_filter.mp (ht hit)).2⟩
    _ ≤ ∑ t ∈ s.powersetCard K, μ.prob (P t) := μ.prob_union_le _ _
    _ ≤ ∑ _ ∈ s.powersetCard K, q^K := by
      refine sum_le_sum fun t ht ↦ ?_
      obtain ⟨hts, hcard⟩ := mem_powersetCard.mp ht
      have hi' : μ.Indep t (Law.bern p) := fun i hit ↦ hi i (hts hit)
      have hp' : ∀ i ∈ t, p i ∈ Set.Icc 0 1 := fun i hit ↦
        ⟨(hp i (hts hit)).1, (hp i (hts hit)).2.trans hp1⟩
      dsimp only [P]
      rw [bern_all_true hi' hp', ← hcard, ← prod_const]
      exact prod_le_prod (fun i hit ↦ (hp' i hit).1) (fun i hit ↦ (hp i (hts hit)).2)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_powersetCard, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq K)
      exact_mod_cast Nat.choose_le_pow s.card K

end
end Erdos66
