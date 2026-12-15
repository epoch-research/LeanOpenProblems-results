import Submission.PairBound

/-! # Summing the pair prices over shapes of all depths -/

namespace Erdos7.Pairs
open Finset Prefix

/-- Contribution at a terminal index. -/
def loss (p : ℕ) : ℚ := 25 / 16 / ((p : ℚ) - 1) ^ 2

/-- Multiplicative cost at each preceding index. -/
def growth (p : ℕ) : ℚ := 1 + 5 / 4 * ((3 * (p : ℚ) - 1) / (p - 1 : ℚ)^2)

lemma growth_ge (p : ℕ) (hp : 1 < p) : 1 ≤ growth p := by
  unfold growth
  have h : (1 : ℚ) < p := by exact_mod_cast hp
  have h' : 0 ≤ 3 * (p : ℚ) - 1 := by linarith
  exact le_add_of_nonneg_right (by positivity)

private def M (p k : ℕ) : ℚ := 1 / (p : ℚ) ^ k

private lemma sum_M {p : ℕ} (hp : 1 < p) (K : ℕ) :
    (∑ i ∈ range K, M p (i+1)) ≤ 1 / ((p : ℚ) - 1) := by
  have h : (1 : ℚ) < p := by exact_mod_cast hp
  have h0 : (0 : ℚ) < p := by linarith
  have h2 : 0 < (p : ℚ) - 1 := sub_pos.mpr h
  induction K with
  | zero => rw [sum_range_zero]; positivity
  | succ K ih =>
    rw [sum_range_succ']
    have he : (∑ i ∈ range K, M p (i+1+1)) = (∑ i ∈ range K, M p (i+1)) / p := by
      rw [sum_div]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [M, M, pow_succ, div_mul_eq_div_div]
    rw [he, M, pow_one]
    apply (add_le_add_left (div_le_div_of_nonneg_right ih h0.le) _).trans
    apply le_of_eq
    field_simp
    ring

private lemma sum_max {p : ℕ} (hp : 1 < p) (K : ℕ) :
    (∑ i ∈ range (K+1), ∑ j ∈ range (K+1), M p (max i j)) ≤
      1 + ((3 * (p : ℚ) - 1) / (p - 1 : ℚ)^2) := by
  have h : (1 : ℚ) < p := by exact_mod_cast hp
  have h0 : (0 : ℚ) < p := by linarith
  have h2 : 0 < (p : ℚ) - 1 := sub_pos.mpr h
  have h1 : 0 ≤ (3 * (p : ℚ) - 1) / (p - 1 : ℚ)^2 := by
    have : 0 ≤ 3 * (p : ℚ) - 1 := by linarith
    positivity
  induction K with
  | zero => simpa [M] using (le_add_of_nonneg_right h1 (a := 1))
  | succ K ih =>
    have he : (∑ i ∈ range (K+1+1), ∑ j ∈ range (K+1+1), M p (max i j)) =
        (∑ i ∈ range (K+1), ∑ j ∈ range (K+1), M p (max i j)) / p +
        (∑ i ∈ range (K+1), M p (i+1)) + (∑ j ∈ range (K+1), M p (j+1)) + 1 := by
      have e (i j : ℕ) : M p (max (i+1) (j+1)) = M p (max i j) / p := by
        rw [Nat.succ_max_succ, M, M, pow_succ, div_mul_eq_div_div]
      rw [sum_range_succ']
      simp_rw [sum_range_succ' (n := K+1), e, Nat.max_zero, Nat.zero_max]
      rw [sum_add_distrib]
      simp only [← sum_div, show M p 0 = 1 by simp [M]]
      ring
    rw [he]
    apply (add_le_add_left (add_le_add (add_le_add (div_le_div_of_nonneg_right ih h0.le)
      (sum_M hp _)) (sum_M hp _)) _).trans
    apply le_of_eq
    field_simp
    ring

private lemma sum_mass {p : ℕ} (hp : 1 < p) (K : ℕ) :
    (∑ i ∈ range (K+1), mass p i) ≤ 1 / ((p : ℚ) - 1) := by
  rw [sum_range_succ']
  simpa [mass, M] using sum_M hp K

private lemma sum_gain {p : ℕ} (hp : 1 < p) (K : ℕ) :
    (∑ i ∈ range (K+1), ∑ j ∈ range (K+1), gain p i j) ≤ growth p := by
  have he (i j : ℕ) : gain p i j =
      5/4 * M p (max i j) - 1/4 * (stop i * stop j) := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [hi,hj,gain,M,stop] <;> ring
  simp_rw [he]
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul]
  have hs : ∑ i ∈ range (K+1), stop i = 1 := by simp [stop]
  rw [hs]
  unfold growth
  linarith [sum_max hp K]

variable {I : Type} [LinearOrder I] (p : I → ℕ)

/-- Upper bound on the sum of all pair prices. -/
def cost (S : Finset I) :=
  ∑ i ∈ S, loss (p i) * ∏ j ∈ S, if j < i then growth (p j) else 1

lemma cost_step {S : Finset I} {i : I} (hi : ∀ j ∈ S, i < j) :
    cost p (insert i S) = loss (p i) + growth (p i) * cost p S := by
  have hn : i ∉ S := fun h ↦ lt_irrefl _ (hi i h)
  unfold cost
  rw [sum_insert hn, prod_insert hn, if_neg (lt_irrefl _),
    prod_eq_one (fun j hj ↦ if_neg (hi j hj).not_gt), one_mul, mul_one, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [prod_insert hn, if_pos (hi j hj), mul_left_comm]

private lemma factor_cost (hp : ∀ i, 1 < p i) (K : ℕ) (i j : I) :
    (∑ k ∈ range (K+1), ∑ l ∈ range (K+1), factor p i j k l) ≤
      (if j = i then 1 / (p j - 1 : ℚ)^2 else 1) *
      (if j < i then growth (p j) else 1) := by
  rcases lt_trichotomy j i with h|h|h
  · simp only [factor, if_pos h, if_neg h.ne, one_mul]
    exact sum_gain (hp j) _
  · subst j
    simp only [factor, lt_self_iff_false, ↓reduceIte, mul_one, ← mul_sum, ← sum_mul]
    rw [← sq, ← (one_pow 2 : (1 : ℚ)^2 = 1), ← div_pow]
    exact pow_le_pow_left₀ (sum_nonneg (fun _ _ ↦ by unfold mass; split <;> positivity))
      (sum_mass (hp i) K) _
  · have hs : ∑ i ∈ range (K+1), stop i = 1 := by simp [stop]
    simp only [factor, if_neg h.not_gt, if_neg h.ne', ← mul_sum, ← sum_mul, hs, le_refl]

variable [Fintype I]

private lemma factor_sum (i : I) (K : ℕ) :
    (∑ u ∈ shapes I K, ∑ v ∈ shapes I K, ∏ j, factor p i j (u j) (v j)) =
      ∏ j, ∑ k ∈ range (K+1), ∑ l ∈ range (K+1), factor p i j k l := by
  unfold shapes
  simp_rw [← prod_univ_sum]
  exact (prod_univ_sum (fun _ : I ↦ range (K+1)) (fun j k ↦ ∑ l ∈ range (K+1), factor p i j k l)).symm

lemma total_le_cost (hp : ∀ i, 1 < p i) (K : ℕ) :
    budget p univ (shapes I K) ≤ cost p univ := by
  unfold budget fee cost
  simp_rw [← mul_sum]
  have rearrange {α β : Type} (s : Finset α) (t : Finset β) (f : α → α → β → ℚ) :
      (∑ u ∈ s, ∑ v ∈ s, ∑ i ∈ t, f u v i) = ∑ i ∈ t, ∑ u ∈ s, ∑ v ∈ s, f u v i := by
    conv_lhs => arg 2; ext; rw [sum_comm]
    rw [sum_comm]
  rw [rearrange, mul_sum]
  apply sum_le_sum
  intro i _
  rw [factor_sum]
  have hb := prod_le_prod (s := univ) (fun j _ ↦ sum_nonneg fun _ _ ↦
    sum_nonneg fun _ _ ↦ factor_nn p i j _ _) (fun j _ ↦ factor_cost p hp K i j)
  rw [prod_mul_distrib, prod_ite_eq', if_pos (mem_univ i)] at hb
  unfold loss
  rw [div_eq_mul_one_div (25 / 16 : ℚ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

/-- Necessary condition for a distinct-shape cover on prime-power axes. -/
theorem cost_ge_one (hp : ∀ i, 1 < p i) {K : ℕ} {a : (I → ℕ) → ℤ}
    (h : Covered p K a) : 1 ≤ cost p univ := by
  have h1 : Covers p a univ (shapes I K) := by
    intro x
    obtain ⟨e, he, hn, hit⟩ := h x
    refine ⟨e, he, ?_, fun i _ ↦ hit i⟩
    by_contra! hz
    exact hn (funext (fun i ↦ hz i (mem_univ i)))
  exact (one_le_budget p a K univ _ (fun i ↦ Nat.zero_lt_of_lt (hp i))
    (fun _ hu ↦ mem_shapes.mp hu) h1).trans (total_le_cost p hp K)

end Erdos7.Pairs
