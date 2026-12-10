import Submission.PowerCount

/-! # Plane partition: TwinPlaneCritical -/
noncomputable section
open MvPolynomial
open scoped Topology BigOperators
namespace Erdos104.TwinPlane
variable {σ α : Type*}
private theorem deriv_eval_update [DecidableEq σ] (p : MvPolynomial σ ℝ) (a : σ → ℝ) (i : σ) :
    HasDerivAt (fun t : ℝ => eval (Function.update a i t) p) (eval a (pderiv i p)) (a i) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa [pderiv_C] using (hasDerivAt_const (a i) r)
  | add p q hp hq => simpa only [map_add] using! hp.fun_add hq
  | mul_X p j hp =>
    by_cases h : j = i
    · subst j
      simpa [Function.update_eq_self, mul_comm, add_comm] using! hp.fun_mul (hasDerivAt_id (a i))
    · simpa [h, Function.update_of_ne, Function.update_eq_self, mul_comm] using!
        hp.fun_mul (hasDerivAt_const (a i) (a j))
private theorem deriv_zero (p : MvPolynomial σ ℝ) (a : σ → ℝ)
    (h : IsLocalMax (fun y => eval y p) a) (i : σ) : eval a (pderiv i p) = 0 := by
  classical
  have hm : IsLocalMax (fun y => eval y p) (Function.update a i (a i)) := by
    rwa [Function.update_eq_self]
  have hc : Continuous (fun t : ℝ => Function.update a i t) := continuous_const.update i continuous_id
  exact (hm.comp_continuous hc.continuousAt).hasDerivAt_eq_zero (deriv_eval_update p a i)
private theorem degree_partial (i : σ) (p : MvPolynomial σ ℝ) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  apply Finset.sup_le
  intro m hm
  have h : coeff (m + Finsupp.single i 1) p ≠ 0 := fun hc =>
    (MvPolynomial.mem_support_iff.mp hm) (by simp [coeff_pderiv, hc])
  have hh := le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  simp [Finsupp.sum_add_index'] at hh
  omega
variable [Fintype σ]
private def penalty (m : ℕ) : MvPolynomial σ ℝ := ∑ i, X i ^ (m + 1)
private lemma pderiv_penalty (m : ℕ) (i : σ) :
    pderiv i (penalty (σ := σ) m) = (m + 1 : ℕ) * (X i : MvPolynomial σ ℝ) ^ m := by
  classical
  rw [penalty, map_sum, Fintype.sum_eq_single i]
  · simp
  · intro j h
    simp [h]
private def objective (P : MvPolynomial σ ℝ) (B : ℝ) (m : ℕ) : MvPolynomial σ ℝ :=
  C B * P ^ 2 - penalty m
private lemma diag_critical (P : MvPolynomial σ ℝ) (B : ℝ) (m : ℕ) (a : σ → ℝ)
    (hm : IsLocalMax (fun y => eval y (objective P B m)) a) (i : σ) :
    a i ^ m = eval a (C (B / (m + 1 : ℕ)) * pderiv i (P^2)) := by
  have h := deriv_zero _ _ hm i
  simp only [objective, map_sub, pderiv_C_mul, pderiv_penalty, map_mul, eval_C, map_natCast,
    map_pow, eval_X] at h
  rw [map_mul, eval_C, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith
theorem pos_bound {ι : Type*} [Finite ι] (f : ι → ℝ) : ∃ R : ℝ, 0 < R ∧ ∀ i, f i < R := by
  obtain ⟨T, hT⟩ := Finite.bddAbove_range f
  refine ⟨max T 0 + 1, by linarith [le_max_right T 0], fun i => ?_⟩
  have h : f i ≤ T := hT (Set.mem_range_self i)
  linarith [le_max_left T 0]
theorem card_le_barrier [Fintype α] (K : α → Set (σ → ℝ)) (x : α → σ → ℝ)
    (P : MvPolynomial σ ℝ) (hx : ∀ a, x a ∈ K a) (hn : ∀ a, eval (x a) P ≠ 0)
    (hc : ∀ a, IsCompact (K a)) (hd : Pairwise fun a b => Disjoint (K a) (K b))
    (hopen : ∀ a y, y ∈ K a → eval y P ≠ 0 → K a ∈ 𝓝 y) :
    Fintype.card α ≤ (2 * P.totalDegree + 1)^Fintype.card σ := by
  classical
  let m := 2 * P.totalDegree + 1
  have he : Even (m + 1) := by rw [Nat.even_iff]; dsimp [m]; omega
  obtain ⟨B, -, hB⟩ := pos_bound (fun a => eval (x a) (penalty m) / (eval (x a) P)^2)
  let Q := objective P B m
  have hpos (a : α) : 0 < eval (x a) Q := by
    simp only [Q, objective, map_sub, map_mul, eval_C, map_pow, sub_pos]
    exact (div_lt_iff₀ (sq_pos_of_ne_zero (hn a))).mp (hB a)
  have hm (a : α) := (hc a).exists_isMaxOn ⟨x a, hx a⟩ Q.continuous_eval.continuousOn
  choose z hz hzmax using hm
  have hzn (a : α) : eval (z a) P ≠ 0 := by
    intro h
    have hp := (hpos a).trans_le (isMaxOn_iff.mp (hzmax a) (x a) (hx a))
    have hpen : 0 ≤ eval (z a) (penalty m) := by
      simp only [penalty, map_sum, map_pow, eval_X]
      exact Finset.sum_nonneg (fun i _ => he.pow_nonneg _)
    simp [Q, objective, h] at hp
    linarith
  have hinj : Function.Injective z := by
    intro a b heq
    by_contra hab
    exact Set.disjoint_left.mp (hd hab) (heq ▸ hz a) (hz b)
  let g i := C (B / (m + 1 : ℕ)) * pderiv i (P^2)
  apply PowerCount.card_le_of_leading_powers z hinj m g
  · intro i
    have h₁ := totalDegree_mul (C (B / (m + 1 : ℕ)) : MvPolynomial σ ℝ) (pderiv i (P^2))
    have h₂ := degree_partial i (P^2)
    have h₃ := totalDegree_pow P 2
    simp only [totalDegree_C, zero_add] at h₁
    exact h₁.trans_lt ((h₂.trans h₃).trans_lt (Nat.lt_succ_self _))
  · intro a i
    exact diag_critical P B m (z a) ((hzmax a).isLocalMax (hopen a _ (hz a) (hzn a))) i
end Erdos104.TwinPlane
