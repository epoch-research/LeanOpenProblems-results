import FormalConjecturesUtil

/-!
# Bounded differences for uniform finite products

Uniformly averaging all assignments `x : ι → β` is the product law of independent
uniform coordinates. The hypotheses below are pointwise and use no measurable spaces. Use
`classical` to supply `[DecidableEq ι]` if needed; it is used only for the finite enumeration
of the assignment space.

* `BoundedDifferences.upper_tail`, `.lower_tail`, and `.two_sided` bound uniform count
  probabilities. `𝔼 y, F y` is `(∑ y, F y) / Fintype.card (ι → β)` by
  `Fintype.expect_eq_sum_div_card`.
* The `_of_sum_sq_le` variants allow any upper bound on the sum of squared sensitivities.
* `exists_forall_abs_sub_expect_lt_of_common_bound` chooses one assignment good for a
  whole finite family when the union bound, `card κ * 2 * exp (-(2*t^2)/V)`, is below one.
-/

open scoped BigOperators Classical

namespace FiniteConcentration

/-- Changing just coordinate `i` changes `F` by at most `c i`. -/
def BoundedDifferences {ι β : Type*} (F : (ι → β) → ℝ) (c : ι → ℝ) : Prop :=
  ∀ (i : ι) (x y : ι → β), (∀ j, j ≠ i → x j = y j) → |F x - F y| ≤ c i

/-- Equivalent formulation convenient when a sensitivity estimate is proved using `update`. -/
theorem boundedDifferences_iff_update {ι β : Type*} [DecidableEq ι]
    {F : (ι → β) → ℝ} {c : ι → ℝ} : BoundedDifferences F c ↔
      ∀ (i : ι) (x : ι → β) (a : β), |F (Function.update x i a) - F x| ≤ c i := by
  constructor
  · intro h i x a
    exact h i _ x (fun j hj ↦ Function.update_of_ne hj _ _)
  · intro h i x y hxy
    have hu : Function.update y i (x i) = x := by
      funext j
      by_cases hj : j = i
      · subst j; exact Function.update_self ..
      · simpa only [Function.update_of_ne hj] using (hxy j hj).symm
    simpa only [hu] using h i y (x i)

/-- Uniform probability as a fraction of assignments. -/
noncomputable def prob {α : Type*} [Fintype α] (p : α → Prop) : ℝ :=
  ((Finset.univ.filter p).card : ℝ) / Fintype.card α

open MeasureTheory ProbabilityTheory in
private theorem integral_uniform_eq_expect {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ x, f x ∂(PMF.uniformOfFintype α).toMeasure = 𝔼 x, f x := by
  simp [PMF.integral_eq_sum, Fintype.expect_eq_sum_div_card, PMF.uniformOfFintype_apply,
    div_eq_inv_mul, Finset.mul_sum]

/-- The one-coordinate step is Hoeffding's lemma for the uniform measure. -/
private theorem expect_exp_of_range {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (c : ℝ) (hf : ∀ x y, |f x - f y| ≤ c) (s : ℝ) :
    (𝔼 x, Real.exp (s * (f x - 𝔼 y, f y))) ≤ Real.exp (s ^ 2 * c ^ 2 / 8) := by
  let : MeasurableSpace α := ⊤
  let μ := (PMF.uniformOfFintype α).toMeasure
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hb : ∀ x, f x ∈ Set.Icc (f a) (f a + c) := fun x ↦
    ⟨ha x (Finset.mem_univ _), by linarith [(le_abs_self _).trans (hf x a)]⟩
  have h := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ)
    (Measurable.of_discrete (f := f)).aemeasurable (Filter.Eventually.of_forall hb)).mgf_le s
  simp only [ProbabilityTheory.mgf, μ, integral_uniform_eq_expect] at h
  refine h.trans_eq ?_
  congr 1
  simp [Real.nnnorm_of_nonneg (show 0 ≤ c by simpa using hf a a)]
  ring

private theorem expect_comp_equiv {α γ : Type*} [Fintype α] [Fintype γ]
    (e : α ≃ γ) (f : γ → ℝ) : (𝔼 x, f (e x)) = 𝔼 y, f y :=
  Fintype.expect_equiv e _ _ fun _ ↦ rfl

private theorem expect_cons {n : ℕ} {β : Type*} [Fintype β]
    (f : (Fin (n + 1) → β) → ℝ) :
    (𝔼 x, f x) = 𝔼 a, 𝔼 x, f (Fin.cons a x) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ β)
  rw [← expect_comp_equiv e f, ← Finset.univ_product_univ, Finset.expect_product]
  rfl

/-- Induction on the number of coordinates. For each possible head `a`, first
center the remaining function at its own mean `g a`; then control `g` itself. -/
private theorem mgf_fin {β : Type*} [Fintype β] [Nonempty β] (n : ℕ)
    (F : (Fin n → β) → ℝ) (c : Fin n → ℝ) (hF : BoundedDifferences F c) (s : ℝ) :
    (𝔼 x, Real.exp (s * (F x - 𝔼 y, F y))) ≤ Real.exp (s ^ 2 * (∑ i, c i ^ 2) / 8) := by
  induction n with
  | zero =>
    let x₀ : Fin 0 → β := Fin.elim0
    have hconst : F = fun _ ↦ F x₀ := funext fun x ↦ congrArg F (Subsingleton.elim x x₀)
    rw [hconst]
    simp
  | succ n ih =>
    let f (a : β) (x : Fin n → β) := F (Fin.cons a x)
    let g (a : β) := 𝔼 x, f a x
    let S := ∑ i : Fin n, c i.succ ^ 2
    have htail (a : β) : BoundedDifferences (f a) (fun i ↦ c i.succ) := by
      intro i x y hxy
      apply hF i.succ
      intro j hj
      cases j using Fin.cases with
      | zero => rfl
      | succ j => simpa using hxy j (fun h ↦ hj (congrArg Fin.succ h))
    have hhead (a b : β) : |g a - g b| ≤ c 0 := by
      change |(𝔼 x, f a x) - 𝔼 x, f b x| ≤ _
      rw [← Finset.expect_sub_distrib]
      apply (Finset.abs_expect_le _ _).trans
      apply Finset.expect_le Finset.univ_nonempty
      intro x _
      apply hF 0
      intro j hj
      cases j using Fin.cases with
      | zero => contradiction
      | succ j => rfl
    have hmean : (𝔼 y, F y) = 𝔼 b, g b := expect_cons F
    have hinner (a : β) :
        (𝔼 x, Real.exp (s * (f a x - 𝔼 b, g b))) ≤
          Real.exp (s * (g a - 𝔼 b, g b)) * Real.exp (s ^ 2 * S / 8) := by
      calc
        _ = 𝔼 x, Real.exp (s * (g a - 𝔼 b, g b)) * Real.exp (s * (f a x - g a)) := by
          apply Finset.expect_congr rfl
          intro x _
          rw [← Real.exp_add]
          congr 1; ring
        _ = _ := (Finset.mul_expect _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (ih (f a) (fun i ↦ c i.succ) (htail a))
          (Real.exp_nonneg _)
    calc
      _ = 𝔼 a, 𝔼 x, Real.exp (s * (f a x - 𝔼 b, g b)) := by
        rw [hmean, expect_cons (fun x ↦ Real.exp _)]
      _ ≤ 𝔼 a, Real.exp (s * (g a - 𝔼 b, g b)) * Real.exp (s ^ 2 * S / 8) :=
        Finset.expect_le_expect fun a _ ↦ hinner a
      _ = _ := (Finset.expect_mul _ _ _).symm
      _ ≤ Real.exp (s ^ 2 * (c 0) ^ 2 / 8) * Real.exp (s ^ 2 * S / 8) :=
        mul_le_mul_of_nonneg_right (expect_exp_of_range g (c 0) hhead s) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, Fin.sum_univ_succ]; dsimp [S]; congr 1; ring

/-- The uniform centered exponential moment of `F` obeys Hoeffding's bound. -/
theorem BoundedDifferences.expect_exp_le {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    [Nonempty β]
    {F : (ι → β) → ℝ} {c : ι → ℝ} (hF : BoundedDifferences F c) (s : ℝ) :
    (𝔼 x, Real.exp (s * (F x - 𝔼 y, F y))) ≤ Real.exp (s ^ 2 * (∑ i, c i ^ 2) / 8) := by
  let e := (Fintype.equivFin ι).symm
  let E := e.arrowCongr (Equiv.refl β)
  have h : BoundedDifferences (fun x ↦ F (E x)) (fun i ↦ c (e i)) := by
    intro i x y hxy
    apply hF (e i)
    intro j hj
    exact hxy (e.symm j) (fun he ↦ hj ((e.apply_symm_apply j).symm.trans (congrArg e he)))
  have hmgf := mgf_fin _ _ _ h s
  rw [expect_comp_equiv E F, e.sum_comp (fun i ↦ c i ^ 2)] at hmgf
  simpa only [expect_comp_equiv E (fun x ↦ Real.exp (s * (F x - 𝔼 y, F y)))] using hmgf

/-- A uniform probability is the mean of a zero-one indicator. -/
theorem prob_eq_expect {α : Type*} [Fintype α] (p : α → Prop) :
    prob p = 𝔼 x, if p x then (1 : ℝ) else 0 := by
  simp only [prob, Fintype.expect_eq_sum_div_card, Finset.sum_boole]

private theorem exp_markov {α : Type*} [Fintype α] (X : α → ℝ) (t : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    prob (fun x ↦ t ≤ X x) ≤ (𝔼 x, Real.exp (s * X x)) / Real.exp (s * t) := by
  apply (le_div_iff₀ (Real.exp_pos _)).2
  rw [prob_eq_expect, Finset.expect_mul]
  apply Finset.expect_le_expect
  intro x _
  split_ifs with h
  · simpa using Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs)
  · simpa using Real.exp_nonneg (s * X x)

section Tails

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β]
    {F : (ι → β) → ℝ} {c : ι → ℝ}

/-- **McDiarmid's inequality** (upper tail), using any upper bound `V` on the sum of
squared sensitivities. In particular `V` may be positive even if `F` is constant. -/
theorem BoundedDifferences.upper_tail_of_sum_sq_le (hF : BoundedDifferences F c) {V t : ℝ}
    (hV : (∑ i, c i ^ 2) ≤ V) (ht : 0 ≤ t) :
    prob (fun x ↦ t ≤ F x - 𝔼 y, F y) ≤ Real.exp (-(2 * t ^ 2) / V) := by
  let s := 4 * t / V
  have hs : 0 ≤ s := div_nonneg (mul_nonneg (by norm_num) ht)
    ((Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)).trans hV)
  have hm : s ^ 2 * (∑ i, c i ^ 2) / 8 ≤ s ^ 2 * V / 8 := by gcongr
  calc
    _ ≤ _ := exp_markov (fun x ↦ F x - 𝔼 y, F y) t hs
    _ ≤ Real.exp (s ^ 2 * V / 8) / Real.exp (s * t) :=
      div_le_div_of_nonneg_right ((hF.expect_exp_le s).trans (Real.exp_le_exp.mpr hm))
        (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_sub]
      congr 1
      by_cases h : V = 0
      · simp [s, h]
      · dsimp [s]; field_simp; ring

/-- **McDiarmid's inequality** (upper tail) for independent uniform finite coordinates.
Here `prob` is the number of bad assignments divided by the number of assignments.
If the sum of squares is zero, the displayed upper bound is `1` by real division in Lean. -/
theorem BoundedDifferences.upper_tail (hF : BoundedDifferences F c) {t : ℝ} (ht : 0 ≤ t) :
    prob (fun x ↦ t ≤ F x - 𝔼 y, F y) ≤ Real.exp (-(2 * t ^ 2) / (∑ i, c i ^ 2)) :=
  hF.upper_tail_of_sum_sq_le le_rfl ht

/-- The lower-tail version with an upper bound on the sum of squares. -/
theorem BoundedDifferences.lower_tail_of_sum_sq_le (hF : BoundedDifferences F c) {V t : ℝ}
    (hV : (∑ i, c i ^ 2) ≤ V) (ht : 0 ≤ t) :
    prob (fun x ↦ t ≤ (𝔼 y, F y) - F x) ≤ Real.exp (-(2 * t ^ 2) / V) := by
  have hn : BoundedDifferences (fun x ↦ -F x) c := by
    intro i x y hxy
    change |-F x - -F y| ≤ c i
    rw [neg_sub_neg, abs_sub_comm]
    exact hF i x y hxy
  simpa only [Finset.expect_neg_distrib, neg_sub_neg] using hn.upper_tail_of_sum_sq_le hV ht

/-- **McDiarmid's inequality** (lower tail). -/
theorem BoundedDifferences.lower_tail (hF : BoundedDifferences F c) {t : ℝ} (ht : 0 ≤ t) :
    prob (fun x ↦ t ≤ (𝔼 y, F y) - F x) ≤ Real.exp (-(2 * t ^ 2) / (∑ i, c i ^ 2)) :=
  hF.lower_tail_of_sum_sq_le le_rfl ht

/-- Binary union bound for the uniform count probabilities. -/
theorem prob_or_le {α : Type*} [Fintype α] (p q : α → Prop) :
    prob (fun x ↦ p x ∨ q x) ≤ prob p + prob q := by
  simp only [prob_eq_expect, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro x _
  by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq]

/-- The two-sided version with an upper bound on the sum of squares. -/
theorem BoundedDifferences.two_sided_of_sum_sq_le (hF : BoundedDifferences F c) {V t : ℝ}
    (hV : (∑ i, c i ^ 2) ≤ V) (ht : 0 ≤ t) :
    prob (fun x ↦ t ≤ |F x - 𝔼 y, F y|) ≤ 2 * Real.exp (-(2 * t ^ 2) / V) := by
  simp only [le_abs, neg_sub]
  exact (prob_or_le _ _).trans ((add_le_add (hF.upper_tail_of_sum_sq_le hV ht)
    (hF.lower_tail_of_sum_sq_le hV ht)).trans_eq (two_mul _).symm)

/-- **McDiarmid's inequality** (two-sided): a bound on the fraction of assignments with
absolute deviation at least `t`. -/
theorem BoundedDifferences.two_sided (hF : BoundedDifferences F c) {t : ℝ} (ht : 0 ≤ t) :
    prob (fun x ↦ t ≤ |F x - 𝔼 y, F y|) ≤ 2 * Real.exp (-(2 * t ^ 2) / (∑ i, c i ^ 2)) :=
  hF.two_sided_of_sum_sq_le le_rfl ht

end Tails

/-- Finite union bound for the uniform count probabilities. No independence of the events
is needed. -/
theorem prob_exists_le_sum {α κ : Type*} [Fintype α] [Fintype κ] (p : κ → α → Prop) :
    prob (fun x ↦ ∃ k, p k x) ≤ ∑ k, prob (p k) := by
  simp only [prob_eq_expect, ← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro x _
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    simpa only [if_pos hk] using Finset.single_le_sum (f := fun k ↦ if p k x then (1 : ℝ) else 0)
      (fun i _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ k)
  · exact Finset.sum_nonneg (fun k _ ↦ by split_ifs <;> norm_num)

/-- A family of bad events whose probabilities sum to less than one can be avoided. -/
theorem exists_forall_not_of_sum_prob_lt_one {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ]
    (p : κ → α → Prop) (hp : (∑ k, prob (p k)) < 1) : ∃ x, ∀ k, ¬ p k x := by
  by_contra! h
  have h₁ : prob (fun x ↦ ∃ k, p k x) = 1 := by
    simp only [prob_eq_expect, if_pos (h _), Fintype.expect_one]
  exact (not_le.mpr hp) (h₁ ▸ prob_exists_le_sum p)

section Simultaneous

variable {κ ι β : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β]

/-- A simultaneous bound with separate sensitivity proxies and tolerances for each event. -/
theorem exists_forall_abs_sub_expect_lt_of_sum_sq_le (F : κ → (ι → β) → ℝ) (c : κ → ι → ℝ)
    (t V : κ → ℝ) (hF : ∀ k, BoundedDifferences (F k) (c k)) (hV : ∀ k, (∑ i, c k i ^ 2) ≤ V k)
    (ht : ∀ k, 0 ≤ t k) (hsum : (∑ k, 2 * Real.exp (-(2 * (t k) ^ 2) / V k)) < 1) :
    ∃ x, ∀ k, |F k x - 𝔼 y, F k y| < t k := by
  have h := exists_forall_not_of_sum_prob_lt_one (fun k x ↦ t k ≤ |F k x - 𝔼 y, F k y|)
    ((Finset.sum_le_sum fun k _ ↦ (hF k).two_sided_of_sum_sq_le (hV k) (ht k)).trans_lt hsum)
  simpa only [not_le] using h

/-- If the sum of the McDiarmid bounds is less than one, some single assignment satisfies
**all** the strict deviation bounds. -/
theorem exists_forall_abs_sub_expect_lt (F : κ → (ι → β) → ℝ) (c : κ → ι → ℝ) (t : κ → ℝ)
    (hF : ∀ k, BoundedDifferences (F k) (c k)) (ht : ∀ k, 0 ≤ t k)
    (hsum : (∑ k, 2 * Real.exp (-(2 * (t k) ^ 2) / (∑ i, (c k i) ^ 2))) < 1) :
    ∃ x, ∀ k, |F k x - 𝔼 y, F k y| < t k :=
  exists_forall_abs_sub_expect_lt_of_sum_sq_le F c t _ hF (fun _ ↦ le_rfl) ht hsum

/-- A convenient form for finite nets: use one uniform bound `V` on the sum of squares and
one tolerance `t`. Only the net cardinality enters the numerical condition. -/
theorem exists_forall_abs_sub_expect_lt_of_common_bound (F : κ → (ι → β) → ℝ) (c : κ → ι → ℝ)
    {V t : ℝ} (hF : ∀ k, BoundedDifferences (F k) (c k)) (hV : ∀ k, (∑ i, c k i ^ 2) ≤ V)
    (ht : 0 ≤ t) (hnet : (Fintype.card κ : ℝ) * (2 * Real.exp (-(2 * t ^ 2) / V)) < 1) :
    ∃ x, ∀ k, |F k x - 𝔼 y, F k y| < t :=
  exists_forall_abs_sub_expect_lt_of_sum_sq_le F c (fun _ ↦ t) (fun _ ↦ V) hF hV (fun _ ↦ ht)
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hnet)

end Simultaneous

end FiniteConcentration
