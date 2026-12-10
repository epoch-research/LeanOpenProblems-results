import Mathlib

/-!
# Strict sign patterns as critical points

A finite family of representatives of distinct strict sign patterns of real polynomials
can be replaced by representatives satisfying a common system of diagonal leading-power
equations (`SignCritical.exists_critical`). With `D` the sum of the total degrees, the
exponent is `2 * (D + Fintype.card σ) + 3`.

Use one box containing every sample in its interior. On each weakly signed part of the box,
maximize `B * E - ∑ i, X i ^ (m + 1)`, where `E` is the product of the box factors times
the square of the product of the tests. A single positive `B` makes all sample values
positive. The even penalty is nonnegative, so all maximizers avoid both kinds of boundary.
Their coordinate derivatives therefore vanish.
-/

noncomputable section

open MvPolynomial
open scoped BigOperators

namespace SignCritical

variable {σ α τ : Type*}

/-- Along a single coordinate through `a`, evaluation differentiates to evaluation of the
formal partial derivative. -/
theorem hasDerivAt_eval_update [DecidableEq σ] (p : MvPolynomial σ ℝ) (a : σ → ℝ) (i : σ) :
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

/-- Fermat's theorem for evaluation of a multivariate polynomial, coordinate by coordinate. -/
theorem eval_pderiv_eq_zero_of_localMax (p : MvPolynomial σ ℝ) (a : σ → ℝ)
    (h : IsLocalMax (fun y => eval y p) a) (i : σ) : eval a (pderiv i p) = 0 := by
  classical
  have hm : IsLocalMax (fun y => eval y p) (Function.update a i (a i)) := by
    rwa [Function.update_eq_self]
  have hc : Continuous (fun t : ℝ => Function.update a i t) :=
    continuous_const.update i continuous_id
  exact (hm.comp_continuous hc.continuousAt).hasDerivAt_eq_zero (hasDerivAt_eval_update p a i)

/-- A formal partial derivative cannot increase total degree (also for the zero polynomial). -/
theorem totalDegree_pderiv_le {R : Type*} [CommSemiring R] (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  apply Finset.sup_le
  intro m hm
  have h : coeff (m + Finsupp.single i 1) p ≠ 0 := fun hc =>
    (MvPolynomial.mem_support_iff.mp hm) (by simp [coeff_pderiv, hc])
  have hh := le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  simp [Finsupp.sum_add_index'] at hh
  omega

variable [Fintype σ] [Fintype τ]

/-- The common odd exponent in the leading powers. -/
def exponent (P : τ → MvPolynomial σ ℝ) : ℕ :=
  2 * ((∑ j, (P j).totalDegree) + Fintype.card σ) + 3

/-- In particular the exponent is positive even for empty index types. -/
theorem exponent_pos (P : τ → MvPolynomial σ ℝ) : 0 < exponent P := by
  unfold exponent
  omega

private def weight (P : τ → MvPolynomial σ ℝ) (A : ℝ) : MvPolynomial σ ℝ :=
  (∏ i : σ, (C (A ^ 2) - X i ^ 2)) * (∏ j, P j) ^ 2

private lemma eval_weight (P : τ → MvPolynomial σ ℝ) (A : ℝ) (a : σ → ℝ) :
    eval a (weight P A) = (∏ i, (A ^ 2 - a i ^ 2)) * (∏ j, eval a (P j)) ^ 2 := by
  simp [weight]

private lemma degree_weight (P : τ → MvPolynomial σ ℝ) (A : ℝ) :
    (weight P A).totalDegree ≤ 2 * ((∑ j, (P j).totalDegree) + Fintype.card σ) := by
  let b (i : σ) : MvPolynomial σ ℝ := C (A ^ 2) - X i ^ 2
  have hb (i : σ) : (b i).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans
      (by simp only [totalDegree_C, totalDegree_X_pow, Nat.zero_max, le_refl])
  have hbox : (∏ i, b i).totalDegree ≤ Fintype.card σ * 2 := calc
    _ ≤ ∑ i, (b i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _i : σ, 2 := Finset.sum_le_sum (fun i _ => hb i)
    _ = _ := by simp
  have htest : ((∏ j, P j) ^ 2).totalDegree ≤ 2 * (∑ j, (P j).totalDegree) :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (totalDegree_finsetProd _ _))
  exact (totalDegree_mul _ _).trans ((add_le_add hbox htest).trans_eq (by omega))

private def penalty (σ : Type*) [Fintype σ] (m : ℕ) : MvPolynomial σ ℝ :=
  ∑ i, X i ^ (m + 1)

private lemma pderiv_penalty (m : ℕ) (i : σ) :
    pderiv i (penalty σ m) = (m + 1 : ℕ) * (X i : MvPolynomial σ ℝ) ^ m := by
  classical
  rw [penalty, map_sum, Fintype.sum_eq_single i]
  · simp
  · intro j h
    simp [h]

-- Work on the closed box with weak (sample-dependent) sign constraints.
private def signedBox (P : τ → MvPolynomial σ ℝ) (A : ℝ) (b : σ → ℝ) : Set (σ → ℝ) :=
  {y | ∀ i, y i ∈ Set.Icc (-A) A} ∩ {y | ∀ j, 0 ≤ eval b (P j) * eval y (P j)}

omit [Fintype σ] [Fintype τ] in
private lemma compact_signedBox (P : τ → MvPolynomial σ ℝ) (A : ℝ) (b : σ → ℝ) :
    IsCompact (signedBox P A b) := by
  apply IsCompact.inter_right (isCompact_pi_infinite (fun _ : σ => isCompact_Icc))
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun j =>
    isClosed_le continuous_const (continuous_const.mul (P j).continuous_eval)

private lemma signedBox_mem_nhds (P : τ → MvPolynomial σ ℝ) (A : ℝ) (b y : σ → ℝ)
    (hy : ∀ i, -A < y i ∧ y i < A) (hs : ∀ j, 0 < eval b (P j) * eval y (P j)) :
    signedBox P A b ∈ nhds y := by
  apply Filter.inter_mem
  · apply Filter.eventually_all.mpr
    intro i
    exact (continuousAt_apply i y).tendsto (Icc_mem_nhds (hy i).1 (hy i).2)
  · apply Filter.eventually_all.mpr
    intro j
    have h : Continuous (fun a => eval b (P j) * eval a (P j)) :=
      continuous_const.mul (P j).continuous_eval
    exact (continuousAt_const.eventually_lt h.continuousAt (hs j)).mono fun _ hlt => hlt.le

private lemma weight_pos_at_sample (P : τ → MvPolynomial σ ℝ) (A : ℝ) (b : σ → ℝ)
    (hbox : ∀ i, -A < b i ∧ b i < A) (hnz : ∀ j, eval b (P j) ≠ 0) :
    0 < eval b (weight P A) := by
  rw [eval_weight]
  refine mul_pos (Finset.prod_pos fun i _ => ?_) (sq_pos_of_ne_zero ?_)
  · exact sub_pos.mpr (sq_lt_sq' (hbox i).1 (hbox i).2)
  · exact Finset.prod_ne_zero_iff.mpr (fun j _ => hnz j)

-- A nonzero weight upgrades every weak constraint to a strict one.
private lemma strict_of_weight_ne (P : τ → MvPolynomial σ ℝ) (A : ℝ) (b y : σ → ℝ)
    (hnz : ∀ j, eval b (P j) ≠ 0) (hy : y ∈ signedBox P A b) (hw : eval y (weight P A) ≠ 0) :
    (∀ i, -A < y i ∧ y i < A) ∧ ∀ j, 0 < eval b (P j) * eval y (P j) := by
  rw [eval_weight] at hw
  have ht : ∏ j, eval y (P j) ≠ 0 := fun he => hw (by simp [he])
  constructor
  · intro i
    have h := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hw) i (Finset.mem_univ _)
    refine ⟨lt_of_le_of_ne (hy.1 i).1 ?_, lt_of_le_of_ne (hy.1 i).2 ?_⟩
    · intro he
      exact h (by rw [← he]; ring)
    · intro he
      exact h (by rw [he, sub_self])
  · intro j
    exact lt_of_le_of_ne (hy.2 j)
      (mul_ne_zero (hnz j) (Finset.prod_ne_zero_iff.mp ht j (Finset.mem_univ _))).symm

-- `B * E - penalty` is a positive multiple of the small-ε perturbation of `E`.
private def objective (E : MvPolynomial σ ℝ) (B : ℝ) (m : ℕ) : MvPolynomial σ ℝ :=
  C B * E - penalty σ m

private lemma nonneg_penalty (m : ℕ) (he : Even (m + 1)) (a : σ → ℝ) :
    0 ≤ eval a (penalty σ m) := by
  simp only [penalty, map_sum, map_pow, eval_X]
  exact Finset.sum_nonneg (fun i _ => he.pow_nonneg (a i))

private lemma equation_of_localMax (E : MvPolynomial σ ℝ) (B : ℝ) (m : ℕ) (a : σ → ℝ)
    (hm : IsLocalMax (fun y => eval y (objective E B m)) a) (i : σ) :
    a i ^ m = eval a (C (B / (m + 1 : ℕ)) * pderiv i E) := by
  have h := eval_pderiv_eq_zero_of_localMax _ _ hm i
  simp only [objective, map_sub, pderiv_C_mul, pderiv_penalty, map_mul, eval_C, map_natCast,
    map_pow, eval_X] at h
  rw [map_mul, eval_C, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith

private lemma exists_pos_bound {ι : Type*} [Finite ι] (f : ι → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ i, f i < B := by
  obtain ⟨T, hT⟩ := Finite.bddAbove_range f
  refine ⟨max T 0 + 1, by linarith [le_max_right T 0], fun i => ?_⟩
  have h : f i ≤ T := hT (Set.mem_range_self i)
  linarith [le_max_left T 0]

private lemma sign_agreement {r s t : ℝ} (hr : 0 < r * t) (hs : 0 < s * t) : 0 < r * s := by
  apply pos_of_mul_pos_left (b := t ^ 2) _ (sq_nonneg _)
  nlinarith only [mul_pos hr hs]

/-- A positive value at the given sample forces a maximizer in its signed box to be
an unconstrained local maximum, still with the sample's strict signs. -/
private lemma exists_max_same_sign (P : τ → MvPolynomial σ ℝ) (A B : ℝ) (m : ℕ)
    (he : Even (m + 1)) (hB : 0 < B) (b : σ → ℝ) (hbox : ∀ i, -A < b i ∧ b i < A)
    (hnz : ∀ j, eval b (P j) ≠ 0) (hpos : 0 < eval b (objective (weight P A) B m)) :
    ∃ a : σ → ℝ, (∀ j, 0 < eval b (P j) * eval a (P j)) ∧
      IsLocalMax (fun y => eval y (objective (weight P A) B m)) a := by
  have hb : b ∈ signedBox P A b :=
    ⟨fun i => ⟨(hbox i).1.le, (hbox i).2.le⟩, fun j => mul_self_nonneg _⟩
  obtain ⟨a, ha, hm⟩ := (compact_signedBox P A b).exists_isMaxOn ⟨b, hb⟩
    (objective (weight P A) B m).continuous_eval.continuousOn
  have hpos' := hpos.trans_le (isMaxOn_iff.mp hm b hb)
  simp only [objective, map_sub, map_mul, eval_C] at hpos'
  have hw := pos_of_mul_pos_right ((nonneg_penalty m he a).trans_lt (sub_pos.mp hpos')) hB.le
  obtain ⟨hai, has⟩ := strict_of_weight_ne P A b a hnz ha hw.ne'
  exact ⟨a, has, hm.isLocalMax (signedBox_mem_nhds P A b a hai has)⟩

/-- Distinct strict real sign patterns have distinct critical representatives, with the
same strict signs, satisfying one common system of diagonal leading-power equations. -/
theorem exists_critical_with_signs [Finite α] (P : τ → MvPolynomial σ ℝ) (x : α → σ → ℝ)
    (hnz : ∀ u j, eval (x u) (P j) ≠ 0)
    (hsep : ∀ u v, u ≠ v → ∃ j, eval (x u) (P j) * eval (x v) (P j) < 0) :
    ∃ (z : α → σ → ℝ) (g : σ → MvPolynomial σ ℝ), Function.Injective z ∧
      (∀ i, (g i).totalDegree < exponent P) ∧
      (∀ u i, z u i ^ exponent P = eval (z u) (g i)) ∧
      ∀ u j, 0 < eval (x u) (P j) * eval (z u) (P j) := by
  classical
  obtain ⟨A, -, hA⟩ := exists_pos_bound (fun k : α × σ => |x k.1 k.2|)
  have hx (u : α) (i : σ) : -A < x u i ∧ x u i < A := abs_lt.mp (hA (u, i))
  let E := weight P A
  let m := exponent P
  have he : Even (m + 1) := by rw [Nat.even_iff]; dsimp [m, exponent]; omega
  have hE (u : α) : 0 < eval (x u) E := weight_pos_at_sample P A (x u) (hx u) (hnz u)
  -- Take a single multiplier B, large enough for every representative. This also works
  -- when the family of representatives is empty.
  obtain ⟨B, hB, hbound⟩ :=
    exists_pos_bound (fun u => eval (x u) (penalty σ m) / eval (x u) E)
  have hpos (u : α) : 0 < eval (x u) (objective E B m) := by
    simp only [objective, map_sub, map_mul, eval_C, sub_pos]
    exact (div_lt_iff₀ (hE u)).mp (hbound u)
  have hex (u : α) := exists_max_same_sign P A B m he hB (x u) (hx u) (hnz u) (hpos u)
  choose z hs hz using hex
  let g (i : σ) : MvPolynomial σ ℝ := C (B / (m + 1 : ℕ)) * pderiv i E
  refine ⟨z, g, ?_, ?_, ?_, hs⟩
  · intro u v huv
    by_contra hne
    obtain ⟨j, hj⟩ := hsep u v hne
    have hu := hs u j
    rw [huv] at hu
    exact hj.not_gt (sign_agreement hu (hs v j))
  · intro i
    calc
      (g i).totalDegree ≤ (C (B / (m + 1 : ℕ)) : MvPolynomial σ ℝ).totalDegree +
          (pderiv i E).totalDegree := totalDegree_mul _ _
      _ ≤ E.totalDegree := by simpa only [totalDegree_C, zero_add] using totalDegree_pderiv_le i E
      _ ≤ 2 * ((∑ j, (P j).totalDegree) + Fintype.card σ) := degree_weight P A
      _ < exponent P := by unfold exponent; omega
  · intro u i
    exact equation_of_localMax E B m (z u) (hz u) i

/-- The diagonal leading-power system, in a form ready for algebraic point counting. -/
theorem exists_critical [Finite α] (P : τ → MvPolynomial σ ℝ) (x : α → σ → ℝ)
    (hnz : ∀ u j, eval (x u) (P j) ≠ 0)
    (hsep : ∀ u v, u ≠ v → ∃ j, eval (x u) (P j) * eval (x v) (P j) < 0) :
    ∃ (z : α → σ → ℝ) (g : σ → MvPolynomial σ ℝ), Function.Injective z ∧
      (∀ i, (g i).totalDegree < exponent P) ∧ ∀ u i, z u i ^ exponent P = eval (z u) (g i) := by
  obtain ⟨z, g, hinj, hdeg, heq, -⟩ := exists_critical_with_signs P x hnz hsep
  exact ⟨z, g, hinj, hdeg, heq⟩

end SignCritical

#print axioms SignCritical.exists_critical_with_signs
#print axioms SignCritical.exists_critical
