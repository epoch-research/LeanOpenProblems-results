import FormalConjecturesUtil

/-!
# A lower tail for independent entries of a finite table

For a uniform table `b : I → Fin L`, each label in `s` has its own nonempty set
of allowed values. The probability of fewer than `s.card / (4*L)` allowed
entries is at most `exp (-s.card / (4*L))`. All probabilities are finite counts.
-/

open scoped Classical BigOperators

namespace Erdos138.QLocal

/-- The uniform probability of a predicate, computed by counting. -/
noncomputable def prob {T : Type*} [Fintype T] (P : T → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / Fintype.card T

/-- Uniform probability is monotone under pointwise implication. -/
theorem prob_mono {T : Type*} [Fintype T] {P Q : T → Prop}
    (h : ∀ t, P t → Q t) : prob P ≤ prob Q := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (Fintype.card T))
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right Finset.univ (fun t _ ↦ h t))

/-- The finite union bound; the index type itself need not be finite. -/
theorem prob_bounded_exists {J T : Type*} [Fintype T] (u : Finset J) (P : J → T → Prop) :
    prob (fun t ↦ ∃ j ∈ u, P j t) ≤ ∑ j ∈ u, prob (P j) := by
  let e (j : J) := Finset.univ.filter (P j)
  calc
    _ = ((u.biUnion e).card : ℝ) / Fintype.card T := by
      apply congrArg (fun v : Finset T ↦ (v.card : ℝ) / Fintype.card T)
      ext t
      simp [e]
    _ ≤ _ := by
      simp only [prob, ← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast Finset.card_biUnion_le (s := u) (t := e)

/-- Counting form of Markov's inequality: majorize the event indicator termwise. -/
private theorem prob_le_mean {T : Type*} [Fintype T] (P : T → Prop) (f : T → ℝ)
    (h : ∀ t, (if P t then 1 else 0 : ℝ) ≤ f t) :
    prob P ≤ (∑ t, f t) / Fintype.card T := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Finset.sum_boole (R := ℝ) P]
  exact Finset.sum_le_sum fun t _ ↦ h t

/-- Factor a uniform table average into one-coordinate averages. Entries outside `s`
contribute the factor one. -/
private theorem mean_prod {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (s : Finset I) (w : I → V → ℝ) :
    (∑ b : I → V, ∏ i ∈ s, w i (b i)) / Fintype.card (I → V) =
      ∏ i ∈ s, ((∑ a, w i a) / Fintype.card V) := by
  let g (i : I) (a : V) : ℝ := if i ∈ s then w i a else 1
  have hg (b : I → V) : (∏ i, g i (b i)) = ∏ i ∈ s, w i (b i) :=
    Fintype.prod_ite_mem s (fun i ↦ w i (b i))
  have havg (i : I) : (∑ a, g i a) / Fintype.card V =
      if i ∈ s then (∑ a, w i a) / Fintype.card V else 1 := by
    by_cases hi : i ∈ s <;> simp [g, hi, Fintype.card_ne_zero]
  calc
    _ = (∑ b : I → V, ∏ i, g i (b i)) / Fintype.card (I → V) := by simp_rw [hg]
    _ = (∏ i, ∑ a, g i a) / (∏ _i : I, (Fintype.card V : ℝ)) := by
      rw [← Fintype.prod_sum g]
      simp
    _ = ∏ i, ((∑ a, g i a) / Fintype.card V) := (Finset.prod_div_distrib _ _).symm
    _ = _ := by simp_rw [havg]; exact Fintype.prod_ite_mem s _

/-- A single allowed value already reduces the average of the exponential weight
by at least `1/(2*L)`, since `exp (-1) ≤ 1/2`. -/
private theorem one_site {L : ℕ} (hL : 0 < L) (A : Fin L → Prop) [DecidablePred A] (hA : ∃ a, A a) :
    (∑ x : Fin L, if A x then Real.exp (-1) else 1) / (L : ℝ) ≤
      Real.exp (-(1 / (2 * (L : ℝ)))) := by
  obtain ⟨a, ha⟩ := hA
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  calc
    _ ≤ (∑ x : Fin L, (1 - if x = a then 1 / 2 else 0 : ℝ)) / (L : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
      apply Finset.sum_le_sum
      intro x _
      by_cases hxa : x = a
      · subst x
        simp only [ha, if_true]
        linarith [Real.exp_neg_one_lt_half]
      · by_cases hx : A x <;> simp [hxa, hx]
    _ = 1 - 1 / (2 * (L : ℝ)) := by
      simp [Finset.sum_sub_distrib]
      field_simp
    _ ≤ _ := Real.one_sub_le_exp_neg _

/-- Uniform lower tail for a pointwise condition. Only the labels in `s` need a
witness, and a different value may witness the condition at each label. -/
theorem prob_lower_tail {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ} (hL : 0 < L)
    (s : Finset I) (A : I → Fin L → Prop) [∀ i, DecidablePred (A i)] (hA : ∀ i ∈ s, ∃ a, A i a) :
    prob (fun b : I → Fin L ↦
        ((s.filter (fun i ↦ A i (b i))).card : ℝ) < (s.card : ℝ) / (4 * L)) ≤
      Real.exp (-(s.card : ℝ) / (4 * L)) := by
  let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let c (b : I → Fin L) := (s.filter (fun i ↦ A i (b i))).card
  let t : ℝ := (s.card : ℝ) / (4 * L)
  let w (i : I) (a : Fin L) : ℝ := if A i a then Real.exp (-1) else 1
  have hw (i : I) (a : Fin L) : 0 ≤ w i a := by
    dsimp [w]
    split_ifs <;> positivity
  have hprod (b : I → Fin L) : (∏ i ∈ s, w i (b i)) = Real.exp (-(c b : ℝ)) := by
    dsimp only [w]
    rw [← Finset.prod_filter (fun i ↦ A i (b i)) (fun _ ↦ Real.exp (-1)),
      Finset.prod_const, ← Real.exp_nat_mul]
    simp [c]
  calc
    _ ≤ (∑ b : I → Fin L, Real.exp t * ∏ i ∈ s, w i (b i)) / Fintype.card (I → Fin L) := by
      apply prob_le_mean
      intro b
      change (if (c b : ℝ) < t then 1 else 0) ≤ _
      rw [hprod, ← Real.exp_add]
      split_ifs with h
      · exact Real.one_le_exp (by linarith)
      · exact Real.exp_nonneg _
    _ = Real.exp t * ∏ i ∈ s, ((∑ a, w i a) / (L : ℝ)) := by
      rw [← Finset.mul_sum, mul_div_assoc, mean_prod, Fintype.card_fin]
    _ ≤ Real.exp t * ∏ _i ∈ s, Real.exp (-(1 / (2 * (L : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply Finset.prod_le_prod
      · exact fun i _ ↦ div_nonneg (Finset.sum_nonneg (fun a _ ↦ hw i a)) (Nat.cast_nonneg _)
      · exact fun i hi ↦ one_site hL (A i) (hA i hi)
    _ = _ := by
      rw [Finset.prod_const, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      dsimp [t]
      ring

/-- Set version of `prob_lower_tail`: the allowed entries form a nonempty
finset that can be chosen separately for each label in `s`. -/
theorem prob_lower_tail_mem {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ} (hL : 0 < L)
    (s : Finset I) (allowed : I → Finset (Fin L)) (h : ∀ i ∈ s, (allowed i).Nonempty) :
    prob (fun b : I → Fin L ↦
        ((s.filter (fun i ↦ b i ∈ allowed i)).card : ℝ) < (s.card : ℝ) / (4 * L)) ≤
      Real.exp (-(s.card : ℝ) / (4 * L)) :=
  prob_lower_tail hL s (fun i a ↦ a ∈ allowed i) h

/-- Lower tail for hits, encoded by a table entry with value zero. -/
theorem prob_lower_tail_hits {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ} (hL : 2 ≤ L) (s : Finset I) :
    prob (fun b : I → Fin L ↦
        ((s.filter (fun i ↦ (b i).val = 0)).card : ℝ) < (s.card : ℝ) / (4 * L)) ≤
      Real.exp (-(s.card : ℝ) / (4 * L)) :=
  prob_lower_tail (L := L) (by omega) s (fun _ a ↦ a.val = 0) (fun _ _ ↦ ⟨⟨0, by omega⟩, rfl⟩)

/-- Lower tail for non-hits (nonzero entries); one is an available witness. -/
theorem prob_lower_tail_nonhits {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ} (hL : 2 ≤ L) (s : Finset I) :
    prob (fun b : I → Fin L ↦
        ((s.filter (fun i ↦ (b i).val ≠ 0)).card : ℝ) < (s.card : ℝ) / (4 * L)) ≤
      Real.exp (-(s.card : ℝ) / (4 * L)) :=
  prob_lower_tail (L := L) (by omega) s (fun _ a ↦ a.val ≠ 0) (fun _ _ ↦ ⟨⟨1, by omega⟩, Nat.one_ne_zero⟩)

/-- Lower tail for agreement with any prescribed pattern of hits and non-hits.
`wantZero i` may be an arbitrary proposition depending on `i`. -/
theorem prob_lower_tail_pattern {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ} (hL : 2 ≤ L)
    (s : Finset I) (wantZero : I → Prop) [DecidablePred wantZero] :
    prob (fun b : I → Fin L ↦
        ((s.filter (fun i ↦ ((b i).val = 0 ↔ wantZero i))).card : ℝ) <
          (s.card : ℝ) / (4 * L)) ≤ Real.exp (-(s.card : ℝ) / (4 * L)) := by
  apply prob_lower_tail (L := L) (by omega) s (fun i a ↦ a.val = 0 ↔ wantZero i)
  intro i _
  by_cases hi : wantZero i
  · exact ⟨⟨0, by omega⟩, by simp [hi]⟩
  · exact ⟨⟨1, by omega⟩, by simp [hi]⟩

end Erdos138.QLocal
