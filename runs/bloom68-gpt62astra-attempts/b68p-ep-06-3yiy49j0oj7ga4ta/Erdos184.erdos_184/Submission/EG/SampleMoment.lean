import Submission.EG.Defs

/-! Finite Bernoulli sampling, via weights on the powerset. -/
namespace EG.Sampling

variable {α ι : Type*} [DecidableEq α]

/-- Weight of the outcome `R` when retaining each member of `E` with probability `p`. -/
def weight (E : Finset α) (p : ℝ) (R : Finset α) : ℝ :=
  p ^ R.card * (1 - p) ^ (E \ R).card

theorem weight_nonneg (E : Finset α) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (R : Finset α) :
    0 ≤ weight E p R :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

/-- Probability of an event, in a form permitting ordinary real-valued finite sums. -/
noncomputable def mass (E : Finset α) (p : ℝ) (P : Finset α → Prop) : ℝ := by
  classical exact ∑ R ∈ E.powerset, if P R then weight E p R else 0

/-- The probability generating function of the number of retained members of `F`. -/
theorem moment (E F : Finset α) (p z : ℝ) :
    (∑ R ∈ E.powerset, weight E p R * z ^ (R ∩ F).card) =
      (1 + p * (z - 1)) ^ (E ∩ F).card := by
  classical
  have h := Finset.prod_add (fun i : α => p * (if i ∈ F then z else 1)) (fun _ => 1-p) E
  have hterm (i : α) : p * (if i ∈ F then z else 1) + (1-p) =
      if i ∈ F then 1 + p * (z - 1) else 1 := by split_ifs <;> ring
  simp only [hterm, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_const] at h
  refine Eq.trans (Finset.sum_congr rfl fun R _ => ?_) h.symm
  unfold weight
  ring

theorem total_weight (E : Finset α) (p : ℝ) :
    (∑ R ∈ E.powerset, weight E p R) = 1 := by
  simpa using moment E ∅ p 1

/-- An exponential Markov bound, valid for either sign of the tilt `t`. The event
need only imply `b ≤ t X`, where `X` counts the retained elements of `F`. -/
theorem chernoff (E F : Finset α) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (t b : ℝ) (P : Finset α → Prop)
    (hP : ∀ R ⊆ E, P R → b ≤ (↑(R ∩ F).card : ℝ) * t) :
    mass E p P ≤ Real.exp ((↑(E ∩ F).card : ℝ) * (p * (Real.exp t - 1)) - b) := by
  classical
  have hm := moment E F p (Real.exp t)
  have hpow : (1 + p * (Real.exp t - 1)) ^ (E ∩ F).card ≤
      Real.exp ((↑(E ∩ F).card : ℝ) * (p * (Real.exp t - 1))) := by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ _ _
    · nlinarith only [hp', mul_nonneg hp (Real.exp_nonneg t)]
    · simpa only [add_comm] using Real.add_one_le_exp (p * (Real.exp t - 1))
  calc
    mass E p P ≤ ∑ R ∈ E.powerset,
        (weight E p R * Real.exp t ^ (R ∩ F).card) * Real.exp (-b) := by
      apply Finset.sum_le_sum
      intro R hR
      have hw := weight_nonneg E hp hp' R
      by_cases h : P R
      · rw [if_pos h, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
        exact le_mul_of_one_le_right hw (Real.one_le_exp (by linarith [hP R (Finset.mem_powerset.mp hR) h]))
      · rw [if_neg h]; positivity
    _ = (1 + p * (Real.exp t - 1)) ^ (E ∩ F).card * Real.exp (-b) := by
      rw [← Finset.sum_mul, hm]
    _ ≤ _ := by rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]; gcongr

theorem mass_zero (E : Finset α) (p : ℝ) (P : Finset α → Prop)
    (hP : ∀ R ⊆ E, ¬ P R) : mass E p P = 0 := by
  classical
  exact Finset.sum_eq_zero fun R hR => if_neg (hP R (Finset.mem_powerset.mp hR))

theorem mass_or_le (E : Finset α) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (P Q : Finset α → Prop) : mass E p (fun R => P R ∨ Q R) ≤ mass E p P + mass E p Q := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun R _ => ?_
  by_cases h : P R <;> by_cases h' : Q R <;> simp [h, h', weight_nonneg E hp hp' R]

/-- Finite union bound in the existential form of the probabilistic method. -/
theorem exists_avoiding (E : Finset α) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (I : Finset ι) (bad : ι → Finset α → Prop) (hsmall : (∑ i ∈ I, mass E p (bad i)) < 1) :
    ∃ R ⊆ E, ∀ i ∈ I, ¬ bad i R := by
  classical
  by_contra! h
  have hle : ∀ R ∈ E.powerset, weight E p R ≤ ∑ i ∈ I, if bad i R then weight E p R else 0 := by
    intro R hR
    obtain ⟨i, hi, hb⟩ := h R (Finset.mem_powerset.mp hR)
    calc weight E p R = (if bad i R then weight E p R else 0) := (if_pos hb).symm
         _ ≤ _ := Finset.single_le_sum (f := fun j => if bad j R then weight E p R else 0)
           (fun j _ => by split_ifs <;> simp [weight_nonneg E hp hp' R]) hi
  have hsum := Finset.sum_le_sum hle
  rw [total_weight, Finset.sum_comm] at hsum
  exact hsmall.not_ge hsum

end EG.Sampling
