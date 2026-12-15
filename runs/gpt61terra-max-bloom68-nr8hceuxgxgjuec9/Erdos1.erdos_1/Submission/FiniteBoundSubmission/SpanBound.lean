import Submission.Spec

/-! Elementary packing bound for every sum-distinct set. -/

open Erdos1

theorem sumDistinct_span_bound (A : Finset ℕ) (N : ℕ)
    (h : IsSumDistinctSet A N) : 2 ^ A.card ≤ A.sum id + 1 := by
  let f : A.powerset → Fin (A.sum id + 1) := fun S =>
    ⟨S.val.sum id, Nat.lt_succ_of_le
      (Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp S.property))⟩
  have hinj : Function.Injective f := by
    intro S T heq
    apply h.2
    exact congrArg Fin.val heq
  have hc := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe, Finset.card_powerset, Fintype.card_fin] using hc


theorem sumDistinct_card_max_bound (A : Finset ℕ) (N : ℕ)
    (h : IsSumDistinctSet A N) : 2 ^ A.card ≤ A.card * N + 1 := by
  calc
    2 ^ A.card ≤ A.sum id + 1 := sumDistinct_span_bound A N h
    _ ≤ A.card * N + 1 := by
      apply Nat.add_le_add_right
      calc
        A.sum id ≤ A.sum (fun _ => N) := by
          apply Finset.sum_le_sum
          intro a ha
          exact (Finset.mem_Icc.mp (h.1 ha)).2
        _ = A.card * N := by simp


theorem sumDistinct_bounded_mass_uniform (K : ℕ) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ) (_ : IsSumDistinctSet A N),
      N ≠ 0 → A.sum id ≤ K * N → C * 2 ^ A.card < N := by
  refine ⟨1 / (2 * ((K : ℝ) + 1)), by positivity, ?_⟩
  intro N A h hN hmass
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hnat : 2 ^ A.card ≤ (K + 1) * N := by
    have hspan := sumDistinct_span_bound A N h
    nlinarith
  have hreal : (2 : ℝ) ^ A.card ≤ ((K : ℝ) + 1) * (N : ℝ) := by
    exact_mod_cast hnat
  have hmul : (0 : ℝ) < ((K : ℝ) + 1) * (N : ℝ) := by
    positivity
  have hden : (0 : ℝ) < 2 * ((K : ℝ) + 1) := by positivity
  have ht : (2 : ℝ) ^ A.card / (2 * ((K : ℝ) + 1)) < (N : ℝ) := by
    apply (div_lt_iff₀ hden).2
    nlinarith
  simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using ht

/-- The conjectured uniform inequality holds on every fixed cardinality range. -/
theorem sumDistinct_bounded_card_uniform (K : ℕ) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ) (_ : IsSumDistinctSet A N),
      N ≠ 0 → A.card ≤ K → C * 2 ^ A.card < N := by
  obtain ⟨C, hC, hbound⟩ := sumDistinct_bounded_mass_uniform K
  refine ⟨C, hC, ?_⟩
  intro N A hA hN hcard
  apply hbound N A hA hN
  calc
    A.sum id ≤ A.sum (fun _ => N) := by
      apply Finset.sum_le_sum
      intro a ha
      exact (Finset.mem_Icc.mp (hA.1 ha)).2
    _ = A.card * N := by simp
    _ ≤ K * N := Nat.mul_le_mul_right N hcard

