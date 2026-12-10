import Submission.Basic

/-!
# The finite-set and negation bridge

This file uses only `Basic` and its helpers. The construction of arbitrarily
small positive independent rows is an explicit hypothesis, so neither the
specification nor any of the lattice or transfer modules is imported.
-/

open scoped BigOperators

namespace Erdos1Disproof

/-- A row with no nonzero ternary relation has distinct finite subset sums. -/
theorem IndependentRow.addDissociated_range {n : ℕ} {a : Fin n → ℤ}
    (ha : IndependentRow a) : AddDissociated (Set.range a) := by
  classical
  have hinj : Function.Injective a := injective_of_no_ternary_relation a ha
  have hsum (S : Finset ℤ) (hS : (S : Set ℤ) ⊆ Set.range a) :
      (∑ i, if a i ∈ S then a i else 0) = ∑ x ∈ S, x := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => a i) ?_ ?_ ?_ ?_
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij
      exact hinj hij
    · intro x hx
      obtain ⟨i, rfl⟩ := hS hx
      exact ⟨i, by simp [hx], rfl⟩
    · intro i _
      rfl
  intro S hS T hT hST
  change (∑ x ∈ S, x) = ∑ x ∈ T, x at hST
  let c : Fin n → ℤ := fun i =>
    (if a i ∈ S then 1 else 0) - (if a i ∈ T then 1 else 0)
  have hc : Ternary c := by
    intro i
    dsimp [c]
    split_ifs <;> norm_num
  have hz : (∑ i, c i * a i) = 0 := by
    simp only [c, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
    rw [hsum S hS, hsum T hT, hST, sub_self]
  have hc0 := ha c hc hz
  ext x
  constructor
  · intro hx
    obtain ⟨i, rfl⟩ := hS hx
    have hi := congrFun hc0 i
    by_contra hnot
    simp [c, hx, hnot] at hi
  · intro hx
    obtain ⟨i, rfl⟩ := hT hx
    have hi := congrFun hc0 i
    by_contra hnot
    simp [c, hx, hnot] at hi

/-- Taking natural parts of a positive independent row preserves its exact
cardinality and gives the finite-set subset-sum property. -/
theorem finset_of_positive_independent_row {n N : ℕ} (a : Fin n → ℤ)
    (hpos : ∀ i, 0 < a i ∧ a i ≤ (N : ℤ)) (ha : IndependentRow a) :
    ∃ A : Finset ℕ, A.card = n ∧ SumDistinct A N := by
  classical
  let b : Fin n → ℕ := fun i => (a i).toNat
  let A : Finset ℕ := Finset.univ.image b
  have hb (i : Fin n) : (b i : ℤ) = a i :=
    Int.toNat_of_nonneg (le_of_lt (hpos i).1)
  have hinj : Function.Injective b := by
    intro i j hij
    apply injective_of_no_ternary_relation a ha
    simpa only [hb] using congrArg (fun m : ℕ => (m : ℤ)) hij
  refine ⟨A, ?_, sumDistinct_of_addDissociated ?_ ?_⟩
  · dsimp [A]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_Icc.mpr
    have hbi := hpos i
    rw [← hb i] at hbi
    constructor
    · exact Nat.succ_le_of_lt (by exact_mod_cast hbi.1)
    · exact_mod_cast hbi.2
  · have himage : (A.image (fun m : ℕ => (m : ℤ)) : Set ℤ) = Set.range a := by
      simp only [A, Finset.image_image, Function.comp_def, hb, Finset.coe_image,
        Finset.coe_univ, Set.image_univ]
    rw [himage]
    exact ha.addDissociated_range

/-- Arbitrarily small positive independent rows contradict the quantified
lower bound, without using the original conjecture theorem or its negation. -/
theorem disproof_of_small_rows
    (rows : ∀ ε : ℝ, 0 < ε → ∃ n N : ℕ, 0 < n ∧ N ≠ 0 ∧ ∃ a : Fin n → ℤ,
      (∀ i, 0 < a i ∧ a i ≤ (N : ℤ)) ∧ IndependentRow a ∧
        (N : ℝ) < ε * (2 : ℝ) ^ n) :
    ¬ (∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ)
      (_ : A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective),
      N ≠ 0 → C * 2 ^ A.card < N) := by
  apply negate_bound_of_small_examples
  intro ε hε
  obtain ⟨n, N, _, hN, a, hpos, ha, hlt⟩ := rows ε hε
  obtain ⟨A, hcard, hA⟩ := finset_of_positive_independent_row a hpos ha
  exact ⟨N, A, hA, hN, by simpa only [hcard] using hlt⟩

end Erdos1Disproof
