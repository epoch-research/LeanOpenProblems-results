import FormalConjecturesUtil
import Submission.Spec

/-! Scratch investigation of `Set.IsAPOfLengthWith`. -/

open scoped BigOperators

namespace ExploreAP

/-- The finite progression with initial term `n`, common difference `d`, and length `k`. -/
def ap (k n d : ℕ) : Finset ℕ :=
  (Finset.range k).image fun i => n + i * d

lemma ap_injective (n d : ℕ) (hd : 0 < d) :
    Function.Injective (fun i : ℕ => n + i * d) := by
  intro x y h
  apply Nat.mul_right_cancel hd
  exact Nat.add_left_cancel h

lemma ap_card (k n d : ℕ) (hd : 0 < d) : (ap k n d).card = k := by
  simp [ap, Finset.card_image_of_injective _ (ap_injective n d hd)]

lemma ap_isAP (k n d : ℕ) (hd : 0 < d) :
    Set.IsAPOfLengthWith (ap k n d : Set ℕ) k n d := by
  constructor
  · simpa using congrArg (fun z : ℕ => (z : ℕ∞)) (ap_card k n d hd)
  · ext x
    simp [ap]

lemma ap_prod (k n d : ℕ) (hd : 0 < d) :
    (∏ i ∈ ap k n d, i) = ∏ i ∈ Finset.range k, (n + i * d) := by
  unfold ap
  exact Finset.prod_image (ap_injective n d hd).injOn

/-- The set-level AP predicate for a finset is exactly cardinality plus the range image. -/
lemma ap_spec_iff (s : Finset ℕ) (k n d : ℕ) :
    Set.IsAPOfLengthWith (s : Set ℕ) k n d ↔ s.card = k ∧ s = ap k n d := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h.card
    · ext x
      have hx := Set.ext_iff.mp h.eq x
      simpa [ap] using hx
  · rintro ⟨hc, hs⟩
    constructor
    · simpa using congrArg (fun z : ℕ => (z : ℕ∞)) hc
    · ext x
      have hx := Finset.ext_iff.mp hs x
      simpa [ap] using hx

/-- The specification uses exactly the usual product formula, with no AP coercion loophole. -/
theorem erdos_formula_iff (k l : ℕ) :
    Erdos672.Erdos672With k l ↔
      ∀ n > 0, ∀ d > 0, n.gcd d = 1 →
        ∀ q : ℕ, (∏ i ∈ Finset.range k, (n + i * d)) ≠ q ^ l := by
  constructor
  · intro h n hn d hd hcop q
    have hh := h (ap k n d) (ap_card k n d hd) n hn d hd hcop (ap_isAP k n d hd) q
    simpa only [ap_prod k n d hd] using hh
  · intro h s hs n hn d hd hcop hap q
    have heq : s = ap k n d := ((ap_spec_iff s k n d).mp hap).2
    rw [heq, ap_prod k n d hd]
    exact h n hn d hd hcop q

/-- A negation of the spec amounts to a genuine positive, coprime perfect-power example. -/
theorem not_erdos_formula_iff (k l : ℕ) :
    ¬ Erdos672.Erdos672With k l ↔
      ∃ n > 0, ∃ d > 0, n.gcd d = 1 ∧
        ∃ q : ℕ, (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l := by
  rw [erdos_formula_iff]
  push Not
  rfl

/-- The requested `disproof` has the universal-conjecture meaning. -/
theorem disproof_iff_formula :
    (¬ (type_of% @Erdos672.erdos_672)) ↔
      ∀ k ≥ 4, ∀ l > 1, ∀ n > 0, ∀ d > 0, n.gcd d = 1 →
        ∀ q : ℕ, (∏ i ∈ Finset.range k, (n + i * d)) ≠ q ^ l := by
  simp only [not_exists, not_and, not_not, erdos_formula_iff]


/-- Example of an explicit four-term AP and its product. -/
theorem example_AP4 :
    Set.IsAPOfLengthWith (({1, 2, 3, 4} : Finset ℕ) : Set ℕ) 4 1 1 := by
  constructor
  · simp
  · ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by norm_num, by norm_num⟩
      · exact ⟨1, by norm_num, by norm_num⟩
      · exact ⟨2, by norm_num, by norm_num⟩
      · exact ⟨3, by norm_num, by norm_num⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < 4 := by exact_mod_cast hi
      interval_cases i <;> norm_num

/-- Once the general bridge is available, a concrete AP is decidable. -/
theorem example_AP4_via_decide :
    Set.IsAPOfLengthWith (({1, 2, 3, 4} : Finset ℕ) : Set ℕ) 4 1 1 := by
  apply (ap_spec_iff _ 4 1 1).2
  decide



/-- Direct simplification is convenient for small literal progressions. -/
theorem example_AP4_by_simp :
    Set.IsAPOfLengthWith (({1, 2, 3, 4} : Finset ℕ) : Set ℕ) 4 1 1 := by
  simp [Set.IsAPOfLengthWith, Set.ext_iff, Nat.exists_lt_succ_left,
    -Order.lt_two_iff, eq_comm]

theorem example_AP3_by_simp :
    Set.IsAPOfLengthWith (({1, 25, 49} : Finset ℕ) : Set ℕ) 3 1 24 := by
  simp [Set.IsAPOfLengthWith, Set.ext_iff, Nat.exists_lt_succ_left,
    -Order.lt_two_iff, eq_comm]

theorem example_prod4 : (∏ i ∈ ({1, 2, 3, 4} : Finset ℕ), i) = 24 := by
  norm_num [Finset.prod_insert]

/-- The same check uses literal finsets only (no auxiliary AP construction). -/
theorem example_counterexample3_literal : ¬ Erdos672.Erdos672With 3 2 := by
  intro h
  have hne := h ({1, 25, 49} : Finset ℕ) (by decide) 1 (by decide) 24 (by decide)
    (by decide) example_AP3_by_simp 35
  exact hne (by norm_num [Finset.prod_insert])


/-- A sanity check: the assertion is false for length three, which is outside the stated bound. -/
theorem example_counterexample3 : ¬ Erdos672.Erdos672With 3 2 := by
  intro h
  have hne := h (ap 3 1 24) (ap_card 3 1 24 (by decide))
    1 (by decide) 24 (by decide) (by decide) (ap_isAP 3 1 24 (by decide)) 35
  apply hne
  rw [ap_prod 3 1 24 (by decide)]
  norm_num [Finset.prod_range_succ]


/-- The formula equivalence makes such witness proofs very short. -/
theorem example_counterexample3_via_formula : ¬ Erdos672.Erdos672With 3 2 := by
  rw [not_erdos_formula_iff]
  refine ⟨1, by decide, 24, by decide, by decide, 35, ?_⟩
  norm_num [Finset.prod_range_succ]

#print axioms erdos_formula_iff
#print axioms not_erdos_formula_iff
#print axioms disproof_iff_formula
#print axioms example_AP4_by_simp
#print axioms example_prod4
#print axioms example_counterexample3_literal
#print axioms example_counterexample3_via_formula

end ExploreAP
