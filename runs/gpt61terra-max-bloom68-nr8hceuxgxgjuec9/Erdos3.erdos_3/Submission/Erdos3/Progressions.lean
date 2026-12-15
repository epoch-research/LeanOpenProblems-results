import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Arithmetic progressions and the Erdős 3 proposition

`Target` is the conjecture proposition, with its original cofinal-length
quantifier.  The positive-step predicate is convenient for finite extremal
arguments and is related below to the set predicate used in the proposition.
-/

open Filter

namespace Erdos3Reduction

/-- The standard distinct-term arithmetic progression predicate. -/
def standardAP (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A

/-- A standard AP has the cardinality required by the specification. -/
theorem to_set_ap (A : Set ℕ) (k : ℕ) :
    standardAP A k → ∃ S ⊆ A, S.IsAPOfLength k := by
  rintro ⟨a, d, hd, hmem⟩
  let f : ℕ → ℕ := fun i => a + i * d
  have hf : Function.Injective f := by
    intro i j hij
    exact Nat.mul_right_cancel hd (Nat.add_left_cancel hij)
  refine ⟨f '' {i | i < k}, ?_, a, d, ?_, ?_⟩
  · rintro x ⟨i, hi, rfl⟩
    exact hmem i hi
  · change (f '' {i | i < k}).encard = (k : ℕ∞)
    rw [hf.encard_image, Set.Nat.encard_range]
  · ext x
    simp only [f, Set.mem_image, Set.mem_ofPred_eq,
      ENat.natCast_lt_natCast, nsmul_eq_mul, Nat.cast_id]
    aesop

/-- A set AP of length at least two has a strictly positive common difference. -/
theorem from_set_ap (A : Set ℕ) (k : ℕ) (hk : 2 ≤ k) :
    (∃ S ⊆ A, S.IsAPOfLength k) → standardAP A k := by
  rintro ⟨S, hSA, a, d, hcard, hshape⟩
  have hd : 0 < d := by
    by_contra hn
    have : d = 0 := Nat.eq_zero_of_not_pos hn
    subst d
    have hS : S ⊆ {a} := by
      rw [hshape]
      rintro x ⟨i, hi, rfl⟩
      simp
    have hbound : (k : ℕ∞) ≤ 1 := by
      rw [← hcard, ENat.card_coe_set_eq]
      exact (Set.encard_mono hS).trans_eq (Set.encard_singleton a)
    have hbound' : k ≤ 1 := by exact_mod_cast hbound
    omega
  refine ⟨a, d, hd, ?_⟩
  intro i hi
  apply hSA
  rw [hshape]
  exact ⟨i, by exact_mod_cast hi, by simp⟩

/-- For fixed length, including 0 and 1, the set and positive-difference forms coincide. -/
theorem fixed_length_iff_standard (A : Set ℕ) (k : ℕ) :
    (∃ S ⊆ A, S.IsAPOfLength k) ↔ standardAP A k := by
  constructor
  · intro h
    by_cases hk : 2 ≤ k
    · exact from_set_ap A k hk h
    · have hs : k = 0 ∨ k = 1 := by omega
      rcases hs with rfl | rfl
      · exact ⟨0, 1, by decide, by simp⟩
      · obtain ⟨S, hSA, hS⟩ := h
        obtain ⟨a, rfl⟩ := Set.IsAPOfLength.one.mp hS
        have ha : a ∈ A := hSA (by simp)
        refine ⟨a, 1, by decide, ?_⟩
        intro i hi
        have : i = 0 := by omega
        simpa [this] using ha
  · exact to_set_ap A k

/-- The cofinality quantifier in the specification gives every finite length. -/
theorem conclusion_iff_all_standard (A : Set ℕ) :
    (∃ᶠ k : ℕ in atTop, ∃ S ⊆ A, S.IsAPOfLength k) ↔
      ∀ k : ℕ, standardAP A k := by
  constructor
  · intro h k
    obtain ⟨j, hj, hAP⟩ := (frequently_atTop.mp h) (max k 2)
    have hj2 : 2 ≤ j := (le_max_right k 2).trans hj
    obtain ⟨a, d, hd, hm⟩ := from_set_ap A j hj2 hAP
    exact ⟨a, d, hd, fun i hi => hm i (hi.trans_le ((le_max_left k 2).trans hj))⟩
  · intro h
    apply frequently_atTop.mpr
    intro k
    exact ⟨k, le_rfl, to_set_ap A k (h k)⟩

/-- For nontrivial lengths, the project's AP-free predicate says exactly
    that there is no positive-step progression. -/
theorem set_free_iff_no_standard (A : Set ℕ) (k : ℕ) (hk : 2 ≤ k) :
    A.IsAPOfLengthFree k ↔ ¬ standardAP A k := by
  constructor
  · intro hfree hap
    obtain ⟨S, hSA, hS⟩ := to_set_ap A k hap
    have hle : (k : ℕ∞) ≤ 1 := hfree S hSA hS
    have hle' : k ≤ 1 := by exact_mod_cast hle
    omega
  · intro hfree S hSA hS
    exact (hfree (from_set_ap A k hk ⟨S, hSA, hS⟩)).elim

/-- Erdős problem 3, written as the exact proposition of the specification. -/
def Target : Prop :=
  ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
    ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k

/-- The target says that every set avoiding a fixed progression length at
    least three has summable reciprocals. -/
theorem target_iff_free_sets_summable : Target ↔
    ∀ (A : Set ℕ) (k : ℕ), 3 ≤ k → A.IsAPOfLengthFree k →
      Summable (fun a : A ↦ 1 / (a : ℝ)) := by
  constructor
  · intro h A k hk hfree
    by_contra hns
    apply (set_free_iff_no_standard A k (by omega)).mp hfree
    exact (conclusion_iff_all_standard A).mp (h A hns) k
  · intro h A hns
    apply (conclusion_iff_all_standard A).mpr
    intro k
    by_contra hn
    let m := max k 3
    have hm : ¬ standardAP A m := by
      rintro ⟨a, d, hd, hmem⟩
      apply hn
      refine ⟨a, d, hd, ?_⟩
      intro i hi
      exact hmem i (hi.trans_le (le_max_left k 3))
    have hmfree : A.IsAPOfLengthFree m :=
      (set_free_iff_no_standard A m (by dsimp [m]; omega)).mpr hm
    exact hns (h A m (le_max_right k 3) hmfree)

end Erdos3Reduction
