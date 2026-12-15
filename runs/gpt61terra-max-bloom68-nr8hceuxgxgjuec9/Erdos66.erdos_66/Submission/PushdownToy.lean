import Submission.DigitProducts
import Submission.FiniteCompactness

/-!
A kernel-checked ordinary-sum audit of the infinite coupled endpoint
example in `PushdownCarryObstruction.md`: its five-bit prefix, zero-padding
compatibility, and four representation counts. The general carry-matrix and
asymptotic obstruction theorems in that note are not formalized here.
-/

namespace Erdos66

open AdditiveCombinatorics

/-- The finite automaton records parity, presence of adjacent ones, and
its most recent low-to-high digit. -/
structure CoupledToyState where
  parity : Bool
  adjacent : Bool
  previous : Bool
  deriving DecidableEq

def coupledToyStep (s : CoupledToyState) (d : Bool) : CoupledToyState :=
  ⟨Bool.xor s.parity d, s.adjacent || (s.previous && d), d⟩

def coupledToyAccept (s : CoupledToyState) : Bool := s.parity == s.adjacent

def coupledToyRun (n : ℕ) : ℕ → CoupledToyState
  | 0 => ⟨false, false, false⟩
  | m + 1 => coupledToyStep (coupledToyRun n m) (Nat.testBit n m)

/-- Appending a zero preserves acceptance, so repeated zero-padding is legal. -/
theorem coupledToy_zero_step (s : CoupledToyState) :
    coupledToyAccept (coupledToyStep s false) = coupledToyAccept s := by
  cases s with
  | mk p h t => cases p <;> cases h <;> cases t <;> decide

/-- Once all nonzero digits have been read, any number of zero digits
preserves the result. -/
theorem coupledToy_accept_padding (n m l : ℕ) (hn : n < 2 ^ m) (hml : m ≤ l) :
    coupledToyAccept (coupledToyRun n l) = coupledToyAccept (coupledToyRun n m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hml
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : n < 2 ^ (m + k) :=
      lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (Nat.le_add_right m k))
    rw [Nat.add_succ, coupledToyRun, Nat.testBit_eq_false_of_lt hk,
      coupledToy_zero_step, ih (Nat.le_add_right m k)]


/-- The 32-prefix of the parity/adjacent-ones digit automaton. -/
def coupledToyDigits : Finset ℕ :=
  {0, 5, 7, 9, 10, 11, 13, 14, 17, 18, 19, 20, 22, 25, 26, 28, 31}

/-- The displayed prefix is exactly the five-bit automaton language. -/
theorem coupledToy_prefix_agrees :
    ∀ n : Fin 32,
      (coupledToyAccept (coupledToyRun n.val 5) = true ↔ n.val ∈ coupledToyDigits) := by
  decide


/-- Regard the finite prefix as a set of integers. -/
def coupledToy : Set ℕ := {n | n ∈ coupledToyDigits}

/-- The globally defined set recognized by the coupled binary machine.
Reading `n` digits is sufficient because `n < 2 ^ n`. -/
def coupledToyGlobal : Set ℕ :=
  {n | coupledToyAccept (coupledToyRun n n) = true}

/-- The finite list is the actual prefix of the globally defined machine. -/
theorem coupledToy_global_prefix (n : ℕ) (hn : n < 32) :
    n ∈ coupledToyGlobal ↔ n ∈ coupledToy := by
  have h5 : n < 2 ^ 5 := by norm_num; exact hn
  have hbits : n < 2 ^ n := Nat.lt_pow_self (by decide)
  have heq : coupledToyAccept (coupledToyRun n n) =
      coupledToyAccept (coupledToyRun n 5) := by
    by_cases h : n ≤ 5
    · symm
      exact coupledToy_accept_padding n n 5 hbits h
    · exact coupledToy_accept_padding n 5 n h5 (by omega)
  change (coupledToyAccept (coupledToyRun n n) = true ↔ n ∈ coupledToyDigits)
  rw [heq]
  exact coupledToy_prefix_agrees ⟨n, hn⟩

/-- Compute the ordered representation count by scanning its first summand. -/
lemma coupledToy_sumRep (n : ℕ) :
    sumRep coupledToy n =
      ((Finset.range (n + 1)).filter
        (fun i ↦ i ∈ coupledToyDigits ∧ n - i ∈ coupledToyDigits)).card := by
  classical
  simp only [sumRep_def, Finset.Nat.antidiagonal_eq_map, Finset.filter_map,
    Finset.card_map, coupledToy, Set.mem_ofPred_eq, Function.comp_apply]
  rfl

/-- In the toy prefix, the two endpoints at 7 and 15 agree rather than
being in the product-set relation; the next endpoint 31 has a spike. -/
theorem coupledToy_counts :
    sumRep coupledToy 7 = 2 ∧ sumRep coupledToy 15 = 2 ∧
      sumRep coupledToy 10 = 3 ∧ sumRep coupledToy 31 = 12 := by
  rw [coupledToy_sumRep, coupledToy_sumRep, coupledToy_sumRep, coupledToy_sumRep]
  decide

/-- The same four counts hold for the one infinite automaton set. -/
theorem coupledToyGlobal_counts :
    sumRep coupledToyGlobal 7 = 2 ∧ sumRep coupledToyGlobal 15 = 2 ∧
      sumRep coupledToyGlobal 10 = 3 ∧ sumRep coupledToyGlobal 31 = 12 := by
  have heq (n : ℕ) (hn : n < 32) :
      sumRep coupledToyGlobal n = sumRep coupledToy n := by
    apply sumRep_set_local
    intro i hi
    exact coupledToy_global_prefix i (by omega)
  rw [heq 7 (by omega), heq 15 (by omega), heq 10 (by omega), heq 31 (by omega)]
  exact coupledToy_counts

/-- The finite list of representations at 10. -/
lemma coupledToy_repr_ten_finset :
    ((Finset.HasAntidiagonal.antidiagonal 10).filter
      (fun p : ℕ × ℕ ↦ p.1 ∈ coupledToyDigits ∧ p.2 ∈ coupledToyDigits)) =
      ({(0, 10), (5, 5), (10, 0)} : Finset (ℕ × ℕ)) := by
  decide

/-- The global machine has precisely these three ordered representations;
`(5,5)` carries at the first binary digit while the other two do not. -/
theorem coupledToyGlobal_representations_ten :
    representations coupledToyGlobal 10 =
      ({(0, 10), (5, 5), (10, 0)} : Finset (ℕ × ℕ)) := by
  classical
  have hlocal : representations coupledToyGlobal 10 = representations coupledToy 10 := by
    apply Finset.ext
    rintro ⟨a, b⟩
    simp only [mem_representations]
    constructor
    · rintro ⟨hs, ha, hb⟩
      exact ⟨hs, (coupledToy_global_prefix a (by omega)).mp ha,
        (coupledToy_global_prefix b (by omega)).mp hb⟩
    · rintro ⟨hs, ha, hb⟩
      exact ⟨hs, (coupledToy_global_prefix a (by omega)).mpr ha,
        (coupledToy_global_prefix b (by omega)).mpr hb⟩
  rw [hlocal]
  apply Finset.ext
  rintro ⟨a, b⟩
  have h := Finset.ext_iff.mp coupledToy_repr_ten_finset (a, b)
  simpa only [mem_representations, coupledToy, Set.mem_ofPred_eq, Finset.mem_filter,
    Finset.HasAntidiagonal.mem_antidiagonal] using h

/-- At target 10, exactly one ordered pair produces a first-bit carry,
and two do not. -/
theorem coupledToyGlobal_ten_both_carries :
    ((representations coupledToyGlobal 10).filter
      (fun p ↦ 2 ≤ p.1 % 2 + p.2 % 2)).card = 1 ∧
    ((representations coupledToyGlobal 10).filter
      (fun p ↦ p.1 % 2 + p.2 % 2 < 2)).card = 2 := by
  rw [coupledToyGlobal_representations_ten]
  decide

/-- This coupled machine breaks the rigid independent-product endpoint rule
at block size 8. -/
theorem coupledToyGlobal_breaks_product_rule :
    sumRep coupledToyGlobal 15 ≠ 0 ∧
      sumRep coupledToyGlobal 15 ≠ 2 * sumRep coupledToyGlobal 7 := by
  obtain ⟨h7, h15, _, _⟩ := coupledToyGlobal_counts
  omega

end Erdos66
