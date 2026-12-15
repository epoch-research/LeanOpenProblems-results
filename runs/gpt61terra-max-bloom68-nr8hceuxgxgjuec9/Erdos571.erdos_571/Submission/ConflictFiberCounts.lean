import Submission.ConflictFiberAveraging

/-!
# Concrete counts of equal-endpoint pairs

The sums in the fiber averaging lemma are exactly the cardinalities of
ordered pairs with equal endpoints, and of the bad such pairs.  These
bijections make the counting interface independent of how fibers are
enumerated.
-/

open Finset
open scoped Classical

namespace E571ConflictFiberAverage

open E571ConflictSelectionAverage

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]

/-- Ordered candidate pairs whose endpoints coincide. -/
abbrev EqualEndpointPair (endpoint : A → B) :=
  {ab : A × A // endpoint ab.1 = endpoint ab.2}

/-- Ordered equal-endpoint pairs that are bad. -/
abbrev BadEqualEndpointPair (endpoint : A → B) (Bad : A → A → Prop) :=
  {ab : A × A // endpoint ab.1 = endpoint ab.2 ∧ Bad ab.1 ab.2}

/-- The pair of candidates in an endpoint fiber is exactly a pair with a
common endpoint whose first endpoint is that prescribed value. -/
def fiberPairEquiv (endpoint : A → B) (b : B) :
    (Fiber endpoint b × Fiber endpoint b) ≃
      {ab : EqualEndpointPair endpoint // endpoint ab.val.1 = b} where
  toFun ab := ⟨⟨(ab.1.val,ab.2.val), ab.1.property.trans ab.2.property.symm⟩,
    ab.1.property⟩
  invFun ab := ⟨⟨ab.val.val.1, ab.property⟩,
    ⟨ab.val.val.2, ab.val.property.symm.trans ab.property⟩⟩
  left_inv := by
    intro ab
    rcases ab with ⟨⟨a,ha⟩,⟨c,hc⟩⟩
    rfl
  right_inv := by
    intro ab
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The analogous bijection after imposing an arbitrary bad-pair relation. -/
def badFiberPairEquiv (endpoint : A → B) (Bad : A → A → Prop) (b : B) :
    {ab : Fiber endpoint b × Fiber endpoint b // Bad ab.1.val ab.2.val} ≃
      {ab : BadEqualEndpointPair endpoint Bad // endpoint ab.val.1 = b} where
  toFun ab := ⟨⟨(ab.val.1.val,ab.val.2.val),
    ab.val.1.property.trans ab.val.2.property.symm, ab.property⟩, ab.val.1.property⟩
  invFun ab := ⟨⟨⟨ab.val.val.1, ab.property⟩,
    ⟨ab.val.val.2, ab.val.property.1.symm.trans ab.property⟩⟩, ab.val.property.2⟩
  left_inv := by
    intro ab
    apply Subtype.ext
    rcases ab.val with ⟨⟨a,ha⟩,⟨c,hc⟩⟩
    rfl
  right_inv := by
    intro ab
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The grouped sum is the actual number of equal-endpoint ordered pairs. -/
theorem totalPairs_eq_card (endpoint : A → B) :
    totalPairs endpoint = Fintype.card (EqualEndpointPair endpoint) := by
  classical
  let e : EqualEndpointPair endpoint → B := fun ab => endpoint ab.val.1
  have hsum := Fintype.card_congr (Equiv.sigmaFiberEquiv e)
  rw [Fintype.card_sigma] at hsum
  calc
    totalPairs endpoint = ∑ b : B, Fintype.card (Fiber endpoint b × Fiber endpoint b) := by
      simp only [totalPairs, Fintype.card_prod, pow_two]
    _ = ∑ b : B, Fintype.card {ab : EqualEndpointPair endpoint // e ab = b} := by
      apply Finset.sum_congr rfl
      intro b hb
      exact Fintype.card_congr (fiberPairEquiv endpoint b)
    _ = Fintype.card (EqualEndpointPair endpoint) := hsum

/-- The grouped bad-pair sum is the actual number of bad equal-endpoint
ordered pairs. -/
theorem badFiberPairs_eq_card (endpoint : A → B) (Bad : A → A → Prop) :
    badFiberPairs endpoint Bad = Fintype.card (BadEqualEndpointPair endpoint Bad) := by
  classical
  let e : BadEqualEndpointPair endpoint Bad → B := fun ab => endpoint ab.val.1
  have hsum := Fintype.card_congr (Equiv.sigmaFiberEquiv e)
  rw [Fintype.card_sigma] at hsum
  calc
    badFiberPairs endpoint Bad =
        ∑ b : B, Fintype.card {ab : Fiber endpoint b × Fiber endpoint b // Bad ab.1.val ab.2.val} := by
      apply Finset.sum_congr rfl
      intro b hb
      simpa [badFiberPairs, badPairs] using
        (Fintype.card_subtype (fun ab : Fiber endpoint b × Fiber endpoint b => Bad ab.1.val ab.2.val)).symm
    _ = ∑ b : B, Fintype.card {ab : BadEqualEndpointPair endpoint Bad // e ab = b} := by
      apply Finset.sum_congr rfl
      intro b hb
      exact Fintype.card_congr (badFiberPairEquiv endpoint Bad b)
    _ = Fintype.card (BadEqualEndpointPair endpoint Bad) := hsum

end E571ConflictFiberAverage
