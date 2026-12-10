import Mathlib

/-! # Counting the dimensions of rooted-copy incidence charts -/
namespace BC
open Finset

/-- Iterating the fresh-vertices/fresh-edges inequality. `V i` denotes the
nonroots of copy `i` in the host, `E i` its host edges. Both unions allow
arbitrary coincidences, including repeated identical copies. -/
theorem union_budget {I U W : Type*} [DecidableEq U] [DecidableEq W]
    (V : I → Finset U) (E : I → Finset W) {a b : ℕ}
    (step : ∀ (s : Finset I) i, i ∉ s →
      b * ((V i) \ s.biUnion V).card ≤ a * ((E i) \ s.biUnion E).card)
    (s : Finset I) : b * (s.biUnion V).card ≤ a * (s.biUnion E).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h := add_le_add (step s i hi) ih
    simp only [← Nat.mul_add, card_sdiff_add_card, biUnion_insert] at h ⊢
    exact h

/-- Number of input variables in a chart, versus `a*M` coefficient outputs
and `s` marked coordinates. `M` is the number of monomials *per* polynomial;
`e` is the number of distinct host edges, not the number before gluing. -/
theorem incidence_budget {a b r M e v s : ℕ} (hpivot : e ≤ M)
    (hbal : b * v ≤ a * e) (hs : b*r + a + 1 < s) :
    b*(r+v) + a*(M-e) + a + 1 < a*M + s := by
  have hm := congrArg (a * ·) (Nat.sub_add_cancel hpivot)
  simp only [Nat.mul_add] at hm ⊢
  omega

end BC
