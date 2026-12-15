import Submission.C4Upper
import Submission.C4Lower

/-!
# A checked special case of Erdős 713

The general tropical injective-profile question is not resolved here.  Combining
independent upper and subsequential lower bounds proves that a sharp power
asymptotic for any graph H with C₄ ⊑ H ⊑ K₂,ₜ has exponent 3/2.  The two
imported files do not import `Submission.Spec`; the proof uses no admitted
specification theorem.
-/

open Filter SimpleGraph Asymptotics

namespace Erdos713TropicalSpecialCases

open scoped Classical in
/-- Containing C₄ forces a sharp power exponent to be at least 3/2.  Only an
unbounded subsequence of C₄-free incidence graphs is needed. -/
theorem exponent_ge_three_halves_of_contains_cycle4 {W : Type*} (H : SimpleGraph W)
    (hc4 : cycleGraph 4 ⊑ H) {a c : ℝ}
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : (3 : ℝ) / 2 ≤ a := by
  have hmono : IsBigO atTop
      (fun n : ℕ => (extremalNumber n (cycleGraph 4) : ℝ))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
    apply Asymptotics.isBigO_of_le atTop
    intro n
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast (hc4.extremalNumber_le (n := n))
  by_contra hnot
  have ha : a < (3 : ℝ) / 2 := lt_of_not_ge hnot
  have hlittle : IsLittleO atTop (fun n : ℕ => c * (n : ℝ) ^ a)
      (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2)) :=
    (Erdos713.C4Lower.nat_rpow_isLittleO_of_lt ha).const_mul_left c
  exact Erdos713.C4Lower.extremalNumber_not_littleO
    (hmono.trans_isLittleO (heq.trans_isLittleO hlittle))

open scoped Classical in
/-- Any positive-coefficient sharp power asymptotic for a graph between C₄
and a complete bipartite graph with a two-vertex side has exponent 3/2. -/
theorem exponent_eq_three_halves_of_between {W : Type*} (H : SimpleGraph W) (t : ℕ)
    (hc4 : cycleGraph 4 ⊑ H)
    (hsub : H ⊑ completeBipartiteGraph (Fin 2) (Fin t))
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = (3 : ℝ) / 2 := by
  exact le_antisymm
    (Erdos713C4Upper.exponent_le_three_halves H t hsub hc heq)
    (exponent_ge_three_halves_of_contains_cycle4 H hc4 heq)

open scoped Classical in
/-- The rationality conclusion of Erdős 713 holds for all such H. -/
theorem rationality_of_between {W : Type*} (H : SimpleGraph W) (t : ℕ)
    (hc4 : cycleGraph 4 ⊑ H)
    (hsub : H ⊑ completeBipartiteGraph (Fin 2) (Fin t))
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  have ha := exponent_eq_three_halves_of_between H t hc4 hsub hc heq
  refine ⟨(3 / 2 : ℚ), ?_⟩
  norm_num [ha]

open scoped Classical in
/-- In particular, any such sharp power for C₄ itself has exponent 3/2. -/
theorem cycle4_exponent_eq_three_halves {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (cycleGraph 4) : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = (3 : ℝ) / 2 := by
  exact exponent_eq_three_halves_of_between (cycleGraph 4) 2
    (SimpleGraph.IsContained.refl _)
    Erdos713C4Upper.K22_iso_cycle4.symm.isContained hc heq

end Erdos713TropicalSpecialCases
