import Submission.BaseCaseTwo
import Submission.BaseCaseThree

/-!
# Verified cases and the remaining range of Erdős 714

The exact conjectured bounds hold for `r = 2` and `r = 3`. Consequently the
universal conjecture is equivalent to its restriction to `r ≥ 4`. For every
`r ≥ 3`, containment also gives a lower bound with exponent `5/3`; this is
strictly weaker than the requested exponent when `r ≥ 4`.

This file does not import or use either placeholder in `Submission.Spec`.
-/

namespace Erdos714BaseCase

open SimpleGraph Filter

/-- The exact conjectured lower bound for the two verified parameter values. -/
theorem known_cases (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) ≤
        (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) := by
  have h : r = 2 ∨ r = 3 := by omega
  rcases h with rfl | rfl
  · exact base_case_two
  · exact base_case_three

/-- Increasing both parts of a forbidden complete bipartite graph contains the
original forbidden graph as a non-induced subgraph. -/
theorem completeBipartite_isContained_of_le {s r : ℕ} (h : s ≤ r) :
    completeBipartiteGraph (Fin s) (Fin s) ⊑
      completeBipartiteGraph (Fin r) (Fin r) := by
  refine ⟨{ toHom := {
    toFun := Sum.map (Fin.castLE h) (Fin.castLE h)
    map_rel' := ?_ }, injective' := ?_ }⟩
  · intro u v huv
    cases u <;> cases v <;> simp_all [completeBipartiteGraph]
  · exact Sum.map_injective.mpr ⟨Fin.castLE_injective h, Fin.castLE_injective h⟩

/-- The known exponent `5/3` transfers to all larger balanced forbidden graphs. -/
theorem lower_bound_five_thirds (r n : ℕ) (hr : 3 ≤ r) (hn : 128 ≤ n) :
    (1 / 4096 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / (3 : ℝ)) ≤
      (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) := by
  apply (lower_bound_three n hn).trans
  exact_mod_cast (completeBipartite_isContained_of_le hr).extremalNumber_le (n := n)

/-- The original quantifiers reduce exactly to the still-unproved range `r ≥ 4`.
Neither direction assumes either target theorem in `Submission.Spec`. -/
theorem conjecture_iff_remaining :
    (∀ r : ℕ, 2 ≤ r → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) ≤
        (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ)) ↔
    (∀ r : ℕ, 4 ≤ r → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) ≤
        (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ)) := by
  constructor
  · intro h r hr
    exact h r (by omega)
  · intro h r hr
    by_cases hfour : 4 ≤ r
    · exact h r hfour
    · exact known_cases r hr (by omega)

/-- An exact counterexample criterion. It requires one fixed parameter `r ≥ 4`
and arbitrarily large violations for every positive constant; it does not
assert that such a parameter exists. -/
theorem neg_conjecture_iff_counterexample :
    (¬ (∀ r : ℕ, 2 ≤ r → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) ≤
        (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ))) ↔
    (∃ r : ℕ, 4 ≤ r ∧ ∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) <
        c * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ))) := by
  rw [conjecture_iff_remaining]
  simp only [Filter.eventually_atTop, not_forall, not_exists, not_and,
    not_le, exists_prop]

end Erdos714BaseCase
