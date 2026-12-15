import FormalConjecturesUtil
import Submission.Bounds
import Submission.CharThree
import Submission.FixedCharacteristic
import Submission.BinaryFive
import Submission.PowerGraph

/-!
# Erdős Problem 1159

*References:*
- [erdosproblems.com/1159](https://www.erdosproblems.com/1159)
- [ESS83] Erdős, P. and Silverman, R. and Stein, A., *Intersection properties of families containing
  sets of nearly the same size*. Ars Combin. (1983), 247--259.
- [Er81] Erdős, P., *On the combinatorial problems which I would most like to see solved*.
  Combinatorica (1981), 25-42.
-/

open Configuration

namespace Erdos1159

/--
Determine whether there exists a constant $C>1$ such that the following holds.

Let $P$ be a finite [projective plane](https://en.wikipedia.org/wiki/Projective_plane). Must there exist a set of points $S$ such that $1\leq \lvert S\cap \ell\rvert \leq C$ for all lines $\ell$?
-/
theorem erdos_1159 : 
    ∃ C : ℕ, 1 < C ∧
      ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
        ∀ _ : ProjectivePlane P L, ∃ S : Set P, ∀ l : L,
          1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ C := by
  sorry

end Erdos1159

theorem Erdos1159.erdos_1159.disproof : ¬ (type_of% @Erdos1159.erdos_1159) := sorry

/-- Any constant satisfying the conjecture must be at least four. -/
theorem Erdos1159.uniform_bound_requires_four :
    (type_of% @Erdos1159.erdos_1159) → ∃ C : ℕ, 4 ≤ C ∧
      ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
        ∀ _ : ProjectivePlane P L, ∃ S : Set P, ∀ l : L,
          1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ C := by
  rintro ⟨C, _, h⟩
  exact ⟨C, Erdos1159.Bounds.any_universal_constant_ge_four C h, h⟩
