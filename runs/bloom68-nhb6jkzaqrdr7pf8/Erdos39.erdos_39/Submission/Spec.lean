import FormalConjecturesUtil
import Submission.Asymptotics
import Submission.NoCarry
import Submission.Parabola
import Submission.LevelEncoding

/-!
# Erdős Problem 39

*Reference:* [erdosproblems.com/39](https://www.erdosproblems.com/39)
-/

namespace Erdos39

open Filter

/--
Is there an infinite Sidon set $A\subset \mathbb{N}$ such that
$\lvert A\cap \{1\ldots,N\}\rvert \gg_\epsilon N^{1/2-\epsilon}$
for all $\varepsilon > 0$?
-/
theorem erdos_39 : ∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
    ∀ᵉ  (ε  > (0 : ℝ)),
    (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[atTop] fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ) := by
  obtain ⟨U, hU_lt, hU_zero, hCard_ge, hCross⟩ :
    ∃ (U : ℕ → Finset (ℕ → ℕ)),
      (∀ k, ∀ u ∈ U k, ∀ s, u s < baseM s) ∧
      (∀ k, ∀ u ∈ U k, ∀ s ≥ k + 1, u s = 0) ∧
      (∀ k, placeWeight baseM k ≤ (U k).card) ∧
      (∀ k j, j < k → ∀ u₁ ∈ U k, ∀ u₃ ∈ U k, ∀ u₂ ∈ U j, ∀ u₄ ∈ U j,
        let p := fun s => 4 * baseM s
        let P := fun l => bertrandPrime (placeWeight baseM (l + 1))
        encodeElem p baseM k u₁ ((mixedRadix baseM (k + 1) u₁) ^ 2 % P k) +
        encodeElem p baseM j u₂ ((mixedRadix baseM (j + 1) u₂) ^ 2 % P j) =
        encodeElem p baseM k u₃ ((mixedRadix baseM (k + 1) u₃) ^ 2 % P k) +
        encodeElem p baseM j u₄ ((mixedRadix baseM (j + 1) u₄) ^ 2 % P j) →
        encodeElem p baseM k u₁ ((mixedRadix baseM (k + 1) u₁) ^ 2 % P k) =
        encodeElem p baseM k u₃ ((mixedRadix baseM (k + 1) u₃) ^ 2 % P k) ∧
        encodeElem p baseM j u₂ ((mixedRadix baseM (j + 1) u₂) ^ 2 % P j) =
        encodeElem p baseM j u₄ ((mixedRadix baseM (j + 1) u₄) ^ 2 % P j)) := by
    sorry
  exact erdos_39_from_baseM_family U hU_lt hU_zero hCard_ge hCross

-- TODO(firsching): add the various known bounds as variants.

end Erdos39

theorem Erdos39.erdos_39.disproof : ¬ (type_of% @Erdos39.erdos_39) := sorry
