import Submission.Erdos672CubicCommonAnchor
import Submission.Erdos672PrimeRows

/-!
# A necessary mixed-anchor condition

The common-anchor exclusion is unconditional for positive progressions.
Combining it with the independently proved prime-row condition shows what a
hypothetical perfect-power progression must look like.  This is a necessary
condition, not a proof that such a progression exists or does not exist.
-/

open scoped BigOperators

namespace Erdos672CubicMixedAnchor

open Erdos672CubicCommonAnchor

/-- For any proposed anchor, a hypothetical primitive perfect-power
progression of length at least 22 has a nonzero prime row with a different
center; moreover that row cannot also be centered at the proposed anchor. -/
theorem perfect_power_requires_another_anchor
    (n d k l q j : ℕ) (hn : 0 < n) (hd : 0 < d)
    (hk : 22 ≤ k) (hj : j < k) (hl : 3 ∣ l) (hcop : n.Coprime d)
    (hprod : (∏ i ∈ Finset.range k, (n+i*d)) = q^l) :
    ∃ p < k, p.Prime ∧
      (∃ i < k, (padicValNat p (n+i*d) : ZMod l) ≠ 0) ∧
      (∃ i < k, i ≠ j ∧ (padicValNat p (n+i*d) : ZMod l) ≠
        (padicValNat p (Nat.dist i j) : ZMod l)) ∧
      ∃ j' < k, j' ≠ j ∧
        (∀ i < k, i ≠ j' → (padicValNat p (n+i*d) : ZMod l) =
          (padicValNat p (Nat.dist i j') : ZMod l)) ∧
        (padicValNat p (n+j'*d) : ZMod l) =
          -(∑ i ∈ (Finset.range k).erase j', (padicValNat p (Nat.dist i j') : ZMod l)) := by
  have hbad := no_common_anchor_multiple_three n d k j l hn hd hk hj hl
  unfold CommonAnchorRows at hbad
  push Not at hbad
  obtain ⟨p,hp,hnzero,hndist⟩ := hbad
  have hpk : p < k := by
    by_contra hnot
    have hge : k ≤ p := by omega
    have hzero := Erdos672PrimeRows.large_prime_row_eq_zero_of_power
      hn (by omega : 0 < k) hcop hp hge hprod
    obtain ⟨i,hi,hne⟩ := hnzero
    apply hne
    simpa [Erdos672PrimeRows.valuationRow] using hzero i hi
  rcases Erdos672PrimeRows.prime_valuation_rows_of_power
      hn (by omega : 0 < k) hcop hprod p hp with hzero | ⟨j',hj',hother,hcenter⟩
  · obtain ⟨i,hi,hne⟩ := hnzero
    exact False.elim (hne (hzero i hi))
  · have hjne : j' ≠ j := by
      intro heq
      subst j'
      obtain ⟨i,hi,hij,hne⟩ := hndist
      exact hne (hother i hi hij)
    exact ⟨p,hpk,hp,hnzero,hndist,j',hj',hjne,hother,hcenter⟩

/-- In particular, any such hypothetical progression must have at least two
distinct primes below the length with nonzero valuation rows modulo `l`. -/
theorem perfect_power_requires_two_nonzero_small_rows
    (n d k l q : ℕ) (hn : 0 < n) (hd : 0 < d) (hk : 22 ≤ k)
    (hl : 3 ∣ l) (hcop : n.Coprime d)
    (hprod : (∏ i ∈ Finset.range k, (n+i*d)) = q^l) :
    ∃ p₁ p₂, p₁.Prime ∧ p₂.Prime ∧ p₁ < k ∧ p₂ < k ∧ p₁ ≠ p₂ ∧
      (∃ i < k, (padicValNat p₁ (n+i*d) : ZMod l) ≠ 0) ∧
      (∃ i < k, (padicValNat p₂ (n+i*d) : ZMod l) ≠ 0) := by
  obtain ⟨p₁,hp₁k,hp₁,hnzero₁,_,j₁,hj₁,_,hother₁,_⟩ :=
    perfect_power_requires_another_anchor n d k l q 0 hn hd hk (by omega) hl hcop hprod
  obtain ⟨p₂,hp₂k,hp₂,hnzero₂,hbad₂,j₂,hj₂,hjne₂,hother₂,hcenter₂⟩ :=
    perfect_power_requires_another_anchor n d k l q j₁ hn hd hk hj₁ hl hcop hprod
  have hne : p₁ ≠ p₂ := by
    intro heq
    subst p₂
    obtain ⟨i,hi,hij,hval⟩ := hbad₂
    exact hval (hother₁ i hi hij)
  exact ⟨p₁,p₂,hp₁,hp₂,hp₁k,hp₂k,hne,hnzero₁,hnzero₂⟩

end Erdos672CubicMixedAnchor
