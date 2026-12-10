import FormalConjecturesUtil
import Submission.Cluster
import Submission.Transfer
import Submission.GCD
import Submission.Selection

/-!
# A polynomial bound for restricted-sum prime support

A positive set whose restricted pair sums are supported on `s ≥ 2` primes has
at most `5 * s^6` elements.  Pruning the largest denominator depths at each
prime yields a small retained subset with small primitive height.  The uniform
gcd-transfer inequality prevents that height from being too small.
-/

namespace Erdos126Aux

open scoped BigOperators

/-- Polynomial cardinality bound for a primitive positive restricted-sum set.
The support set may contain extra elements, including nonprimes. -/
theorem primitive_sum_clique_card_bound {A S : Finset ℕ}
    (hpositive : ∀ a ∈ A, 0 < a)
    (hsupport : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S)
    (hprimitive : A.gcd id = 1) (hcardS : 2 ≤ S.card) :
    A.card ≤ 5 * S.card ^ 6 := by
  classical
  let s := S.card
  let k := 4 * s ^ 5 + 1
  have hs : 2 ≤ s := hcardS
  have hspos : 0 < s := by omega
  have hkpos : 1 ≤ k := by dsimp [k]; omega
  have h2s : 2 * s ≤ s ^ 6 := by
    calc
      2 * s ≤ s * s := Nat.mul_le_mul_right s hs
      _ = s ^ 2 := (pow_two s).symm
      _ ≤ s ^ 6 := Nat.pow_le_pow_right hspos (by omega)
  by_contra! hlarge
  have hn : s * (k + 1) ≤ A.card := by
    dsimp [k]
    change 5 * s ^ 6 < A.card at hlarge
    nlinarith
  have hcardA : 2 ≤ A.card := by
    have hsk : s ≤ s * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let H := A.max' hne
  have hH : H ∈ A := Finset.max'_mem A hne
  have hmax : ∀ a ∈ A, a ≤ H := fun a ha => Finset.le_max' A a ha
  have hHpos : 0 < H := hpositive H hH
  have hHtwo : 2 ≤ H := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
    have hap := hpositive a ha
    have hbp := hpositive b hb
    have ham := hmax a ha
    have hbm := hmax b hb
    omega
  have h2HH : 2 * H ≤ H ^ 2 := by nlinarith
  let w : ℕ → ℕ → ℕ := fun p a => (sumDen H a).factorization p
  have hwH : ∀ p ∈ S, w p H = 0 := by
    intro p _
    simp [w, sumDen_self hHpos]
  obtain ⟨B, hBA, hHB, hBcard, hweights⟩ :=
    exists_subset_remove_largest_weights A H hH S k w hwH
  have hsB : s ≤ B.card := by
    change A.card ≤ B.card + s * k at hBcard
    nlinarith
  obtain ⟨T, hTB, hHT, hTcard⟩ :=
    exists_subset_card_eq_containing B H s hsB hHB (by omega)
  have hTA : T ⊆ A := hTB.trans hBA
  have hdenpow : ∀ a ∈ T, a ≠ H →
      (sumDen H a) ^ k ≤ (2 * H) ^ (s ^ 2) := by
    intro a ha hane
    have hapos : 0 < a := hpositive a (hTA ha)
    have hdpos : 0 < sumDen H a := sumDen_pos hHpos hapos
    have hdsupport : (sumDen H a).primeFactors ⊆ S :=
      (sumDen_primeFactors_subset H a).trans (hsupport H hH a (hTA ha) hane.symm)
    have hpart : ∀ p ∈ (sumDen H a).primeFactors,
        (p ^ (sumDen H a).factorization p) ^ k ≤ (2 * H) ^ s := by
      intro p hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have he : 0 < (sumDen H a).factorization p :=
        hprime.factorization_pos_of_dvd hdpos.ne' (Nat.dvd_of_mem_primeFactors hp)
      have hrank := hweights a (hTB ha) p (hdsupport hp) he
      change k + 1 ≤ (A.filter (fun b => b ≠ H ∧
        (sumDen H a).factorization p ≤ (sumDen H b).factorization p)).card at hrank
      have hr : 2 ≤ (A.filter (fun b => b ≠ H ∧
          (sumDen H a).factorization p ≤ (sumDen H b).factorization p)).card := by omega
      have hc := cluster_power_bound hH hpositive hmax hsupport hprime he hr
      have hkr : k ≤ (A.filter (fun b => b ≠ H ∧
          (sumDen H a).factorization p ≤ (sumDen H b).factorization p)).card - 1 := by omega
      calc
        (p ^ (sumDen H a).factorization p) ^ k =
            p ^ ((sumDen H a).factorization p * k) := (pow_mul _ _ _).symm
        _ ≤ p ^ ((sumDen H a).factorization p *
            ((A.filter (fun b => b ≠ H ∧
              (sumDen H a).factorization p ≤ (sumDen H b).factorization p)).card - 1)) :=
          Nat.pow_le_pow_right hprime.pos (Nat.mul_le_mul_left _ hkr)
        _ ≤ (2 * H) ^ s := hc.le
    calc
      (sumDen H a) ^ k =
          (∏ p ∈ (sumDen H a).primeFactors, p ^ (sumDen H a).factorization p) ^ k := by
        rw [← Nat.prod_primeFactors_pow_factorization hdpos.ne']
      _ = ∏ p ∈ (sumDen H a).primeFactors,
          (p ^ (sumDen H a).factorization p) ^ k := (Finset.prod_pow _ _ _).symm
      _ ≤ ((2 * H) ^ s) ^ (sumDen H a).primeFactors.card :=
        Finset.prod_le_pow_card _ _ _ hpart
      _ ≤ ((2 * H) ^ s) ^ s :=
        Nat.pow_le_pow_right (by positivity) (Finset.card_le_card hdsupport)
      _ = (2 * H) ^ (s ^ 2) := by rw [← pow_mul, pow_two]
  have hqbound : ∀ a ∈ T, (H / Nat.gcd H a) ^ k ≤ H ^ (4 * s ^ 2) := by
    intro a ha
    by_cases hane : a = H
    · subst a
      simpa only [Nat.gcd_self, Nat.div_self hHpos, one_pow] using
        Nat.one_le_pow (4 * s ^ 2) H hHpos
    · have hq := div_gcd_le_sumDen_sq hHpos (hpositive a (hTA ha)) (Ne.symm hane)
      calc
        (H / Nat.gcd H a) ^ k ≤ ((sumDen H a) ^ 2) ^ k :=
          Nat.pow_le_pow_left hq k
        _ = ((sumDen H a) ^ k) ^ 2 := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
        _ ≤ ((2 * H) ^ (s ^ 2)) ^ 2 := Nat.pow_le_pow_left (hdenpow a ha hane) 2
        _ ≤ ((H ^ 2) ^ (s ^ 2)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left h2HH (s ^ 2)) 2
        _ = H ^ (4 * s ^ 2) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
  have hhbound : (H / T.gcd id) ^ k ≤ H ^ (4 * s ^ 3) := by
    calc
      (H / T.gcd id) ^ k ≤ (H ^ (4 * s ^ 2)) ^ T.card :=
        div_finset_gcd_pow_le_pow_card hHT hHpos hqbound
      _ = H ^ (4 * s ^ 3) := by
        rw [hTcard, ← pow_mul]
        congr 1
        ring
  have htransfer : H ≤ (H / T.gcd id) ^ (s ^ 2) :=
    primitive_height_gcd_transfer hpositive hsupport hprimitive hTA hHT hmax hcardS
      (by rw [hTcard])
  have hcontr : H ^ k ≤ H ^ (4 * s ^ 5) := by
    calc
      H ^ k ≤ ((H / T.gcd id) ^ (s ^ 2)) ^ k := Nat.pow_le_pow_left htransfer k
      _ = ((H / T.gcd id) ^ k) ^ (s ^ 2) := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm (s ^ 2) k]
      _ ≤ (H ^ (4 * s ^ 3)) ^ (s ^ 2) := Nat.pow_le_pow_left hhbound (s ^ 2)
      _ = H ^ (4 * s ^ 5) := by
        rw [← pow_mul]
        congr 1
        ring
  have hstrict : H ^ (4 * s ^ 5) < H ^ k :=
    Nat.pow_lt_pow_right (by omega) (by dsimp [k]; omega)
  exact (not_lt_of_ge hcontr) hstrict

/-- Positive restricted-sum sets have polynomially bounded cardinality in the
number of primes in a supporting set. -/
theorem positive_sum_clique_card_bound {A S : Finset ℕ}
    (hpositive : ∀ a ∈ A, 0 < a)
    (hsupport : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S)
    (hcardS : 2 ≤ S.card) : A.card ≤ 5 * S.card ^ 6 := by
  by_cases hne : A.Nonempty
  · obtain ⟨B, hBcard, hBpos, hBprimitive, hBsupport⟩ :=
      normalize_sum_clique hne hpositive hsupport
    rw [← hBcard]
    exact primitive_sum_clique_card_bound hBpos hBsupport hBprimitive hcardS
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- The ordered restricted-sum product is always nonzero, even when the set
contains zero: its off-diagonal condition excludes the pair `(0, 0)`. -/
theorem offDiag_sum_product_ne_zero (A : Finset ℕ) :
    (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro x hx
  obtain ⟨_, _, hab⟩ := Finset.mem_offDiag.mp hx
  intro hzero
  obtain ⟨ha, hb⟩ := Nat.add_eq_zero_iff.mp hzero
  exact hab (ha.trans hb.symm)

/-- A polynomial bound for the exact nonnegative-integer product in Erdős 126. -/
theorem card_le_sum_primeFactors_polynomial (A : Finset ℕ) :
    A.card ≤ 1 + 5 * ((∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card + 2) ^ 6 := by
  let P := ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)
  let S := P.primeFactors ∪ {2, 3}
  have hP0 : P ≠ 0 := offDiag_sum_product_ne_zero A
  have hpositive : ∀ a ∈ A.erase 0, 0 < a := by
    intro a ha
    exact Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
  have hsupport : ∀ a ∈ A.erase 0, ∀ b ∈ A.erase 0,
      a ≠ b → (a + b).primeFactors ⊆ S := by
    intro a ha b hb hab
    have hp : a + b ∣ P := Finset.dvd_prod_of_mem (s := A.offDiag) (a := (a, b))
      (fun x : ℕ × ℕ => x.1 + x.2)
      (Finset.mem_offDiag.mpr ⟨(Finset.mem_erase.mp ha).2,
        (Finset.mem_erase.mp hb).2, hab⟩)
    exact (Nat.primeFactors_mono hp hP0).trans Finset.subset_union_left
  have hcardS : 2 ≤ S.card := by
    have h := Finset.card_le_card (Finset.subset_union_right
      (s₁ := P.primeFactors) (s₂ := ({2, 3} : Finset ℕ)))
    simpa [S] using h
  have hcardSupper : S.card ≤ P.primeFactors.card + 2 := by
    have h := Finset.card_union_le P.primeFactors ({2, 3} : Finset ℕ)
    simpa [S] using h
  have hbound := positive_sum_clique_card_bound hpositive hsupport hcardS
  have hcardA : A.card ≤ (A.erase 0).card + 1 := by
    have h := Finset.pred_card_le_card_erase (s := A) (a := 0)
    omega
  have hpow := Nat.pow_le_pow_left hcardSupper 6
  change A.card ≤ 1 + 5 * (P.primeFactors.card + 2) ^ 6
  omega

end Erdos126Aux
