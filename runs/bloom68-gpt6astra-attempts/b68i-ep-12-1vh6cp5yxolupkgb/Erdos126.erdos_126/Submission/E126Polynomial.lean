import Submission.E126PrimeResidues
import Submission.E126ThresholdFibers
import Submission.E126Compression
import Submission.E126HeightAnnulus
import Submission.E126FinalBridge

/-!
A polynomial cardinality bound for positive integral pair-sum cliques, and its
consequence for the number of distinct prime factors in the original problem.
The coarse numerical constant is immaterial to the asymptotic conclusion.
-/
namespace E126Architecture
open Finset

/-- The arithmetic threshold certificate and the height annulus together give
a uniform polynomial bound, independent of the sizes of the supporting primes. -/
theorem positive_clique_polynomial {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℕ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (S : Finset ℕ) (hk : 1 ≤ S.card) (hprime : ∀ p ∈ S, p.Prime)
    (hsupport : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S) :
    Fintype.card I ≤ 30000000000 * (S.card + 1)^7 := by
  classical
  by_cases hn : 8 * S.card ≤ Fintype.card I
  · obtain ⟨B, h, hh, hcard, hmass, hupper⟩ :=
      exists_balanced_height_annulus a ha hinj S hk hn hsupport
    let b : B → ℕ := fun i ↦ a i
    have hbpos : ∀ i, 0 < b i := fun i ↦ ha i
    have hbinj : Function.Injective b := by
      intro i j he
      exact Subtype.ext (hinj he)
    have hbS : ∀ i j : B, i ≠ j → (b i + b j).primeFactors ⊆ S := by
      intro i j hij
      exact hsupport i j (fun he ↦ hij (Subtype.ext he))
    let T := natPrimeThresholdData b hbpos hbinj S hprime hbS
    let C := T.boundedCertificate
    let K : ℕ := 100 * (S.card + 1)
    have hK : 0 < K := by dsimp [K]; positivity
    have hcardS : Fintype.card S = S.card := Fintype.card_coe S
    have hk' : 0 < Fintype.card S := by rw [hcardS]; omega
    have hupper' : ∀ i j : B, natPairF (b i) (b j) ≤ (K : ℝ) * h := by
      intro i j
      exact hupper i i.property j j.property
    have hdiag : ∀ i, C.family.Z i i ≤ (Fintype.card S : ℝ) * K * h := by
      intro i
      have hc := C.diag_bound ((K : ℝ) * h) (by positivity) hupper' i
      simpa only [mul_assoc] using hc
    have hmass' : (Fintype.card B : ℝ)^2 * h / 12 ≤
        (∑ i : B, ∑ j : B, natPairF (b i) (b j)) / 2 := by
      simpa only [Fintype.card_coe, b, ← Finset.sum_coe_sort B] using hmass
    have hB := C.toArithmeticCertificate.annulus_bound K h hK hk' hh hdiag hmass'
    have hB' : (B.card : ℝ) ≤
        13824000000 * ((S.card : ℝ) + 1)^3 * (S.card : ℝ)^4 := by
      have hbclean : (B.card : ℝ) ≤ 13824 * (100 * ((S.card : ℝ) + 1))^3 * (S.card : ℝ)^4 := by
        simpa [K, hcardS] using hB
      convert hbclean using 1
      ring
    have hkpow : (S.card : ℝ)^4 ≤ ((S.card : ℝ) + 1)^4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hB'' : (B.card : ℝ) ≤ 13824000000 * ((S.card : ℝ) + 1)^7 := by
      calc
        (B.card : ℝ) ≤ 13824000000 * ((S.card : ℝ) + 1)^3 * (S.card : ℝ)^4 := hB'
        _ ≤ 13824000000 * ((S.card : ℝ) + 1)^3 * ((S.card : ℝ) + 1)^4 :=
          mul_le_mul_of_nonneg_left hkpow (by positivity)
        _ = _ := by ring
    have hcardR : (3 : ℝ) * Fintype.card I ≤ 4 * B.card := by exact_mod_cast hcard
    have hfinal : (Fintype.card I : ℝ) ≤ 30000000000 * ((S.card : ℝ) + 1)^7 := by
      nlinarith [show (0 : ℝ) ≤ ((S.card : ℝ) + 1)^7 by positivity]
    exact_mod_cast hfinal
  · have hsmall : Fintype.card I ≤ 8 * S.card := Nat.le_of_lt (Nat.lt_of_not_ge hn)
    have hp : S.card + 1 ≤ (S.card + 1)^7 := Nat.le_self_pow (by decide) _
    calc
      Fintype.card I ≤ 8 * S.card := hsmall
      _ ≤ 30000000000 * (S.card + 1)^7 := by omega

/-- The original off-diagonal product supplies one prime support set for every
positive subclique; deleting zero loses at most one vertex. -/
theorem polynomial_count_bound (A : Finset ℕ) :
    A.card ≤ 30000000001 * (Erdos126Investigation.countPrimes A + 1)^7 := by
  classical
  let S := (Erdos126Investigation.pairProd A).primeFactors
  have hScard : S.card = Erdos126Investigation.countPrimes A := rfl
  by_cases hk : S.card = 0
  · have hbase := Erdos126Baseline.card_le_two_pow_countPrimes_add_one A
    change A.card ≤ 2 ^ Erdos126Investigation.countPrimes A + 1 at hbase
    rw [← hScard, hk] at hbase ⊢
    norm_num at hbase ⊢
    omega
  · have hkpos : 1 ≤ S.card := by omega
    let B := A.erase 0
    have hpos : ∀ i : B, 0 < (i : ℕ) := by
      intro i
      have := (Finset.mem_erase.mp i.property).1
      omega
    have hsupport : ∀ i j : B, i ≠ j → ((i : ℕ) + (j : ℕ)).primeFactors ⊆ S := by
      intro i j hij p hp
      apply (Erdos126Investigation.mem_primeSupport_iff A p).mpr
      refine ⟨((i : ℕ), (j : ℕ)), ?_, hp⟩
      exact Finset.mem_offDiag.mpr
        ⟨Finset.mem_of_mem_erase i.property, Finset.mem_of_mem_erase j.property,
          fun he ↦ hij (Subtype.ext he)⟩
    have hB := positive_clique_polynomial (fun i : B ↦ (i : ℕ)) hpos
      Subtype.val_injective S hkpos (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hsupport
    have hB' : B.card ≤ 30000000000 * (S.card + 1)^7 := by simpa using hB
    have herase : A.card ≤ B.card + 1 := by
      dsimp [B]
      by_cases hzero : 0 ∈ A
      · rw [Finset.card_erase_of_mem hzero]
        have := Finset.card_pos.mpr ⟨0, hzero⟩
        omega
      · simp [Finset.erase_eq_of_notMem hzero]
    have hpow : 1 ≤ (S.card + 1)^7 := Nat.one_le_pow _ _ (by omega)
    rw [← hScard]
    nlinarith

/-- The resulting bound proves the specified asymptotic statement. -/
theorem ratio_tendsto_of_maximal {f : ℕ → ℕ}
    (hf : Erdos126Investigation.IsMaximal f) :
    Filter.Tendsto (fun n ↦ (f n : ℝ) / Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
  ratio_of_nat_polynomial_count 30000000001 7 (by decide) polynomial_count_bound hf

end E126Architecture
