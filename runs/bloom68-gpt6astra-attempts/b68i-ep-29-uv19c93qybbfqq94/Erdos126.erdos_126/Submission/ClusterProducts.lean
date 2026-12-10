import FormalConjecturesUtil
import Submission.Cauchy

/-!
# Integral Cauchy certificates with a bounded common denominator

The lcm of positive integers at most `K`, with prime factors in `S`, is at most
`K ^ S.card`.  Clearing the full off-diagonal sums is sufficient here; using
reduced denominators is unnecessary for the weaker cluster exponent.
-/

namespace Erdos126Aux

open scoped BigOperators

/-- The prime-power maximum bound for a finite lcm. No primality assumption on
`S` is needed; only containment of all prime factors is used. -/
theorem lcm_le_pow_card_of_primeFactors_subset {ι : Type*}
    (D : Finset ι) (f : ι → ℕ) (S : Finset ℕ) {K : ℕ}
    (hK : 0 < K) (hf : ∀ i ∈ D, 0 < f i)
    (hbound : ∀ i ∈ D, f i ≤ K)
    (hsupport : ∀ i ∈ D, (f i).primeFactors ⊆ S) :
    D.lcm f ≤ K ^ S.card := by
  classical
  by_cases hD : D.Nonempty
  · let L := D.lcm f
    have hL : L ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun i hi => (hf i hi).ne')
    have hmax (p : ℕ) : ∃ i ∈ D, L.factorization p = (f i).factorization p := by
      change ∃ i ∈ D, (D.lcm f).factorization p = (f i).factorization p
      rw [Finset.factorization_lcm (fun i hi => (hf i hi).ne')]
      exact D.exists_mem_eq_sup hD _
    have hsL : L.primeFactors ⊆ S := by
      intro p hp
      obtain ⟨i, hi, heq⟩ := hmax p
      apply hsupport i hi
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp ⊢
      rwa [← heq]
    have hpart : ∀ p ∈ L.primeFactors, p ^ L.factorization p ≤ K := by
      intro p _
      obtain ⟨i, hi, heq⟩ := hmax p
      rw [heq]
      exact (Nat.ordProj_le p (hf i hi).ne').trans (hbound i hi)
    calc
      L = ∏ p ∈ L.primeFactors, p ^ L.factorization p :=
        Nat.prod_primeFactors_pow_factorization hL
      _ ≤ K ^ L.primeFactors.card := Finset.prod_le_pow_card _ _ _ hpart
      _ ≤ K ^ S.card := Nat.pow_le_pow_right hK (Finset.card_le_card hsL)
  · have hD0 : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
    simp only [hD0, Finset.lcm_empty]
    exact Nat.one_le_pow _ _ hK

/-- The number of increasing-index unordered pairs. -/
def clusterPairCount (r : ℕ) : ℕ := ∑ i : Fin r, ∑ _j ∈ Finset.Ioi i, 1

theorem clusterPairCount_succ (r : ℕ) :
    clusterPairCount (r + 1) = r + clusterPairCount r := by
  unfold clusterPairCount
  rw [Fin.sum_univ_succ, Fin.sum_Ioi_zero]
  simp_rw [Fin.sum_Ioi_succ]
  simp only [Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

theorem two_mul_clusterPairCount (r : ℕ) :
    2 * clusterPairCount r = r * (r - 1) := by
  induction r with
  | zero => simp [clusterPairCount]
  | succ r ih =>
    rw [clusterPairCount_succ]
    by_cases hr : r = 0
    · subst r
      simp [clusterPairCount]
    · have hsub : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
      simp only [Nat.add_sub_cancel]
      nlinarith

/-- Natural-number Vandermonde product for an increasing sequence. -/
def natPairDiffProd {r : ℕ} (x : Fin r → ℕ) : ℕ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i)

theorem natPairDiffProd_pos {r : ℕ} {x : Fin r → ℕ} (hmono : StrictMono x) :
    0 < natPairDiffProd x := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  exact Nat.sub_pos_of_lt (hmono (Finset.mem_Ioi.mp hj))

theorem natPairSumProd_pos {r : ℕ} {x : Fin r → ℕ} (hpos : ∀ i, 0 < x i) :
    0 < pairSumProd x := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  exact Nat.add_pos_left (hpos i) _

theorem rat_pairSumProd_natCast {r : ℕ} (x : Fin r → ℕ) :
    pairSumProd (fun i => (x i : ℚ)) = ((pairSumProd x : ℕ) : ℚ) := by
  simp [pairSumProd]

theorem rat_pairDiffProd_natCast {r : ℕ} {x : Fin r → ℕ} (hmono : StrictMono x) :
    pairDiffProd (fun i => (x i : ℚ)) = (natPairDiffProd x : ℚ) := by
  simp only [pairDiffProd, natPairDiffProd, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j hj
  rw [Nat.cast_sub (hmono (Finset.mem_Ioi.mp hj)).le]

theorem natPairSumProd_factorization {r : ℕ} {x : Fin r → ℕ}
    (hpos : ∀ i, 0 < x i) (p : ℕ) :
    (pairSumProd x).factorization p =
      ∑ i, ∑ j ∈ Finset.Ioi i, (x i + x j).factorization p := by
  unfold pairSumProd
  rw [Nat.factorization_prod_apply (fun i _ =>
    Finset.prod_ne_zero_iff.mpr (fun j _ => (Nat.add_pos_left (hpos i) _).ne'))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.factorization_prod_apply (fun j _ => (Nat.add_pos_left (hpos i) _).ne')]

theorem natPairDiffProd_factorization {r : ℕ} {x : Fin r → ℕ}
    (hmono : StrictMono x) (p : ℕ) :
    (natPairDiffProd x).factorization p =
      ∑ i, ∑ j ∈ Finset.Ioi i, (x j - x i).factorization p := by
  unfold natPairDiffProd
  rw [Nat.factorization_prod_apply (fun i _ => Finset.prod_ne_zero_iff.mpr
    (fun j hj => (Nat.sub_pos_of_lt (hmono (Finset.mem_Ioi.mp hj))).ne'))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.factorization_prod_apply
    (fun j hj => (Nat.sub_pos_of_lt (hmono (Finset.mem_Ioi.mp hj))).ne')]

/-- An entirely natural-number form of the integral Cauchy certificate.
It suffices that `L` be divisible by the off-diagonal pair sums. -/
theorem exists_nat_cauchy_certificate {r : ℕ} (x : Fin r → ℕ)
    (hmono : StrictMono x) (hpos : ∀ i, 0 < x i) (hr : 2 ≤ r)
    (L : ℕ) (hL : 0 < L)
    (hclears : ∀ i j, i ≠ j → x i + x j ∣ L) :
    ∃ Z : ℕ, 0 < Z ∧ Z < L ^ r ∧
      Z * pairSumProd x ^ 2 = L ^ r * natPairDiffProd x ^ 2 := by
  let y : Fin r → ℚ := fun i => x i
  have hymono : StrictMono y := by
    intro i j hij
    dsimp [y]
    exact_mod_cast hmono hij
  have hypos : ∀ i, 0 < y i := by
    intro i
    dsimp [y]
    exact_mod_cast hpos i
  have hint : ∀ i j, ∃ z : ℤ, (z : ℚ) = (L : ℚ) * cauchyMatrix y i j := by
    intro i j
    by_cases hij : i = j
    · subst j
      refine ⟨L, ?_⟩
      dsimp [cauchyMatrix, y]
      have hi : (0 : ℚ) < x i := by exact_mod_cast hpos i
      rw [← two_mul, div_self (by positivity : 2 * (x i : ℚ) ≠ 0), mul_one]
      rfl
    · obtain ⟨c, hc⟩ := hclears i j hij
      refine ⟨(c * (2 * x i) : ℕ), ?_⟩
      dsimp [cauchyMatrix, y]
      rw [hc]
      push_cast
      have hs : (x i : ℚ) + x j ≠ 0 := by
        have hi : (0 : ℚ) < x i := by exact_mod_cast hpos i
        positivity
      field_simp
  obtain ⟨Z, hZ, hZlt, _, hidentity⟩ :=
    exists_nat_scaled_cauchyMatrix_det y hymono hypos hr L hL hint
  refine ⟨Z, hZ, hZlt, ?_⟩
  change (Z : ℚ) * pairSumProd (fun i => (x i : ℚ)) ^ 2 =
    (L : ℚ) ^ r * pairDiffProd (fun i => (x i : ℚ)) ^ 2 at hidentity
  rw [rat_pairSumProd_natCast, rat_pairDiffProd_natCast hmono] at hidentity
  exact_mod_cast hidentity

end Erdos126Aux
