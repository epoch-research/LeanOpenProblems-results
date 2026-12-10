import FormalConjecturesUtil

/-! # Bounding a cluster by comparing the products of sums and distances -/

namespace E126

open Finset

/-- A gain of `E` at `p` in every pair of valuations yields a factor of
`(p ^ E) ^ T.card`. Since the product of the `u`s is at most the product of
the `v`s, this factor must be paid for by the losses at primes in `S`. -/
private theorem valuation_product_bound {ι : Type*} {T : Finset ι} {u v : ι → ℕ}
    {S : Finset ℕ} {p E : ℕ} {loss : ℕ → ℕ}
    (hu : ∀ i ∈ T, 0 < u i) (huv : ∀ i ∈ T, u i ≤ v i)
    (hpr : ∀ q ∈ S, Nat.Prime q) (hp : p ∈ S)
    (hS : ∀ i ∈ T, (v i).primeFactors ⊆ S)
    (hen : ∀ q ∈ S, (∑ i ∈ T, (v i).factorization q) ≤
      (∑ i ∈ T, (u i).factorization q) + loss q)
    (hclose : ∀ i ∈ T, (v i).factorization p + E ≤ (u i).factorization p) :
    (p ^ E) ^ T.card ≤ ∏ q ∈ S, q ^ loss q := by
  let R := ∏ q ∈ S, q ^ loss q
  have hR : R ≠ 0 := prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hpr q hq).ne_zero
  have hU : 0 < T.prod u := prod_pos hu
  have hUV : T.prod u ≤ T.prod v := prod_le_prod' huv
  have hV := hU.trans_le hUV
  have hu₀ (i) (hi : i ∈ T) := (hu i hi).ne'
  have hv₀ (i) (hi : i ∈ T) := ((hu i hi).trans_le (huv i hi)).ne'
  have hK : p ^ (T.card * E) ≠ 0 := pow_ne_zero _ (hpr p hp).ne_zero
  have hdvd : T.prod v * p ^ (T.card * E) ∣ T.prod u * R := by
    apply (Nat.factorization_le_iff_dvd (mul_ne_zero hV.ne' hK) (mul_ne_zero hU.ne' hR)).mp
    intro q
    simp only [Nat.factorization_mul hV.ne' hK, Nat.factorization_mul hU.ne' hR,
      Finsupp.add_apply, (hpr p hp).factorization_pow, Nat.factorization_prod_apply hv₀,
      Nat.factorization_prod_apply hu₀]
    by_cases hqp : q = p
    · subst q
      rw [Finsupp.single_eq_same]
      refine le_trans ?_ (Nat.le_add_right ..)
      simpa only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul] using sum_le_sum hclose
    · rw [Finsupp.single_eq_of_ne hqp, add_zero]
      by_cases hq : q ∈ S
      · have hl : loss q ≤ R.factorization q :=
          ((hpr q hq).pow_dvd_iff_le_factorization hR).mp (dvd_prod_of_mem (fun r => r ^ loss r) hq)
        exact (hen q hq).trans (Nat.add_le_add_left hl _)
      · have hz (i) (hi : i ∈ T) : (v i).factorization q = 0 :=
          Finsupp.notMem_support_iff.mp fun h => hq (hS i hi h)
        rw [sum_eq_zero hz]
        exact Nat.zero_le _
  rw [← pow_mul']
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hUV).trans
    (Nat.le_of_dvd (mul_pos hU (Nat.pos_of_ne_zero hR)) hdvd)) hU

/-- The valuation gain on every off-diagonal pair bounds the size of a cluster. -/
theorem cluster_card {B S : Finset ℕ} {p E H : ℕ} (hpr : ∀ q ∈ S, Nat.Prime q) (hp : p ∈ S)
    (hH : 16 ≤ H) (hsize : H ≤ (p^E)^(4*S.card))
    (hS : ∀ z ∈ B.offDiag, (z.1+z.2).primeFactors ⊆ S)
    (hen : ∀ q ∈ S, (∑ z ∈ B.offDiag, (z.1+z.2).factorization q) ≤
      (∑ z ∈ B.offDiag, (Nat.dist z.1 z.2).factorization q) + B.card * Nat.log q (2*H))
    (hclose : ∀ z ∈ B.offDiag, (z.1+z.2).factorization p + E ≤ (Nat.dist z.1 z.2).factorization p) :
    B.card ≤ 1 + 8*S.card^2 := by
  by_cases hm : B.card = 0
  · simp [hm]
  have hprod : (p ^ E) ^ B.offDiag.card ≤ ∏ q ∈ S, q ^ (B.card * Nat.log q (2 * H)) :=
    valuation_product_bound (T := B.offDiag) (u := fun z => Nat.dist z.1 z.2)
      (v := fun z => z.1 + z.2) (fun _ hz => Nat.dist_pos_of_ne (mem_offDiag.mp hz).2.2)
      (fun _ _ => add_le_add (Nat.sub_le ..) (Nat.sub_le ..)) hpr hp hS hen hclose
  -- There are m(m-1) ordered pairs, whereas each prime costs only m copies of 2H.
  have hroot : (p ^ E) ^ (B.card - 1) ≤ (2 * H) ^ S.card := by
    apply (Nat.pow_le_pow_iff_left hm).mp
    calc
      ((p ^ E) ^ (B.card - 1)) ^ B.card = (p ^ E) ^ B.offDiag.card := by
        rw [offDiag_card, ← Nat.mul_sub_one, pow_mul']
      _ ≤ ∏ q ∈ S, q ^ (B.card * Nat.log q (2 * H)) := hprod
      _ ≤ ((2 * H) ^ B.card) ^ S.card := prod_le_pow_card S _ _ fun q _ => by
        rw [pow_mul']
        exact Nat.pow_le_pow_left (Nat.pow_log_le_self q (by omega)) _
      _ = ((2 * H) ^ S.card) ^ B.card := pow_right_comm ..
  have h2H : 2 * H ≤ H ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right H (by omega)
  have hbound : H ^ (B.card - 1) ≤ H ^ (8 * S.card ^ 2) := calc
    H ^ (B.card - 1) ≤ ((p ^ E) ^ (4 * S.card)) ^ (B.card - 1) := Nat.pow_le_pow_left hsize _
    _ = ((p ^ E) ^ (B.card - 1)) ^ (4 * S.card) := pow_right_comm ..
    _ ≤ ((2 * H) ^ S.card) ^ (4 * S.card) := Nat.pow_le_pow_left hroot _
    _ ≤ ((H ^ 2) ^ S.card) ^ (4 * S.card) := Nat.pow_le_pow_left (Nat.pow_le_pow_left h2H _) _
    _ = H ^ (8 * S.card ^ 2) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have := (Nat.pow_le_pow_iff_right (by omega : 1 < H)).mp hbound
  omega

end E126
