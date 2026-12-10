import FormalConjecturesUtil

/-! # A bound for a congruent tail in Erdős problem 126 -/

namespace Erdos126

open Finset

/-- The distance gains at least `h` powers of `p` over the sum. -/
private theorem tail_pair_gain {x p h b c : ℕ} (hp : p.Prime) (hx : 0 < x) (hh : 0 < h)
    (hne : b ≠ c) (hb : p ^ ((2*x).factorization p + h) ∣ x+b)
    (hc : p ^ ((2*x).factorization p + h) ∣ x+c) :
    (b+c).factorization p + h ≤ (Nat.dist b c).factorization p := by
  let d := (2*x).factorization p
  have hsum : p ^ (d+h) ∣ 2*x + (b+c) := by
    rw [show 2*x + (b+c) = (x+b) + (x+c) by omega]
    exact dvd_add hb hc
  have hupper : (b+c).factorization p ≤ d := by
    by_contra! hlt
    have h₁ : p ^ (d+1) ∣ b+c :=
      (hp.pow_dvd_iff_le_factorization (by omega)).2 (by omega)
    have h₂ : p ^ (d+1) ∣ 2*x + (b+c) := (pow_dvd_pow p (by omega : d+1 ≤ d+h)).trans hsum
    exact Nat.pow_succ_factorization_not_dvd (by omega : 2*x ≠ 0) hp
      ((Nat.dvd_add_iff_left h₁).2 h₂)
  have hlower : d+h ≤ (Nat.dist b c).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne').1
    rw [← Nat.dist_add_add_left x b c, Nat.dist]
    exact dvd_add (Nat.dvd_sub hb hc) (Nat.dvd_sub hc hb)
  exact (Nat.add_le_add_right hupper h).trans hlower

/-- A product over `S` recovers `n` when it includes all its prime factors. -/
private theorem tail_factor_prod_eq {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hs : n.primeFactors ⊆ S) : (∏ q ∈ S, q ^ n.factorization q) = n := by
  calc
    _ = n.factorization.prod (· ^ ·) :=
      (n.factorization.prod_of_support_subset hs (· ^ ·) (by simp)).symm
    _ = n := Nat.prod_factorization_pow_eq_self hn

/-- Without the support assumption the same product divides `n`. -/
private theorem tail_factor_prod_le (S : Finset ℕ) {n : ℕ} (hn : 0 < n) :
    (∏ q ∈ S, q ^ n.factorization q) ≤ n := by
  apply Nat.le_of_dvd hn
  calc
    _ ∣ ∏ q ∈ S ∪ n.primeFactors, q ^ n.factorization q :=
      prod_dvd_prod_of_subset _ _ _ subset_union_left
    _ = n := tail_factor_prod_eq hn.ne' subset_union_right

/-- Collect the prime powers for each pair rather than for each prime. -/
private theorem tail_exchange {ι : Type*} (T : Finset ι) (S : Finset ℕ) (f : ι → ℕ) :
    (∏ q ∈ S, q ^ (∑ i ∈ T, (f i).factorization q)) =
      ∏ i ∈ T, ∏ q ∈ S, q ^ (f i).factorization q := by
  simp_rw [← prod_pow_eq_pow_sum]
  exact prod_comm

/-- A set confined to the given congruence class has cardinality at most `1 + 4 * S.card^2`. -/
theorem tail_bound (B S : Finset ℕ) (x p h H : ℕ) (hp : p.Prime) (hpS : p ∈ S) (hx : 0 < x)
    (hh : 0 < h) (hB : ∀ b ∈ B, 0 < b)
    (hS : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (b+c).primeFactors ⊆ S)
    (hlocal : ∀ q ∈ S, (∑ bc ∈ B.offDiag, (bc.1+bc.2).factorization q) ≤
      (∑ bc ∈ B.offDiag, (Nat.dist bc.1 bc.2).factorization q) + B.card * Nat.log q H)
    (hSprime : ∀ q ∈ S, Nat.Prime q) (hH : 0 < H) (hpow : H ≤ p ^ (4*S.card*h))
    (hcong : ∀ b ∈ B, p ^ ((2*x).factorization p + h) ∣ x+b) :
    B.card ≤ 1 + 4 * S.card^2 := by
  by_cases hk : B.card = 0
  · simp [hk]
  let a (q : ℕ) := ∑ bc ∈ B.offDiag, (bc.1+bc.2).factorization q
  let d (q : ℕ) := ∑ bc ∈ B.offDiag, (Nat.dist bc.1 bc.2).factorization q
  -- Compare the two products before using the exceptional gain at `p`.
  have hcompare : (∏ q ∈ S, q ^ d q) ≤ ∏ q ∈ S, q ^ a q := by
    dsimp only [a, d]
    rw [tail_exchange B.offDiag S (fun bc => Nat.dist bc.1 bc.2),
      tail_exchange B.offDiag S (fun bc => bc.1 + bc.2)]
    apply prod_le_prod'
    intro bc hbc
    obtain ⟨hb, hc, hne⟩ := mem_offDiag.mp hbc
    calc
      _ ≤ Nat.dist bc.1 bc.2 := tail_factor_prod_le S (Nat.dist_pos_of_ne hne)
      _ ≤ bc.1 + bc.2 := Nat.add_le_add (Nat.sub_le ..) (Nat.sub_le ..)
      _ = _ := (tail_factor_prod_eq (by have := hB _ hb; omega) (hS _ hb _ hc hne)).symm
  have hpair (bc : ℕ × ℕ) (hbc : bc ∈ B.offDiag) :
      (bc.1+bc.2).factorization p + h ≤ (Nat.dist bc.1 bc.2).factorization p := by
    obtain ⟨hb, hc, hne⟩ := mem_offDiag.mp hbc
    exact tail_pair_gain hp hx hh hne (hcong _ hb) (hcong _ hc)
  have hgain : a p + B.offDiag.card * h ≤ d p := by
    simpa only [a, d, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] using sum_le_sum hpair
  have hprime (q : ℕ) (hq : q ∈ S) :
      q ^ a q * (if q = p then q ^ (B.offDiag.card * h) else 1) ≤ q ^ d q * H ^ B.card := by
    by_cases he : q = p
    · subst q
      rw [if_pos rfl, ← pow_add]
      exact (Nat.pow_le_pow_right hp.pos hgain).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hH))
    · rw [if_neg he, mul_one]
      calc
        q ^ a q ≤ q ^ (d q + B.card * Nat.log q H) :=
          Nat.pow_le_pow_right (hSprime q hq).pos (hlocal q hq)
        _ = q ^ d q * (q ^ Nat.log q H) ^ B.card := by rw [pow_add, mul_comm B.card, pow_mul]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self q hH.ne') _)
  have hall := prod_le_prod' hprime
  simp only [prod_mul_distrib, prod_ite_eq', if_pos hpS, prod_const] at hall
  have hpos : 0 < ∏ q ∈ S, q ^ a q := prod_pos fun q hq => Nat.pow_pos (hSprime q hq).pos
  have hmajor : p ^ (B.offDiag.card * h) ≤ ((p ^ (4*S.card*h)) ^ B.card) ^ S.card :=
    (Nat.le_of_mul_le_mul_left (hall.trans (Nat.mul_le_mul_right _ hcompare)) hpos).trans
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hpow _) _)
  rw [← pow_mul, ← pow_mul] at hmajor
  have hexp := (Nat.pow_le_pow_iff_right hp.one_lt).1 hmajor
  have hcancel : (B.card*h) * (B.card-1) ≤ (B.card*h) * (4*S.card^2) := by
    simpa only [offDiag_card, ← Nat.mul_sub_one, pow_two, mul_assoc, mul_left_comm, mul_comm]
      using hexp
  have := Nat.le_of_mul_le_mul_left hcancel (Nat.mul_pos (Nat.pos_of_ne_zero hk) hh)
  omega

end Erdos126
