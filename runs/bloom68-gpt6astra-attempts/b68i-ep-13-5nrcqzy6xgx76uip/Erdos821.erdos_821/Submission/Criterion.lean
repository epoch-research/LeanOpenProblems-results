import Submission.Smooth

open Erdos821Finite Erdos821Smooth

namespace Erdos821Criterion

/-- Every k-subset of odd primes has totient at least 2^k. -/
theorem two_pow_le_of_mem_totientValues (P : Finset ℕ) (k : ℕ)
    (hodd : ∀ p ∈ P, 3 ≤ p) {n : ℕ} (hn : n ∈ totientValues P k) :
    2 ^ k ≤ n := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
  rw [← hcard]
  exact Finset.pow_card_le_prod S (fun p => p - 1) 2
    (fun p hp => by have := hodd p (hsub hp); omega)

/-- A finite certificate involving only primes, smooth predecessors, and a binomial
inequality. No inverse-totient multiplicity occurs in its hypotheses. -/
def SmoothCertificate (ε : ℝ) (B : ℕ) : Prop :=
  ∃ (P Q : Finset ℕ) (k X : ℕ),
    (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ X) ∧
    B ≤ k ∧ k ≤ P.card ∧
    (∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ∈ Q) ∧
    (((k * Nat.log 2 X + 1) ^ Q.card : ℕ) : ℝ) *
      (((X : ℝ) ^ k) ^ (1 - ε)) < (P.card.choose k : ℝ)

theorem witness_of_certificate (ε : ℝ) (B : ℕ) (hε : ε ≤ 1)
    (h : SmoothCertificate ε B) :
    ∃ n : ℕ, B < n ∧ (n : ℝ) ^ (1 - ε) < (gLocal n : ℝ) := by
  obtain ⟨P, Q, k, X, hP, hBk, hk, hsmooth, hnum⟩ := h
  obtain ⟨n, hn, hpos, hbound, hcount⟩ :=
    exists_large_inverse_totient_smooth P Q k X (fun p hp => (hP p hp).1)
      (fun p hp => (hP p hp).2.2) hk hsmooth
  have hnlarge : B < n := by
    have h2 := two_pow_le_of_mem_totientValues P k (fun p hp => (hP p hp).2.1) hn
    exact lt_of_le_of_lt hBk (lt_of_lt_of_le Nat.lt_two_pow_self h2)
  refine ⟨n, hnlarge, ?_⟩
  have hDpos : (0 : ℝ) < (((k * Nat.log 2 X + 1) ^ Q.card : ℕ) : ℝ) := by
    exact_mod_cast (pow_pos (Nat.succ_pos (k * Nat.log 2 X)) Q.card)
  have hcountR : (P.card.choose k : ℝ) ≤
      (((k * Nat.log 2 X + 1) ^ Q.card : ℕ) : ℝ) * (gLocal n : ℝ) := by
    exact_mod_cast hcount
  have hpow : (n : ℝ) ^ (1 - ε) ≤ ((X : ℝ) ^ k) ^ (1 - ε) := by
    apply Real.rpow_le_rpow (Nat.cast_nonneg n)
    · exact_mod_cast hbound
    · linarith
  have hstrict : ((X : ℝ) ^ k) ^ (1 - ε) < (gLocal n : ℝ) := by
    nlinarith
  exact hpow.trans_lt hstrict

/-- Certificates at unbounded k imply infinitely many required totient values. -/
theorem infinite_of_certificates (ε : ℝ) (hε : ε ≤ 1)
    (h : ∀ B : ℕ, SmoothCertificate ε B) :
    {n : ℕ | (gLocal n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n, hn, hgn⟩ := witness_of_certificate ε B hε (h B)
  exact ⟨n, hgn, hn⟩

/-- For an odd prime p, p and 2p are distinct preimages of p-1. -/
theorem two_le_gLocal_prime_pred (p : ℕ) (hp : Nat.Prime p) (hodd : p ≠ 2) :
    2 ≤ gLocal (p - 1) := by
  have hp0 : 0 < p := hp.pos
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hodd.symm
  have hφp : Nat.totient p = p - 1 := Nat.totient_prime hp
  have hφ2p : Nat.totient (2 * p) = p - 1 := by
    rw [Nat.totient_mul hcop, hφp]
    norm_num
  have hsub : (↑({p, 2 * p} : Finset ℕ) : Set ℕ) ⊆
      {m : ℕ | Nat.totient m = p - 1} := by
    intro m hm
    simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl
    · exact hφp
    · exact hφ2p
  have hc := Set.ncard_le_ncard hsub (fiber_finite (p - 1))
  have hne : p ≠ 2 * p := by omega
  simpa only [Set.ncard_coe_finset, Finset.card_pair hne, gLocal] using hc

/-- The range ε ≥ 1 of the original statement follows just from infinitely many primes. -/
theorem infinite_of_one_le (ε : ℝ) (hε : 1 ≤ ε) :
    {n : ℕ | (gLocal n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 3)
  have hp3 : 3 ≤ p := by omega
  have hg := two_le_gLocal_prime_pred p hp (by omega)
  refine ⟨p - 1, ?_, by omega⟩
  change ((p - 1 : ℕ) : ℝ) ^ (1 - ε) < (gLocal (p - 1) : ℝ)
  have hp1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ p - 1 by omega)
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith : 1 - ε ≤ 0)
  have hgR : (2 : ℝ) ≤ (gLocal (p - 1) : ℝ) := by exact_mod_cast hg
  linarith

/-- A purely finite smooth-prime certificate hypothesis suffices for the full conjecture. -/
theorem conjecture_of_certificates
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ B : ℕ, SmoothCertificate ε B) :
    ∀ ε > (0 : ℝ), {n : ℕ | (gLocal n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  intro ε hε
  by_cases he : ε ≤ 1
  · exact infinite_of_certificates ε he (h ε hε he)
  · exact infinite_of_one_le ε (le_of_lt (lt_of_not_ge he))


end Erdos821Criterion
