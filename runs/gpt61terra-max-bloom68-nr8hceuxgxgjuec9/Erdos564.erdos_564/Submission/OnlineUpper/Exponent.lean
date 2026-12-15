import Submission.OnlineUpper.Complete

/-!
# Restricting possible exponents in Erdős 564

The vertex-online upper bound implies that any constant satisfying the
conjecture's eventual inequality is at most 2. This does not exclude positive
constants below 2 and does not settle the conjecture.
-/
namespace Erdos564Research.VertexOnlineComplete

/-- An elementary logarithmic estimate with an arbitrary linear slope. -/
theorem clog_estimate (n k : ℕ) (hnpos : 1 ≤ n) (hk : 0 < k) :
    Nat.clog 2 ((2*n-3)+1) ≤ n/k + 2*k := by
  apply Nat.clog_le_of_le_pow
  have hn := Nat.lt_mul_div_succ n hk
  have hq : n/k + 1 ≤ 2^(n/k) := Nat.succ_le_iff.mpr (Nat.lt_two_pow_self)
  have hp : 2*k ≤ 2^(2*k) := (Nat.lt_two_pow_self).le
  have h1 : 2*n ≤ (2*k) * (n/k+1) := by nlinarith
  have h2 : (2*k)*(n/k+1) ≤ 2^(2*k)*2^(n/k) := Nat.mul_le_mul hp hq
  calc
    (2*n-3)+1 ≤ 2*n := by omega
    _ ≤ (2*k)*(n/k+1) := h1
    _ ≤ 2^(2*k)*2^(n/k) := h2
    _ = 2^(n/k + 2*k) := by rw [pow_add]; ring

#print axioms clog_estimate
end Erdos564Research.VertexOnlineComplete

namespace Erdos564Research.VertexOnlineComplete
open Filter

/-- The vertex-online bound with a variable explicit exponent, cast to `ℝ`. -/
theorem upper_real_k (n k : ℕ) (hn : 2 ≤ n) (hk : 0 < k) :
    (Combinatorics.hypergraphRamsey 3 (n+1) : ℝ) ≤
      (2 : ℝ)^((2:ℝ)^(2*(n:ℝ) + (n:ℝ)/(k:ℝ) + 2*k)) := by
  let t : ℕ := (2*n-3) + Nat.clog 2 ((2*n-3)+1)
  have hnat : Combinatorics.hypergraphRamsey 3 (n+1) ≤ 2^(2^t) := by
    exact vertex_online_double_upper hn
  have hcast : (Combinatorics.hypergraphRamsey 3 (n+1):ℝ) ≤
      (2:ℝ)^((2:ℝ)^(t:ℝ)) := by
    calc
      (Combinatorics.hypergraphRamsey 3 (n+1):ℝ) ≤ ((2^(2^t):ℕ):ℝ) := by exact_mod_cast hnat
      _ = (2:ℝ)^((2^t:ℕ):ℝ) := by rw [Real.rpow_natCast]; norm_cast
      _ = (2:ℝ)^((2:ℝ)^(t:ℝ)) := by congr 1; rw [Real.rpow_natCast]; norm_cast
  have hclog := clog_estimate n k (by omega) hk
  have hdiv : ((n/k:ℕ):ℝ) ≤ (n:ℝ)/(k:ℝ) := Nat.cast_div_le
  have hsub : ((2*n-3:ℕ):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (Nat.sub_le (2*n) 3)
  have hclog' : (Nat.clog 2 ((2*n-3)+1):ℝ) ≤ ((n/k:ℕ):ℝ) + 2*(k:ℝ) := by exact_mod_cast hclog
  have htop : (t:ℝ) ≤ 2*(n:ℝ) + (n:ℝ)/(k:ℝ) + 2*(k:ℝ) := by
    dsimp [t]; push_cast; linarith
  exact hcast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) htop))

/-- A necessary condition for any constant in the eventual conjecture. -/
theorem candidate_le_two (c : ℝ)
    (h : ∀ᶠ n : ℕ in atTop,
      (2:ℝ)^((2:ℝ)^(c*(n:ℝ))) ≤ Combinatorics.hypergraphRamsey 3 n) :
    c ≤ 2 := by
  by_contra hc
  have heps : 0 < c-2 := by linarith
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt heps
  let k : ℕ := j+1
  have hk : 0 < k := by dsimp [k]; omega
  have hkreal : (0:ℝ) < k := by exact_mod_cast hk
  have hsmall : 1/(k:ℝ) < c-2 := by simpa [k] using hj
  let δ : ℝ := c-2-1/(k:ℝ)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((2*(k:ℝ))/δ)
  have hN' : 2*(k:ℝ) < δ*(N:ℝ) := by
    have hh := (div_lt_iff₀ hδ).mp hN
    nlinarith
  have hevent : ∀ᶠ m : ℕ in atTop, N+3 ≤ m := Filter.eventually_ge_atTop _
  obtain ⟨m, hm, htarget⟩ := (hevent.and h).exists
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  have hn : 2 ≤ n := by omega
  have hnN : N ≤ n := by omega
  have hnN' : (N:ℝ) ≤ n := by exact_mod_cast hnN
  have hdeltaN : 2*(k:ℝ) < δ*(n:ℝ) := lt_of_lt_of_le hN' (mul_le_mul_of_nonneg_left hnN' hδ.le)
  have htop : 2*(n:ℝ) + (n:ℝ)/(k:ℝ) + 2*(k:ℝ) < c*((n:ℝ)+1) := by
    have hnpos : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have hcpos : 0 < c := by linarith
    dsimp [δ] at hdeltaN
    have heq : (n:ℝ)/(k:ℝ) = (1/(k:ℝ))*(n:ℝ) := by ring
    rw [heq]
    nlinarith
  have hlt : (Combinatorics.hypergraphRamsey 3 (n+1):ℝ) <
      (2:ℝ)^((2:ℝ)^(c*((n:ℝ)+1))) := by
    exact (upper_real_k n k hn hk).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) htop))
  push_cast at htarget
  exact (not_le_of_gt hlt) htarget

#print axioms upper_real_k
#print axioms candidate_le_two
end Erdos564Research.VertexOnlineComplete
