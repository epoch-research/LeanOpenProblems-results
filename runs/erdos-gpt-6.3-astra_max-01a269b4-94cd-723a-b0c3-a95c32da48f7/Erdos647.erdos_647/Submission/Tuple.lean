import Submission.Sophie

/-! # The obstruction to a uniform bound on jump lengths

For every number of shifts `r` there is a specific admissible family of
linear forms whose large prime values force the maximal orbit to stop or
make a jump of length greater than `r`. We do not suppose such prime
values exist in proving this implication.
-/

namespace Erdos647.Nearest
open ArithmeticFunction.sigma

/-- The `r` linear forms `(r! / k) * x - 1` for `1 ≤ k ≤ r`. -/
def Packet (r x : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ r → Nat.Prime (r.factorial / k * x - 1)

theorem admissible (r p : ℕ) (hp : p.Prime) :
    ∃ x, ∀ k : ℕ, 0 < k → k ≤ r → ¬ p ∣ r.factorial / k * x - 1 := by
  refine ⟨p,fun k hk hkr hd ↦ ?_⟩
  have hal := Nat.dvd_factorial hk hkr
  have hq := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hal) hk
  have hx := Nat.mul_pos hq hp.pos
  have h : p ∣ r.factorial / k * p - (r.factorial / k * p - 1) :=
    Nat.dvd_sub (dvd_mul_left _ _) hd
  rw [Nat.sub_sub_self hx] at h
  exact hp.not_dvd_one h

variable {r x : ℕ}

private lemma packet_tests (h : Packet r x) (hx : r+1 < x) :
    ∀ k, 0 < k → k ≤ r → (r.factorial*x-k).divisors.card ≤ k+2 := by
  intro k hk hkr
  have hp := h k hk hkr
  have ha := Nat.dvd_factorial hk hkr
  have hd : 1 ≤ r.factorial / k := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) ha) hk
  have hl : k < r.factorial / k * x - 1 := by
    have := Nat.mul_le_mul_right x hd
    omega
  have hc := (hp.coprime_iff_not_dvd.mpr (fun he ↦ hl.not_ge (Nat.le_of_dvd hk he))).symm
  have he : r.factorial*x-k = k * (r.factorial / k * x - 1) := by
    rw [Nat.mul_sub,← mul_assoc,Nat.mul_div_cancel' ha,mul_one]
  have hv : (r.factorial/k*x-1).divisors.card = 2 := by
    simpa using congrArg Finset.card (Nat.divisors_prime_pow hp 1)
  rw [he,hc.card_divisors_mul,hv,mul_comm]
  exact twice_tau_le hk

/-- A *single* large enough prime tuple forces a jump past the indicated
index, unless there is a witness. -/
theorem packet_jump (N : ℕ) (h : Packet r x) (hx : orbit N + r + 24 < x) :
    (∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2) ∨
      ∃ i ≥ N, orbit i + r < orbit (i+1) := by
  apply or_iff_not_imp_left.mpr
  intro hn
  have hm := characterization.mp hn
  have hl : x ≤ r.factorial*x := by
    simpa using Nat.mul_le_mul_right x (show 1 ≤ r.factorial from Nat.factorial_pos r)
  obtain ⟨i,hi,hu⟩ := hm.jump (by omega : 24+r < r.factorial*x) (packet_tests h (by omega))
  refine ⟨i,?_,by omega⟩
  by_contra! he
  have := hm.mono.monotone (show i+1 ≤ N by omega)
  omega

/-- Conditional equivalence, separating the prime-tuples hypothesis
from the remaining growth question about a single deterministic orbit. -/
theorem bounded_iff (h : ∀ r M, ∃ x > M, Packet r x) :
    (∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2) ↔
      ∃ r N, ∀ i ≥ N, orbit (i+1) ≤ orbit i + r := by
  constructor
  · rintro ⟨n,hn,hf⟩
    have hc := (fits_iff (by omega : 0 < n)).mpr hf
    refine ⟨0,n,fun i hi ↦ ?_⟩
    rw [halt hn hc (by omega : n ≤ i+1+24)]
    omega
  · rintro ⟨r,N,hg⟩
    obtain ⟨x,hx,hp⟩ := h r (orbit N + r + 24)
    refine (packet_jump N hp hx).resolve_right ?_
    rintro ⟨i,hi,he⟩
    exact he.not_ge (hg i hi)

end Erdos647.Nearest
