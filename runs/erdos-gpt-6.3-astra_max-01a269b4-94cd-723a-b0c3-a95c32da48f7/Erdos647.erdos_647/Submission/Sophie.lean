import Submission.Orbit

/-! # Jump sizes and prime pairs

The first two shifts give an exact prime-pair test at every cut beyond 24,
not just at possible solutions of the whole problem.
-/

namespace Erdos647

private lemma prime_tau {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  simpa using congrArg Finset.card (Nat.divisors_prime_pow hp 1)

/-- Passing the first two tests at `n` is equivalent to a Sophie Germain pair
with larger member `n-1`. -/
theorem two_tests {n : ℕ} (hn : 24 < n) :
    Interval.Short 1 n ↔ ∃ p : ℕ, p.Prime ∧ (2*p+1).Prime ∧ n = 2*p+2 := by
  constructor
  · intro h
    have h₁ : (n-1).divisors.card ≤ 3 := h 1 (by decide) (by decide)
    have h₂ : (n-2).divisors.card ≤ 4 := h 2 (by decide) (by decide)
    have hn₂ : ¬2 ∣ n-1 := by
      intro hd
      have := twice_card_divisors hd (by omega)
      rw [prime_tau Nat.prime_two] at this
      omega
    have hn₄ : ¬4 ∣ n-2 := by
      intro hd
      have := twice_card_divisors hd (by omega)
      rw [show (Nat.divisors 4).card = 3 by decide] at this
      omega
    have hr : (n-1).Prime := by
      by_contra hp
      obtain ⟨t,ht⟩ := (Fits.card_of_composite (by omega : 1 < n-1) hp).2.resolve_left (by omega)
      have hv : t^2%4 = 0 ∨ t^2%4 = 1 := by
        rw [Nat.pow_mod]
        have : t%4 < 4 := Nat.mod_lt _ (by decide)
        interval_cases t%4 <;> decide
      omega
    obtain ⟨p,hp⟩ : 2 ∣ n-2 := by omega
    have hc := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ p by omega)
    rw [hp,hc.card_divisors_mul,prime_tau Nat.prime_two] at h₂
    refine ⟨p,?_,by rwa [show 2*p+1 = n-1 by omega],by omega⟩
    by_contra he
    have := (Fits.card_of_composite (by omega : 1 < p) he).1
    omega
  · rintro ⟨p,hp,hq,rfl⟩ k hk hle
    have ht : 2 < p := by omega
    have hc := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ p from
      fun hd ↦ ht.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd))
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · rw [show 2*p+2-1 = 2*p+1 by omega,prime_tau hq]; omega
    · rw [Nat.add_sub_cancel,hc.card_divisors_mul,prime_tau Nat.prime_two,prime_tau hp]

/-- A long stretch of passing tests forces any infinite crossing path
to omit the whole stretch in one step. -/
theorem CrossingPath.jump {f : ℕ → ℕ} (h : CrossingPath f) {r n : ℕ}
    (hn : 24+r < n) (hs : ∀ k, 0 < k → k ≤ r → (n-k).divisors.card ≤ k+2) :
    ∃ i, f i + r < n ∧ n ≤ f (i+1) := by
  have hx : ∃ i, n ≤ f i := ⟨n,h.mono.id_le n⟩
  have hu := Nat.find_spec hx
  cases he : Nat.find hx with
  | zero => rw [he] at hu; have := h.1; omega
  | succ i =>
    have hi : f i < n := lt_of_not_ge (Nat.find_min hx (by omega : i < _))
    rw [he] at hu
    refine ⟨i,?_,hu⟩
    by_contra! hle
    have ht := hs (n-f i) (by omega) (by omega)
    rw [Nat.sub_sub_self hi.le] at ht
    have := (h.2 i).2.2
    omega

namespace Nearest

/-- Infinitely many jumps of length greater than `r` on the explicit orbit. -/
def OftenLonger (r : ℕ) : Prop := ∀ N, ∃ i ≥ N, orbit i + r < orbit (i+1)

/-- Infinitude of Sophie Germain primes. -/
def ManyPairs : Prop := ∀ M, ∃ p > M, Nat.Prime p ∧ Nat.Prime (2*p+1)

/-- The jump condition already implies infinitude of Sophie Germain primes,
without assuming the conjecture or its negation. -/
theorem pairs_of_long (h : OftenLonger 2) : ManyPairs := by
  have ha : Active 24 := by
    apply active_24_iff.mpr
    intro n hn hf
    obtain ⟨i,hi,hg⟩ := h n
    rw [halt hn hf (by omega : n ≤ i+1+24)] at hg
    omega
  intro M
  obtain ⟨i,hi,hg⟩ := h (2*M+3)
  have hlo : i ≤ orbit i := (path ha).mono.id_le i
  obtain ⟨p,hp,hq,he⟩ := (two_tests (show 24 < orbit (i+1) by
    have := (lower_or_zero (i+1)); omega)).mp ((close_orbit ha i).short (by omega))
  exact ⟨p,by omega,hp,hq⟩

/-- Exact fixed-length jump criterion for the negative answer. -/
theorem often_iff_pairs (ha : Active 24) : OftenLonger 2 ↔ ManyPairs := by
  refine ⟨pairs_of_long,fun h N ↦ ?_⟩
  obtain ⟨p,hl,hp,hq⟩ := h (orbit N + 24)
  have ht := (two_tests (show 24 < 2*p+2 by omega)).mpr ⟨p,hp,hq,rfl⟩
  obtain ⟨i,hi,hu⟩ := (path ha).jump (r := 2) (by omega : 24+2 < 2*p+2) ht
  refine ⟨i,?_,by omega⟩
  by_contra! hle
  have := (path ha).mono.monotone (show i+1 ≤ N by omega)
  omega

open ArithmeticFunction.sigma

/-- In particular, *given* infinitely many Sophie Germain primes, the
existence problem is exactly eventual step size at most two. -/
theorem bounded_two (h : ManyPairs) :
    (∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2) ↔
    ∃ N, ∀ i ≥ N, orbit (i+1) ≤ orbit i + 2 := by
  constructor
  · rintro ⟨n,hn,hf⟩
    have hc := (fits_iff (by omega : 0 < n)).mpr hf
    refine ⟨n,fun i hi ↦ ?_⟩
    rw [halt hn hc (by omega : n ≤ i+1+24)]
    omega
  · rintro ⟨N,hN⟩
    by_contra he
    have ha := active_24_iff.mpr fun _ hn ↦ (characterization.mp he).no_fit hn
    obtain ⟨i,hi,hh⟩ := (often_iff_pairs ha).mpr h N
    exact hh.not_ge (hN i hi)

end Nearest
end Erdos647
