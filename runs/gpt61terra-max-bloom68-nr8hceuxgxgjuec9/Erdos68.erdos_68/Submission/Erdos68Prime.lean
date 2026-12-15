import Submission.Erdos68Carry

/-! A prime-index sufficient condition for irrationality of the factorial series. -/
namespace Erdos68Prime

open Erdos68Window Erdos68Carry

/-- Any unbounded family of indices at which the index does not divide the
factorial-scaled ceiling proves irrationality.  In particular, those indices
may be chosen prime. -/
theorem irrational_of_unbounded_index_misses
    (h : ∀ N : ℕ, ∃ n ≥ N, ¬ (n : ℤ) ∣ C n) :
    Irrational series := by
  apply irrational_iff_unbounded_carries.mpr
  intro M
  obtain ⟨n, hn, hnd⟩ := h (M + 4)
  refine ⟨n - 1, by omega, by omega, ?_⟩
  intro hc
  have hd : (((n - 1 + 1 : ℕ) : ℤ) ∣ C (n - 1 + 1)) :=
    (carry_eq_zero_iff_dvd (n - 1) (by omega)).mp hc
  have heq : n - 1 + 1 = n := by omega
  rw [heq] at hd
  exact hnd hd

/-- An infinite set of prime-index failures suffices for irrationality. -/
theorem irrational_of_infinite_prime_index_misses
    (h : {p : ℕ | p.Prime ∧ ¬ (p : ℤ) ∣ C p}.Infinite) :
    Irrational series := by
  apply irrational_of_unbounded_index_misses
  intro N
  obtain ⟨p, ⟨_, hmiss⟩, hp⟩ := h.exists_gt N
  exact ⟨p, le_of_lt hp, hmiss⟩

#print axioms irrational_of_unbounded_index_misses
#print axioms irrational_of_infinite_prime_index_misses
end Erdos68Prime
