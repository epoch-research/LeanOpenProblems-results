import FormalConjecturesUtil

/-!
# Finite windows and local sieving

A finite interval of agreement does not suffice to settle the eventual-prime
sumset question.  The construction below can additionally impose any fixed
wheel on *every* cross-sum, provided every sufficiently large prime is a unit
modulo that wheel.  This does not establish an eventual decomposition.
-/

open scoped Pointwise

namespace OstmannFiniteWindow

def firstFactor (M W : ℕ) : Set ℕ := {n | n = 0 ∨ (M < n ∧ W ∣ n)}

def secondFactor (N M W : ℕ) : Set ℕ :=
  {n | (N ≤ n ∧ n ≤ M ∧ n.Prime) ∨ (M < n ∧ n.Coprime W)}

lemma firstFactor_infinite (M W : ℕ) (hW : 0 < W) :
    (firstFactor M W).Infinite := by
  let f : ℕ → ℕ := fun k => W * (k + M + 1)
  have hf : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    have h' := Nat.eq_of_mul_eq_mul_left hW h
    omega
  apply (Set.infinite_range_of_injective hf).mono
  rintro n ⟨k, rfl⟩
  right
  constructor
  · dsimp [f]
    nlinarith
  · dsimp [f]
    exact dvd_mul_right W _

lemma secondFactor_infinite (N M W : ℕ) (hW : 0 < W) :
    (secondFactor N M W).Infinite := by
  let f : ℕ → ℕ := fun k => W * (k + M + 1) + 1
  have hf : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    have hmul : W * (i + M + 1) = W * (j + M + 1) := by omega
    have h' := Nat.eq_of_mul_eq_mul_left hW hmul
    omega
  apply (Set.infinite_range_of_injective hf).mono
  rintro n ⟨k, rfl⟩
  right
  constructor
  · dsimp [f]
    nlinarith
  · dsimp [f]
    rw [add_comm]
    exact (Nat.coprime_add_mul_left_left 1 W (k + M + 1)).2 (by simp)

lemma firstFactor_dvd (M W : ℕ) {a : ℕ} (ha : a ∈ firstFactor M W) : W ∣ a := by
  rcases ha with ha | ha
  · simpa [ha]
  · exact ha.2

lemma secondFactor_coprime (N M W : ℕ)
    (hprime : ∀ n, N ≤ n → n.Prime → n.Coprime W)
    {b : ℕ} (hb : b ∈ secondFactor N M W) : b.Coprime W := by
  rcases hb with hb | hb
  · exact hprime b hb.1 hb.2.2
  · exact hb.2

lemma all_cross_sums_coprime (N M W : ℕ)
    (hprime : ∀ n, N ≤ n → n.Prime → n.Coprime W) :
    ∀ a ∈ firstFactor M W, ∀ b ∈ secondFactor N M W, (a+b).Coprime W := by
  intro a ha b hb
  have hdiv := firstFactor_dvd M W ha
  have hcop := secondFactor_coprime N M W hprime hb
  obtain ⟨k, rfl⟩ := hdiv
  exact (Nat.coprime_mul_left_add_left b W k).2 hcop

lemma window_agreement (N M W : ℕ) :
    ∀ n, N ≤ n → n ≤ M →
      (n ∈ (firstFactor M W + secondFactor N M W : Set ℕ) ↔ n.Prime) := by
  intro n hnN hnM
  constructor
  · intro hsum
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hsum
    change a = 0 ∨ (M < a ∧ W ∣ a) at ha
    change (N ≤ b ∧ b ≤ M ∧ b.Prime) ∨ (M < b ∧ b.Coprime W) at hb
    have ha0 : a = 0 := by omega
    have hbn : b = n := by omega
    rcases hb with hb | hb
    · simpa [hbn] using hb.2.2
    · omega
  · intro hp
    exact Set.mem_add.mpr ⟨0, Or.inl rfl, n, Or.inl ⟨hnN, hnM, hp⟩, by omega⟩

/-- Arbitrarily long finite windows of prime agreement coexist with a global
    fixed-wheel sieve condition on the entire sumset. -/
theorem finite_window_with_global_wheel (N M W : ℕ) (hW : 0 < W)
    (hprime : ∀ n, N ≤ n → n.Prime → n.Coprime W) :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧
      (∀ a ∈ A, ∀ b ∈ B, (a+b).Coprime W) ∧
      (∀ n, N ≤ n → n ≤ M → (n ∈ (A+B : Set ℕ) ↔ n.Prime)) := by
  exact ⟨firstFactor M W, secondFactor N M W,
    firstFactor_infinite M W hW, secondFactor_infinite N M W hW,
    all_cross_sums_coprime N M W hprime, window_agreement N M W⟩

/-- The wheel condition holds whenever all prime divisors of the wheel are
    strictly below the start of the prime window. -/
theorem finite_window_with_small_prime_wheel (N M W : ℕ) (hW : 0 < W)
    (hsmall : ∀ p, p.Prime → p ∣ W → p < N) :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧
      (∀ a ∈ A, ∀ b ∈ B, (a+b).Coprime W) ∧
      (∀ n, N ≤ n → n ≤ M → (n ∈ (A+B : Set ℕ) ↔ n.Prime)) := by
  apply finite_window_with_global_wheel N M W hW
  intro n hn hp
  apply hp.coprime_iff_not_dvd.mpr
  intro hdiv
  exact (not_lt_of_ge hn) (hsmall n hp hdiv)

theorem primes_ge_five_coprime_six : ∀ n, 5 ≤ n → n.Prime → n.Coprime 6 := by
  intro n hn hp
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hle : n ≤ 6 := Nat.le_of_dvd (by decide) hd
  interval_cases n <;> norm_num at *

/-- The necessary condition that every cross-sum be coprime to six does not
    yield a factor-independent upper bound on the first mismatch. -/
theorem no_uniform_window_bound_with_coprime_six (M : ℕ) :
    ¬ (∀ A B : Set ℕ, A.Infinite → B.Infinite →
      (∀ a ∈ A, ∀ b ∈ B, (a+b).Coprime 6) →
      ∃ n, 5 ≤ n ∧ n ≤ M ∧ ¬ (n ∈ (A+B : Set ℕ) ↔ n.Prime)) := by
  intro h
  obtain ⟨A, B, hA, hB, hcop, hwindow⟩ :=
    finite_window_with_global_wheel 5 M 6 (by decide) primes_ge_five_coprime_six
  obtain ⟨n, hn5, hnM, hbad⟩ := h A B hA hB hcop
  exact hbad (hwindow n hn5 hnM)

#print axioms finite_window_with_global_wheel
#print axioms finite_window_with_small_prime_wheel
#print axioms no_uniform_window_bound_with_coprime_six

end OstmannFiniteWindow
