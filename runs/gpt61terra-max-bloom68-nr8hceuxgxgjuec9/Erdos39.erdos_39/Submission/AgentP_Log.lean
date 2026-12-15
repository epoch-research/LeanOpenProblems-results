import FormalConjecturesUtil
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Compatible principal-unit prime logarithms

For an odd prime `p`, `(1+p)` has order `p^k` modulo `p^(k+1)`.
This file proves the finite Sidon property directly from that period, primes,
and a strict bound on pairwise products. It includes diagonal pairs.
No claim here constructs an infinite integer Sidon set.
-/

namespace AgentP

/-- Finite prime logarithms are Sidon whenever equal sums of exponents
force equal products modulo a modulus larger than all relevant products. -/
theorem finite_prime_logs_sidon
    {M q : ℕ} (g : ZMod M) (e : ℕ → ℕ) (S : Set ℕ)
    (hprime : ∀ a ∈ S, a.Prime)
    (hbound : ∀ a ∈ S, ∀ b ∈ S, a * b < M)
    (hperiod : g ^ q = 1)
    (hlog : ∀ a ∈ S, g ^ e a = (a : ZMod M)) :
    IsSidon ((fun a : ℕ => (e a : ZMod q)) '' S) := by
  intro a ha b hb c hc d hd hsum
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  obtain ⟨c, hc, rfl⟩ := hc
  obtain ⟨d, hd, rfl⟩ := hd
  have hexpsum : (e a + e c) % q = (e b + e d) % q := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).1
    simpa only [Nat.cast_add] using hsum
  have hg : g ^ (e a + e c) = g ^ (e b + e d) := by
    calc
      _ = g ^ ((e a + e c) % q) := pow_eq_pow_mod _ hperiod
      _ = g ^ ((e b + e d) % q) := by rw [hexpsum]
      _ = _ := (pow_eq_pow_mod _ hperiod).symm
  have hmod : ((a * c : ℕ) : ZMod M) = ((b * d : ℕ) : ZMod M) := by
    simpa only [pow_add, hlog a ha, hlog b hb, hlog c hc, hlog d hd,
      Nat.cast_mul] using hg
  have hprod : a * c = b * d := by
    have h := (ZMod.natCast_eq_natCast_iff' (a * c) (b * d) M).1 hmod
    simpa only [Nat.mod_eq_of_lt (hbound a ha c hc),
      Nat.mod_eq_of_lt (hbound b hb d hd)] using h
  have hadvd : a ∣ b * d := hprod ▸ dvd_mul_right a c
  rcases ((hprime a ha).dvd_mul).1 hadvd with hab | had
  · have heq : a = b := (Nat.prime_dvd_prime_iff_eq (hprime a ha) (hprime b hb)).1 hab
    subst b
    have hcd : c = d := Nat.mul_left_cancel (hprime a ha).pos hprod
    subst d
    exact Or.inl ⟨rfl, rfl⟩
  · have heq : a = d := (Nat.prime_dvd_prime_iff_eq (hprime a ha) (hprime d hd)).1 had
    subst d
    have hprod' : a * c = a * b := by simpa [Nat.mul_comm] using hprod
    have hcb : c = b := Nat.mul_left_cancel (hprime a ha).pos hprod'
    subst b
    exact Or.inr ⟨rfl, rfl⟩

/-- The canonical principal-unit base has the required exact period. -/
theorem principal_period {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    (1 + (p : ZMod (p ^ (k + 1)))) ^ (p ^ k) = 1 := by
  have h := pow_orderOf_eq_one (1 + (p : ZMod (p ^ (k + 1))))
  rwa [ZMod.orderOf_one_add_prime hp hp2 k] at h

/-- Concrete finite Sidonicity for principal logarithms, conditional only on
the supplied exponents actually being logarithms. -/
theorem principal_prime_logs_sidon {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (k : ℕ) (e : ℕ → ℕ) (S : Set ℕ)
    (hprime : ∀ a ∈ S, a.Prime)
    (hbound : ∀ a ∈ S, ∀ b ∈ S, a * b < p ^ (k + 1))
    (hlog : ∀ a ∈ S,
      (1 + (p : ZMod (p ^ (k + 1)))) ^ e a = (a : ZMod (p ^ (k + 1)))) :
    IsSidon ((fun a : ℕ => (e a : ZMod (p ^ k))) '' S) :=
  finite_prime_logs_sidon _ e S hprime hbound (principal_period hp hp2 k) hlog

#print axioms finite_prime_logs_sidon
#print axioms principal_prime_logs_sidon

end AgentP
