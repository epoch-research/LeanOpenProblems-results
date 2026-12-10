import Mathlib
import Submission.Proof.DyadBounds27

/-! Restricting the Möbius function to a set of allowed prime factors. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.ResMob2
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.zeta
noncomputable section

def muR (n : ℕ) : ℝ := (moebius n : ℤ)

def supp (S : Set ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ∈ S

def muS (S : Set ℕ) (n : ℕ) : ℝ := if supp S n then muR n else 0

def outside (S : Set ℕ) (b : ℕ) : Prop := ∀ p ∈ b.primeFactors, p ∉ S

theorem muR_bound (n : ℕ) : |muR n| ≤ 1 := by
  unfold muR
  exact_mod_cast (abs_moebius_le_one (n := n))

theorem muS_bound (S : Set ℕ) (n : ℕ) : |muS S n| ≤ 1 := by
  by_cases h : supp S n <;> simp [muS, h, muR_bound]

/-- Restrict an arithmetic function before taking its Dirichlet convolution. -/
private def cut (S : Set ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if supp S n then f n else 0, by simp⟩

private theorem supp_one (S : Set ℕ) : supp S 1 := by
  rw [supp, Nat.primeFactors_one]
  simp

private theorem cut_mult (S : Set ℕ) {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) :
    (cut S f).IsMultiplicative := by
  refine ⟨by simp [cut, supp_one, hf.1], fun {a b} hab ↦ ?_⟩
  have hu : supp S (a * b) ↔ supp S a ∧ supp S b := by
    simp only [supp, hab.primeFactors_mul, forall_mem_union]
  by_cases ha : supp S a <;> by_cases hb : supp S b <;> simp [cut, hu, ha, hb, hf.2 hab]

/-- At an excluded prime the restricted function has the Euler factor of the Dirichlet unit. -/
private theorem cut_pow (S : Set ℕ) (f : ArithmeticFunction ℝ) (h1 : f 1 = 1)
    {p : ℕ} (hp : p.Prime) (i : ℕ) :
    cut S f (p ^ i) = (if p ∈ S then f else 1) (p ^ i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · by_cases h : p ∈ S <;> simp [cut, supp_one, h, h1]
  · have hs : supp S (p ^ i) ↔ p ∈ S := by
      rw [supp, Nat.primeFactors_prime_pow hi hp]
      simp
    by_cases h : p ∈ S <;> simp [cut, hs, h, one_apply, hp.ne_one, hi]

private theorem cut_mu_mul_zeta (S : Set ℕ) :
    cut S moebius * (ζ : ArithmeticFunction ℝ) = cut Sᶜ ζ := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((cut_mult S isMultiplicative_moebius.intCast).mul isMultiplicative_zeta.natCast) _
    (cut_mult Sᶜ isMultiplicative_zeta.natCast)).2
  intro p i hp
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp_rw [cut_pow S moebius isMultiplicative_moebius.intCast.1 hp]
  rw [← Nat.sum_divisors_prime_pow hp, ← coe_mul_zeta_apply, cut_pow Sᶜ ζ isMultiplicative_zeta.natCast.1 hp]
  by_cases h : p ∈ S <;> simp [h]

theorem muS_conv (S : Set ℕ) (n : ℕ) : muS S n =
    ∑ a ∈ n.divisorsAntidiagonal, if outside S a.2 then muR a.1 else 0 := by
  have h : cut S moebius = (moebius : ArithmeticFunction ℝ) * cut Sᶜ ζ := by
    rw [← cut_mu_mul_zeta S, mul_comm (cut S moebius), ← mul_assoc, coe_moebius_mul_coe_zeta,
      one_mul]
  change cut S moebius n = _
  rw [h, mul_apply]
  apply sum_congr rfl
  intro a ha
  have hb := Nat.right_ne_zero_of_mem_divisorsAntidiagonal ha
  by_cases ho : outside S a.2 <;>
    simp [cut, show supp Sᶜ a.2 = outside S a.2 from rfl, ho, hb, muR]

theorem muS_factor (S : Set ℕ) (c t : ℕ) :
    muS S (c*t) = muS S c * muS (S \ (c.primeFactors : Set ℕ)) t := by
  by_cases h : c.Coprime t
  · have hs : supp (S \ (c.primeFactors : Set ℕ)) t ↔ supp S t :=
      ⟨fun H p hp ↦ (H p hp).1, fun H p hp ↦
        ⟨H p hp, fun hc ↦ Finset.disjoint_left.mp h.disjoint_primeFactors hc hp⟩⟩
    have he : muS (S \ (c.primeFactors : Set ℕ)) t = muS S t := by simp only [muS, hs]
    rw [he]
    exact (cut_mult S isMultiplicative_moebius.intCast).2 h
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [muS, muR]
    rcases eq_or_ne t 0 with rfl | ht
    · simp [muS, muR]
    obtain ⟨p, hp, hpc, hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hs : ¬supp (S \ (c.primeFactors : Set ℕ)) t :=
      fun H ↦ (H p (hp.mem_primeFactors hpt ht)).2 (hp.mem_primeFactors hpc hc)
    have hn : ¬Squarefree (c*t) := fun H ↦ h (Nat.coprime_of_squarefree_mul H)
    simp [muS, muR, hs, moebius_eq_zero_of_not_squarefree hn]

end
end Erdos970.ResMob2
