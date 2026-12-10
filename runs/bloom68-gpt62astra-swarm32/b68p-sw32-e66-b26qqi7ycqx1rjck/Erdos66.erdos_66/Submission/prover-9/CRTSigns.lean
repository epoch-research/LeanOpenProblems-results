import FormalConjecturesUtil

/-!
# Primes realizing prescribed signs on a translated arithmetic progression

For each requested length `t`, choose mutually coprime numbers congruent to 3 mod 4
in an arithmetic progression of length `t`. Their Legendre symbols can be prescribed
by the Chinese remainder theorem, quadratic reciprocity, and Dirichlet's theorem.
-/

open Finset
open scoped BigOperators

namespace CRTSigns

/-- An invertible residue class steers all Legendre signs on these moduli. -/
theorem exists_class_signs_of_three_mod_four {ι : Type*} [Fintype ι]
    (u : ι → ℕ) (hu : ∀ i, u i % 4 = 3)
    (hco : Pairwise fun i j ↦ (u i).Coprime (u j))
    (σ : ι → ℤ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    ∃ q r : ℕ, q ≠ 0 ∧ r.Coprime q ∧ ∀ (p : ℕ) (hp : p.Prime),
      Nat.ModEq q p r → p % 4 = 1 ∧ ∀ i, @legendreSym p ⟨hp⟩ (u i) = σ i := by
  classical
  have hpos (i) : 1 < u i := by have := hu i; omega
  have hod (i) : Odd (u i) := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three (hu i))
  let r : ι → ℕ := fun i ↦ if σ i = 1 then 1 else u i - 1
  have hrc (i) : (r i).Coprime (u i) := by
    simp only [r]
    split_ifs
    · simp
    · have h : u i = (u i - 1) + 1 := by have := hpos i; omega
      nth_rw 2 [h]
      simp
  let U := ∏ i, u i
  have Ud (i) : u i ∣ U := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset r u univ (fun i _ ↦ by have := hpos i; omega)
    (fun i _ j _ hij ↦ hco hij)
  have hx' (i) := hx i (mem_univ i)
  have hxU : x.Coprime U := Nat.Coprime.prod_right fun i _ ↦ by
    change x.gcd (u i) = 1
    rw [(hx' i).gcd_eq]
    exact hrc i
  have h4U : Nat.Coprime 4 U := Nat.Coprime.prod_right fun i _ ↦ by
    exact (Nat.coprime_two_left.mpr (hod i)).pow_left 2
  obtain ⟨y, hy4, hyU⟩ := Nat.chineseRemainder h4U 1 x
  have hycop : y.Coprime (4 * U) := by
    apply Nat.Coprime.mul_right
    · change y.gcd 4 = 1
      rw [hy4.gcd_eq]; decide
    · change y.gcd U = 1
      rw [hyU.gcd_eq]; exact hxU
  have hn0 : 4 * U ≠ 0 := by
    apply Nat.mul_ne_zero (by decide)
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by have := hpos i; omega
  refine ⟨4 * U, y, hn0, hycop, ?_⟩
  intro p hp hpy
  have hp4 : p % 4 = 1 := (hpy.of_dvd (dvd_mul_right 4 U)).trans hy4
  have hpr (i) : p ≡ r i [MOD u i] :=
    ((hpy.of_dvd (dvd_mul_left U 4)).trans hyU).of_dvd (Ud i) |>.trans (hx' i)
  refine ⟨hp4, fun i ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym.quadratic_reciprocity_one_mod_four' (hod i) hp4,
    jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (hpr i))]
  rcases hσ i with h | h
  · simp [r, h]
  · simp only [r, h, neg_eq_self, one_ne_zero, if_false]
    have hn : (1 : ℕ) ≤ u i := (hpos i).le
    have hh : (↑(u i - 1) : ℤ) ≡ -1 [ZMOD u i] := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
    rw [jacobiSym.mod_left' hh, jacobiSym.at_neg_one (hod i), ZMod.χ₄_nat_three_mod_four (hu i)]

/-- A single integer progression, independent of the sign word and prime bound. -/
theorem exists_progression_class (t : ℕ) : ∃ (b m : ℕ), 0 < b ∧ 0 < m ∧
    ∀ (σ : Fin t → ℤ), (∀ i, σ i = 1 ∨ σ i = -1) → ∃ q r : ℕ, q ≠ 0 ∧ r.Coprime q ∧
      ∀ (p : ℕ) (hp : p.Prime), Nat.ModEq q p r → p % 4 = 1 ∧
        ∀ i : Fin t, @legendreSym p ⟨hp⟩ (b + m * (i : ℕ) : ℕ) = σ i := by
  let m := 4 * t.factorial
  have hm : 4 ≤ m := by dsimp [m]; have := Nat.factorial_pos t; omega
  let b := m - 1
  let u : Fin t → ℕ := fun i ↦ b + m * (i : ℕ)
  have hub (i : Fin t) : u i + 1 = m * ((i : ℕ) + 1) := by
    dsimp [u, b]
    rw [Nat.mul_add, Nat.mul_one]; omega
  have h4 (i : Fin t) : u i % 4 = 3 := by
    have h : 4 ∣ u i + 1 := (hub i) ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    omega
  have hco : Pairwise fun i j ↦ (u i).Coprime (u j) := by
    suffices hi : ∀ i j : Fin t, i < j → (u i).Coprime (u j) by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact hi i j h
      · exact (hi j i h).symm
    intro i j hij
    by_contra h
    obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hM : ¬p ∣ m := by
      intro hpm
      have h1 : p ∣ u i + 1 := (hub i) ▸ dvd_mul_of_dvd_left hpm _
      have h2 : p ∣ (1 : ℕ) := (Nat.dvd_add_right hpi).mp h1
      exact hp.not_dvd_one h2
    have hdiff : u j - u i = m * ((j : ℕ) - i) := by
      rw [Nat.mul_sub]
      dsimp [u]; omega
    have hpmd : p ∣ m * ((j : ℕ) - i) := hdiff ▸ Nat.dvd_sub hpj hpi
    have hpd : p ∣ (j : ℕ) - i := (hp.dvd_mul.mp hpmd).resolve_left hM
    have hfi : (j : ℕ) - i ∣ t.factorial := Nat.dvd_factorial (Nat.sub_pos_of_lt hij)
      (le_trans (Nat.sub_le _ _) j.isLt.le)
    exact hM (hpd.trans (hfi.trans (dvd_mul_left _ _)))
  exact ⟨b, m, by dsimp [b]; omega, by omega, fun σ hσ ↦
    exists_class_signs_of_three_mod_four u h4 hco σ hσ⟩

/-- Independent sign steering for pairwise coprime 3 mod 4 moduli. -/
theorem exists_prime_signs_of_three_mod_four {ι : Type*} [Fintype ι]
    (u : ι → ℕ) (hu : ∀ i, u i % 4 = 3)
    (hco : Pairwise fun i j ↦ (u i).Coprime (u j))
    (σ : ι → ℤ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (N : ℕ) :
    ∃ (p : ℕ) (hp : p.Prime), N < p ∧ p % 4 = 1 ∧
      ∀ i, @legendreSym p ⟨hp⟩ (u i) = σ i := by
  obtain ⟨q, r, hq, hr, h⟩ := exists_class_signs_of_three_mod_four u hu hco σ hσ
  obtain ⟨p, hN, hp, hc⟩ := Nat.forall_exists_prime_gt_and_modEq N hq hr
  exact ⟨p, hp, hN, h p hp hc⟩

/-- A single progression works for any signs, for arbitrarily large primes. -/
theorem exists_progression (t : ℕ) : ∃ (b m : ℕ), 0 < b ∧ 0 < m ∧
    ∀ (σ : Fin t → ℤ), (∀ i, σ i = 1 ∨ σ i = -1) → ∀ N,
      ∃ (p : ℕ) (hp : p.Prime), N < p ∧ p % 4 = 1 ∧
        ∀ i : Fin t, @legendreSym p ⟨hp⟩ (b + m * (i : ℕ) : ℕ) = σ i := by
  obtain ⟨b, m, hb, hm, h⟩ := exists_progression_class t
  refine ⟨b, m, hb, hm, fun σ hσ N ↦ ?_⟩
  obtain ⟨q, r, hq, hr, hs⟩ := h σ hσ
  obtain ⟨p, hN, hp, hc⟩ := Nat.forall_exists_prime_gt_and_modEq N hq hr
  exact ⟨p, hp, hN, hs p hp hc⟩

end CRTSigns
