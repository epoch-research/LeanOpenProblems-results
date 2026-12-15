import Submission.OddStretch322

/-!
# Conditional stretched-exponential growth for arbitrary degrees

The only additional hypothesis is a uniform polynomial supply of distinct
seeded primes. No such supply is asserted or proved in this file.
-/

open Finset
open scoped BigOperators

namespace AllStretchGeneric322

/-- A uniform polynomial supply of distinct seeded primes implies quantitative
large representation counts. This is conditional for every degree, including
even degrees: no supply of seeded primes is asserted here. -/
theorem seeded_quantitative (k C : ℕ) (hk : 2 ≤ k) (hCpos : 0 < C)
    (hC : ∀ s : ℕ, ∃ p : Fin s → ℕ, Function.Injective p ∧
      (∀ i, Nonempty (Polylog322.Seed (p i) (k - 2))) ∧
      ∀ i, p i ≤ C * (k + s + 1) ^ 24) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ s : ℕ, 1 ≤ s →
      ∃ n : ℕ, s ≤ n ∧ n ≤ 2 ^ ((s + D) ^ D) ∧
        2 ^ s ≤ Erdos322.representationCount k n := by
  classical
  let H : ℕ := k * 2 ^ k + 1
  let D : ℕ := C + 30 * k + 2 * H + 30
  have hD : 2 ≤ D := by dsimp [D]; omega
  refine ⟨D, hD, ?_⟩
  intro s hs
  let S := s + D
  let M := S ^ 25
  have hS25 : 25 ≤ S := by dsimp [S, D]; omega
  have hS3 : 3 ≤ S := by omega
  have hSpos : 0 < S := by omega
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hSD : D ≤ S := by dsimp [S]; omega
  have hCS : C ≤ S := by dsimp [D] at *; omega
  have hkS : k ≤ S := by dsimp [D] at *; omega
  have hksS : k + s + 1 ≤ S := by dsimp [S, D]; omega
  have h2H_S : 2 * H ≤ S := by dsimp [D] at *; omega
  have hexp_D : 25 * k + 6 ≤ D := by dsimp [D]; omega
  have hSM : S ≤ M := by dsimp [M]; exact Nat.le_self_pow (by decide) S
  have h2H_M : 2 * H ≤ M := h2H_S.trans hSM
  have hsM : s ≤ M := (show s ≤ S by dsimp [S]; omega).trans hSM
  obtain ⟨p, hp, hseed, hbound⟩ := hC s
  let σ : ∀ i, Polylog322.Seed (p i) (k - 2) := fun i ↦ Classical.choice (hseed i)
  have hsmall (i : Fin s) : p i ≤ M := by
    calc
      p i ≤ C * (k + s + 1) ^ 24 := hbound i
      _ ≤ S * S ^ 24 := Nat.mul_le_mul hCS (Nat.pow_le_pow_left hksS 24)
      _ = M := by
        dsimp [M]
        exact (pow_succ' S 24).symm
  let P := ∏ i, p i
  have hP : P ≤ M ^ s := by
    calc
      P ≤ ∏ _i : Fin s, M := Finset.prod_le_prod' (fun i _ ↦ hsmall i)
      _ = M ^ s := by simp
  have hS_pow : S ≤ 2 ^ S := Nat.le_of_lt Nat.lt_two_pow_self
  have hsS : s ≤ S := by dsimp [S]; omega
  have hsS_sq : s * S ≤ S * S := Nat.mul_le_mul_right S hsS
  have h25sq : 25 * (S * S) ≤ S * (S * S) := Nat.mul_le_mul_right _ hS25
  have hpexp : S * (25 * s) ≤ S ^ 3 := by nlinarith
  have hP2 : P ≤ 2 ^ (S ^ 3) := by
    calc
      P ≤ M ^ s := hP
      _ = S ^ (25 * s) := by dsimp [M]; rw [← pow_mul]
      _ ≤ (2 ^ S) ^ (25 * s) := Nat.pow_le_pow_left hS_pow _
      _ = 2 ^ (S * (25 * s)) := by rw [← pow_mul]
      _ ≤ 2 ^ (S ^ 3) := Nat.pow_le_pow_right (by omega) hpexp
  let t := 2 * H * M ^ (k - 1)
  have ht : t ≤ M ^ k := by
    have hkp : k - 1 + 1 = k := by omega
    calc
      t ≤ M * M ^ (k - 1) := Nat.mul_le_mul_right _ h2H_M
      _ = M ^ k := by rw [← pow_succ', hkp]
  have hkr : k - 2 + 2 = k := by omega
  have hkr1 : k - 2 + 1 = k - 1 := by omega
  obtain ⟨n, hnlow, hnup, hncount⟩ :=
    OddStretch322.multiprime_double_growth p (k - 2) M σ hp (by omega) hMpos hsM hsmall
  have hnup' : n ≤ k * (2 * P ^ (k * t)) ^ k := by
    simpa only [hkr, hkr1, P, t, H] using hnup
  have hncount' : 2 ^ s ≤ Erdos322.representationCount k n := by
    simpa only [hkr] using hncount
  have hpower : S ^ 3 * (k * t) ≤ S ^ (25 * k + 4) := by
    calc
      S ^ 3 * (k * t) ≤ S ^ 3 * (S * (S ^ 25) ^ k) :=
        Nat.mul_le_mul (le_refl _) (Nat.mul_le_mul hkS (by simpa [M] using ht))
      _ = S ^ (25 * k + 4) := by
        rw [← pow_mul]
        calc
          S ^ 3 * (S * S ^ (25 * k)) = S ^ 3 * S ^ 1 * S ^ (25 * k) := by simp; ring
          _ = S ^ (25 * k + 4) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hq : P ^ (k * t) ≤ 2 ^ (S ^ (25 * k + 4)) := by
    calc
      P ^ (k * t) ≤ (2 ^ (S ^ 3)) ^ (k * t) := Nat.pow_le_pow_left hP2 _
      _ = 2 ^ (S ^ 3 * (k * t)) := by rw [← pow_mul]
      _ ≤ 2 ^ (S ^ (25 * k + 4)) := Nat.pow_le_pow_right (by omega) hpower
  let A := S ^ (25 * k + 4)
  have hApos : 1 ≤ A := Nat.one_le_pow _ _ hSpos
  have hSA : S ≤ S * A := Nat.le_mul_of_pos_right _ (by omega)
  have hkA : k * A ≤ S * A := Nat.mul_le_mul_right A hkS
  have h2k : 2 * k ≤ 2 * (S * A) := by omega
  have h3SA : 3 * (S * A) ≤ S * (S * A) := Nat.mul_le_mul_right _ hS3
  have hnumexp : k + k * (1 + A) ≤ S ^ (25 * k + 6) := by
    have heq : S ^ (25 * k + 6) = S * (S * A) := by
      dsimp [A]
      rw [show 25 * k + 6 = (25 * k + 4) + 2 by omega, pow_add, pow_two]
      ring
    rw [heq]
    nlinarith
  have hfinal : n ≤ 2 ^ (S ^ (25 * k + 6)) := by
    calc
      n ≤ k * (2 * P ^ (k * t)) ^ k := hnup'
      _ ≤ (2 ^ k) * (2 * 2 ^ A) ^ k :=
        Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
          (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hq) k)
      _ = 2 ^ (k + k * (1 + A)) := by
        calc
          2 ^ k * (2 * 2 ^ A) ^ k = 2 ^ k * (2 ^ (1 + A)) ^ k := by
            rw [pow_add]; simp
          _ = 2 ^ (k + (1 + A) * k) := by rw [← pow_mul, ← pow_add]
          _ = 2 ^ (k + k * (1 + A)) := by congr 1; ring
      _ ≤ 2 ^ (S ^ (25 * k + 6)) := Nat.pow_le_pow_right (by omega) hnumexp
  refine ⟨n, hnlow, ?_, hncount'⟩
  calc
    n ≤ 2 ^ (S ^ (25 * k + 6)) := hfinal
    _ ≤ 2 ^ (S ^ D) := Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_right hSpos hexp_D)

/-- Under the same seeded-prime supply hypothesis, the representation count
exceeds a stretched exponential in `log n` infinitely often. -/
theorem seeded_stretched_growth (k C : ℕ) (hk : 2 ≤ k) (hCpos : 0 < C)
    (hC : ∀ s : ℕ, ∃ p : Fin s → ℕ, Function.Injective p ∧
      (∀ i, Nonempty (Polylog322.Seed (p i) (k - 2))) ∧
      ∀ i, p i ≤ C * (k + s + 1) ^ 24) :
    ∃ D : ℕ, 2 ≤ D ∧
      {n : ℕ | Real.exp ((Real.log 2 / 4) *
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / D)) <
        (Erdos322.representationCount k n : ℝ)}.Infinite := by
  obtain ⟨D, hD, hquant⟩ := seeded_quantitative k C hk hCpos hC
  have hDpos : 0 < D := by omega
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hDpos
  refine ⟨D, hD, ?_⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  let s : ℕ := N + D + 1
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hsD : D ≤ s := by dsimp [s]; omega
  have hNs : N < s := by dsimp [s]; omega
  obtain ⟨n, hnlow, hnup, hncount⟩ := hquant s hs
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnone : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at hh ⊢
    exact hh
  have hlognonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnone
  have hnupreal : (n : ℝ) ≤ (2 : ℝ) ^ ((s + D) ^ D) := by exact_mod_cast hnup
  have hds : (s : ℝ) + D ≤ 2 * s := by exact_mod_cast (show s + D ≤ 2 * s by omega)
  have hlog : Real.log (n : ℝ) ≤ (2 * (s : ℝ)) ^ D := by
    calc
      Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ ((s + D) ^ D)) :=
        Real.log_le_log hnpos hnupreal
      _ = (((s + D) ^ D : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ (((s + D) ^ D : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2le (by positivity)
      _ = ((s : ℝ) + D) ^ D := by push_cast; ring
      _ ≤ (2 * (s : ℝ)) ^ D := pow_le_pow_left₀ (by positivity) hds _
  have hroot : (Real.log (n : ℝ)) ^ ((1 : ℝ) / D) ≤ 2 * (s : ℝ) := by
    calc
      _ ≤ ((2 * (s : ℝ)) ^ D) ^ ((1 : ℝ) / D) :=
        Real.rpow_le_rpow hlognonneg hlog (by positivity)
      _ = 2 * (s : ℝ) := by
        rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 2 * (s : ℝ)) D]
        have hh : (D : ℝ) * ((1 : ℝ) / D) = 1 := by field_simp
        rw [hh, Real.rpow_one]
  have hexponent : (Real.log 2 / 4) *
      (Real.log (n : ℝ)) ^ ((1 : ℝ) / D) < (s : ℝ) * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_left hroot (show 0 ≤ Real.log 2 / 4 by positivity)
    nlinarith
  have htwoexp : Real.exp ((s : ℝ) * Real.log 2) = (2 : ℝ) ^ s := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hcount : (2 : ℝ) ^ s ≤ (Erdos322.representationCount k n : ℝ) := by
    exact_mod_cast hncount
  refine ⟨n, ?_, lt_of_lt_of_le hNs hnlow⟩
  exact (Real.exp_lt_exp.mpr hexponent).trans_le (htwoexp ▸ hcount)


end AllStretchGeneric322

