import Submission.PolylogGrowth322
import Submission.PrimeQuant322

/-!
# Partial quantitative growth in odd degrees

This uses ordinary primes and does not settle the positive-power conjecture.
-/

open Finset
open scoped BigOperators

namespace OddStretch322

/-- Every prime greater than an odd degree has a nonsingular zero:
`1^k + (-1)^k = 0`. -/
noncomputable def oddSeed (r p : ℕ) (hodd : Odd (r + 2))
    (hp : p.Prime) (hpk : r + 2 < p) : Polylog322.Seed p r where
  prime := hp
  notdvd := fun hd ↦ (Nat.not_dvd_of_pos_of_lt (by omega) hpk) hd
  tail := Fin.cons (p - 1) (fun _ ↦ 0)
  tail_lt := by
    intro i
    refine Fin.cases ?_ (fun _ ↦ ?_) i
    · simpa using Nat.sub_lt hp.pos (by omega : 0 < 1)
    · simpa using hp.pos
  seed_dvd := by
    have hsum : ∑ i : Fin (r + 1),
        (Fin.cons (p - 1) (fun _ ↦ 0) i) ^ (r + 2) = (p - 1) ^ (r + 2) := by
      rw [Fin.sum_univ_succ]
      simp
    rw [hsum]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]
      simp
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hcast, hodd.neg_one_pow, add_neg_cancel]

/-- The first `s` primes after index `k` give odd-degree seeds, bounded by a quadratic polynomial. -/
theorem odd_prime_family (k s C : ℕ) (hk : 2 ≤ k) (hodd : Odd k)
    (hC : ∀ s : ℕ, Nat.nth Nat.Prime s ≤ C * (s + 1) ^ 2) :
      ∃ p : Fin s → ℕ, Function.Injective p ∧
        (∀ i, Nonempty (Polylog322.Seed (p i) (k - 2))) ∧
        ∀ i, p i ≤ C * (k + s + 1) ^ 2 := by
  let p : Fin s → ℕ := fun i ↦ Nat.nth Nat.Prime (k + i.val)
  have hkr : k - 2 + 2 = k := by omega
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    have hi := (Nat.nth_injective Nat.infinite_setOfPred_prime) hij
    omega
  · intro i
    have hp : (p i).Prime := Nat.prime_nth_prime _
    have hgt : k < p i := by
      have hh := Nat.add_two_le_nth_prime (k + i.val)
      change k + i.val + 2 ≤ p i at hh
      omega
    exact ⟨oddSeed (k - 2) (p i) (by simpa [hkr] using hodd) hp (by omega)⟩
  · intro i
    calc
      p i ≤ C * (k + i.val + 1) ^ 2 := hC _
      _ ≤ C * (k + s + 1) ^ 2 := by gcongr; omega

/-- Combining one congruence seed at each of `s` small primes gives at
least `2^s` representations in an explicitly bounded interval. -/
theorem multiprime_double_growth {s : ℕ} (p : Fin s → ℕ) (r M : ℕ)
    (σ : ∀ i, Polylog322.Seed (p i) r) (hp : Function.Injective p)
    (hs : 0 < s) (hMpos : 0 < M) (hM : s ≤ M) (hsmall : ∀ i, p i ≤ M) :
    ∃ n, s ≤ n ∧
      n ≤ (r + 2) * (2 * (∏ i, p i) ^ ((r + 2) *
        (2 * ((r + 2) * 2 ^ (r + 2) + 1) * M ^ (r + 1)))) ^ (r + 2) ∧
      2 ^ s ≤ Erdos322.representationCount (r + 2) n := by
  classical
  let P := ∏ i, p i
  let H := (r + 2) * 2 ^ (r + 2) + 1
  let t := 2 * H * M ^ (r + 1)
  have hPpos : 0 < P := Finset.prod_pos (fun i _ ↦ (σ i).prime.pos)
  have hPgt : 1 < P := Polylog322.prime_product_gt_one p σ hs
  have hP : P ≤ M ^ s := by
    calc
      P ≤ ∏ _i : Fin s, M := Finset.prod_le_prod' (fun i _ ↦ hsmall i)
      _ = M ^ s := by simp
  have hpow : P ^ (r + 1) ≤ (M ^ (r + 1)) ^ s := by
    calc
      P ^ (r + 1) ≤ (M ^ s) ^ (r + 1) := Nat.pow_le_pow_left hP _
      _ = (M ^ (r + 1)) ^ s := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hHpos : 0 < H := by dsimp [H]; positivity
  have htp : 0 < t := by dsimp [t]; positivity
  have hHp : H ≤ H ^ s := Nat.le_self_pow (by omega) H
  have hPpowpos : 1 ≤ P ^ (r + 1) := Nat.one_le_pow _ _ hPpos
  have hcoef : (r + 2) * 2 ^ (r + 2) * P ^ (r + 1) + 1 ≤
      H * P ^ (r + 1) := by dsimp [H]; nlinarith
  have hprod : H * P ^ (r + 1) ≤ H ^ s * (M ^ (r + 1)) ^ s :=
    Nat.mul_le_mul hHp hpow
  have htwo : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by omega)
  have ht : ((r + 2) * 2 ^ (r + 2) * P ^ (r + 1) + 1) *
      ((2 ^ s - 1) + 1) ≤ t ^ s := by
    rw [Nat.sub_add_cancel htwo]
    calc
      _ ≤ (H * P ^ (r + 1)) * 2 ^ s := Nat.mul_le_mul_right _ hcoef
      _ ≤ (H ^ s * (M ^ (r + 1)) ^ s) * 2 ^ s := Nat.mul_le_mul_right _ hprod
      _ = t ^ s := by dsimp [t]; rw [mul_pow, mul_pow]; ring
  obtain ⟨n, hnlow, hnup, hncount⟩ :=
    Polylog322.multiprime_pigeonhole_bound p r t (2 ^ s - 1) σ hp htp ht
  have hMpow : M ≤ M ^ (r + 1) := Nat.le_self_pow (by omega) M
  have htge : s ≤ t := by dsimp [t]; nlinarith
  have hexp : t ≤ (r + 2) * t := by nlinarith
  have hq : t ≤ P ^ ((r + 2) * t) := by
    calc
      t ≤ P ^ t := (Nat.lt_pow_self hPgt).le
      _ ≤ P ^ ((r + 2) * t) := Nat.pow_le_pow_right hPpos hexp
  refine ⟨n, htge.trans (hq.trans hnlow), ?_, ?_⟩
  · simpa only [P, t, H] using hnup
  · omega

/-- A small-prime supply leads to a stretched-exponential quantitative bound.
The constants are deliberately coarse. -/
theorem odd_quantitative (k : ℕ) (hk : 2 ≤ k) (hodd : Odd k) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ s : ℕ, 1 ≤ s →
      ∃ n : ℕ, s ≤ n ∧ n ≤ 2 ^ ((s + D) ^ D) ∧
        2 ^ s ≤ Erdos322.representationCount k n := by
  classical
  obtain ⟨C, hCpos, hC⟩ := PrimeQuant322.nth_prime_le_quadratic
  let H : ℕ := k * 2 ^ k + 1
  let D : ℕ := C + 5 * k + 2 * H + 10
  have hD : 2 ≤ D := by dsimp [D]; omega
  refine ⟨D, hD, ?_⟩
  intro s hs
  let S := s + D
  let M := S ^ 3
  have hS3 : 3 ≤ S := by dsimp [S]; omega
  have hSpos : 0 < S := by omega
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hSD : D ≤ S := by dsimp [S]; omega
  have hCS : C ≤ S := by dsimp [D] at *; omega
  have hkS : k ≤ S := by dsimp [D] at *; omega
  have hksS : k + s + 1 ≤ S := by dsimp [S, D]; omega
  have h2H_S : 2 * H ≤ S := by dsimp [D] at *; omega
  have hexp_D : 3 * k + 6 ≤ D := by dsimp [D]; omega
  have hSM : S ≤ M := by dsimp [M]; exact Nat.le_self_pow (by decide) S
  have h2H_M : 2 * H ≤ M := h2H_S.trans hSM
  have hsM : s ≤ M := (show s ≤ S by dsimp [S]; omega).trans hSM
  obtain ⟨p, hp, hseed, hbound⟩ := odd_prime_family k s C hk hodd hC
  let σ : ∀ i, Polylog322.Seed (p i) (k - 2) := fun i ↦ Classical.choice (hseed i)
  have hsmall (i : Fin s) : p i ≤ M := by
    calc
      p i ≤ C * (k + s + 1) ^ 2 := hbound i
      _ ≤ S * S ^ 2 := Nat.mul_le_mul hCS (Nat.pow_le_pow_left hksS 2)
      _ = M := by dsimp [M]; ring
  let P := ∏ i, p i
  have hP : P ≤ M ^ s := by
    calc
      P ≤ ∏ _i : Fin s, M := Finset.prod_le_prod' (fun i _ ↦ hsmall i)
      _ = M ^ s := by simp
  have hS_pow : S ≤ 2 ^ S := Nat.le_of_lt Nat.lt_two_pow_self
  have hsS : s ≤ S := by dsimp [S]; omega
  have hsS_sq : s * S ≤ S * S := Nat.mul_le_mul_right S hsS
  have h3sq : 3 * (S * S) ≤ S * (S * S) := Nat.mul_le_mul_right _ hS3
  have hpexp : S * (3 * s) ≤ S ^ 3 := by nlinarith
  have hP2 : P ≤ 2 ^ (S ^ 3) := by
    calc
      P ≤ M ^ s := hP
      _ = S ^ (3 * s) := by dsimp [M]; rw [← pow_mul]
      _ ≤ (2 ^ S) ^ (3 * s) := Nat.pow_le_pow_left hS_pow _
      _ = 2 ^ (S * (3 * s)) := by rw [← pow_mul]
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
    multiprime_double_growth p (k - 2) M σ hp (by omega) hMpos hsM hsmall
  have hnup' : n ≤ k * (2 * P ^ (k * t)) ^ k := by
    simpa only [hkr, hkr1, P, t, H] using hnup
  have hncount' : 2 ^ s ≤ Erdos322.representationCount k n := by
    simpa only [hkr] using hncount
  have hpower : M * (k * t) ≤ S ^ (3 * k + 4) := by
    calc
      M * (k * t) ≤ S ^ 3 * (S * (S ^ 3) ^ k) :=
        Nat.mul_le_mul (by dsimp [M]; rfl) (Nat.mul_le_mul hkS (by simpa [M] using ht))
      _ = S ^ (3 * k + 4) := by
        rw [← pow_mul]
        calc
          S ^ 3 * (S * S ^ (3 * k)) = S ^ 3 * S ^ 1 * S ^ (3 * k) := by simp; ring
          _ = S ^ (3 * k + 4) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hq : P ^ (k * t) ≤ 2 ^ (S ^ (3 * k + 4)) := by
    calc
      P ^ (k * t) ≤ (2 ^ (S ^ 3)) ^ (k * t) := Nat.pow_le_pow_left hP2 _
      _ = 2 ^ (M * (k * t)) := by dsimp [M]; rw [← pow_mul]
      _ ≤ 2 ^ (S ^ (3 * k + 4)) := Nat.pow_le_pow_right (by omega) hpower
  let A := S ^ (3 * k + 4)
  have hApos : 1 ≤ A := Nat.one_le_pow _ _ hSpos
  have hSA : S ≤ S * A := Nat.le_mul_of_pos_right _ (by omega)
  have hkA : k * A ≤ S * A := Nat.mul_le_mul_right A hkS
  have h2k : 2 * k ≤ 2 * (S * A) := by omega
  have h3SA : 3 * (S * A) ≤ S * (S * A) := Nat.mul_le_mul_right _ hS3
  have hnumexp : k + k * (1 + A) ≤ S ^ (3 * k + 6) := by
    have heq : S ^ (3 * k + 6) = S * (S * A) := by
      dsimp [A]
      rw [show 3 * k + 6 = (3 * k + 4) + 2 by omega, pow_add, pow_two]
      ring
    rw [heq]
    nlinarith
  have hfinal : n ≤ 2 ^ (S ^ (3 * k + 6)) := by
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
      _ ≤ 2 ^ (S ^ (3 * k + 6)) := Nat.pow_le_pow_right (by omega) hnumexp
  refine ⟨n, hnlow, ?_, hncount'⟩
  calc
    n ≤ 2 ^ (S ^ (3 * k + 6)) := hfinal
    _ ≤ 2 ^ (S ^ D) := Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_right hSpos hexp_D)

/-- For every odd degree, the representation count exceeds a stretched
exponential in `log n` infinitely often. This is still subpolynomial in `n`. -/
theorem odd_stretched_growth (k : ℕ) (hk : 2 ≤ k) (hodd : Odd k) :
    ∃ D : ℕ, 0 < D ∧
      {n : ℕ | Real.exp ((Real.log 2 / 4) *
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / D)) <
        (Erdos322.representationCount k n : ℝ)}.Infinite := by
  obtain ⟨D, hD, hquant⟩ := odd_quantitative k hk hodd
  have hDpos : 0 < D := by omega
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hDpos
  refine ⟨D, hDpos, ?_⟩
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

end OddStretch322
