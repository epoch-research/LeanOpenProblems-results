import FormalConjecturesUtil
import Submission.Basic
import Submission.Buchstab
import Submission.Mertens
import Submission.Sieve

/-!
# Erdős Problem 970

*References:*
- [erdosproblems.com/970](https://www.erdosproblems.com/970)
- [FGKMT18] Ford, Kevin and Green, Ben and Konyagin, Sergei and Maynard, James and Tao, Terence,
  *Long gaps between primes*. J. Amer. Math. Soc. (2018), 65-105.
- [Iw78] Iwaniec, Henryk, *On the problem of {J}acobsthal*. Demonstratio Math. (1978), 225--231.
-/

namespace Erdos970

/--
`IsJacobsthalBound k m` says that every interval of `m` consecutive integers contains an
integer coprime to every positive natural number having at most `k` distinct prime factors.
-/
def IsJacobsthalBound (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n

/--
Jacobsthal's function, uniformly parametrized by the maximum number of distinct prime factors.
-/
noncomputable def jacobsthalFunction (k : ℕ) : ℕ :=
  sInf {m : ℕ | IsJacobsthalBound k m}

open scoped BigOperators

lemma jacobsthalFunction_le_of_isJacobsthalBound {k m : ℕ} (h : IsJacobsthalBound k m) :
    jacobsthalFunction k ≤ m :=
  Nat.sInf_le h

lemma isJacobsthalBound_jacobsthalTower (k : ℕ) :
    IsJacobsthalBound k (jacobsthalTower k (k + 1)) :=
  jacobsthalTower_bound k

theorem erdos_970_of_large_k (K₀ C₀ : ℕ)
    (hlarge : ∀ k : ℕ, K₀ ≤ k → IsJacobsthalBound k (C₀ * k ^ 2)) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_quad_bound_of_large_k K₀ C₀ hlarge
  refine ⟨(C : ℝ), by exact_mod_cast hC_pos, fun k hk => ?_⟩
  obtain ⟨m, hm_le, hm_bound⟩ := hC k hk
  have hle : jacobsthalFunction k ≤ C * k ^ 2 :=
    le_trans (Nat.sInf_le hm_bound) hm_le
  exact_mod_cast hle

theorem erdos_970_of_depth3_sieve (K₀ C₁ : ℕ) (hK₀ : 1 ≤ K₀)
    (Z₀ z : ℕ → ℕ) (z₁ : ℕ → ℕ → ℕ) (z₃ : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hZ₀ : ∀ k, K₀ ≤ k → 2 ≤ Z₀ k)
    (hle : ∀ k, K₀ ≤ k → Z₀ k ≤ z k)
    (hz₁_low : ∀ k, K₀ ≤ k → ∀ p₁ ∈ oddPrimesIn (Z₀ k) (z k), Z₀ k ≤ z₁ k p₁)
    (hz₁_high : ∀ k, K₀ ≤ k → ∀ p₁ ∈ oddPrimesIn (Z₀ k) (z k), z₁ k p₁ ≤ p₁ - 1)
    (hz₃_low : ∀ k, K₀ ≤ k → ∀ p₁ ∈ oddPrimesIn (Z₀ k) (z k),
      ∀ p₂ ∈ oddPrimesIn (Z₀ k) (z₁ k p₁), ∀ p₃ ∈ oddPrimesIn (Z₀ k) (p₂ - 1),
        2 ≤ z₃ k p₁ p₂ p₃)
    (hz₃_high : ∀ k, K₀ ≤ k → ∀ p₁ ∈ oddPrimesIn (Z₀ k) (z k),
      ∀ p₂ ∈ oddPrimesIn (Z₀ k) (z₁ k p₁), ∀ p₃ ∈ oddPrimesIn (Z₀ k) (p₂ - 1),
        z₃ k p₁ p₂ p₃ ≤ p₃ - 1)
    (hmain : ∀ k, K₀ ≤ k →
      (k : ℝ) * (((C₁ * k ^ 2 : ℕ) : ℝ) * oddEulerProd (Z₀ k) / (z k : ℝ) + (2 : ℝ) ^ (Z₀ k - 2)) +
      ((2 : ℝ) ^ (Z₀ k - 2) +
        ∑ _p₁ ∈ oddPrimesIn (Z₀ k) (z k), (2 : ℝ) ^ (Z₀ k - 2) +
        ∑ p₁ ∈ oddPrimesIn (Z₀ k) (z k), ∑ _p₂ ∈ oddPrimesIn (Z₀ k) (z₁ k p₁), (2 : ℝ) ^ (Z₀ k - 2) +
        ∑ p₁ ∈ oddPrimesIn (Z₀ k) (z k), ∑ p₂ ∈ oddPrimesIn (Z₀ k) (z₁ k p₁),
          ∑ p₃ ∈ oddPrimesIn (Z₀ k) (p₂ - 1), (2 : ℝ) ^ (z₃ k p₁ p₂ p₃ - 2)) <
      ((C₁ * k ^ 2 : ℕ) : ℝ) *
        (oddEulerProd (z k) -
          ∑ p₁ ∈ oddPrimesIn (Z₀ k) (z k), (oddEulerProd (z₁ k p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) -
          ∑ p₁ ∈ oddPrimesIn (Z₀ k) (z k), ∑ p₂ ∈ oddPrimesIn (Z₀ k) (z₁ k p₁),
            ∑ p₃ ∈ oddPrimesIn (Z₀ k) (p₂ - 1),
              (oddEulerProd (z₃ k p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) / ((p₁ * p₂ * p₃ : ℕ) : ℝ))) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_quad_bound_of_depth3_sieve K₀ C₁ hK₀
    Z₀ z z₁ z₃ hZ₀ hle hz₁_low hz₁_high hz₃_low hz₃_high hmain
  refine ⟨(C : ℝ), by exact_mod_cast hC_pos, fun k hk => ?_⟩
  obtain ⟨m, hm_le, hm_bound⟩ := hC k hk
  have hjac_le : jacobsthalFunction k ≤ C * k ^ 2 :=
    le_trans (Nat.sInf_le hm_bound) hm_le
  exact_mod_cast hjac_le

/-- Concrete smooth cutoff `Z₀(k) = max 2 (⌊log₂ k⌋ / 10)`. -/
def Z₀_param (k : ℕ) : ℕ :=
  max 2 (Nat.log 2 k / 10)

/-- Concrete sieve target `z(k) = max (Z₀(k)) (k * ⌊log₂ k⌋)`. -/
def z_param (k : ℕ) : ℕ :=
  max (Z₀_param k) (k * Nat.log 2 k)

/-- Concrete Depth-1 Buchstab cutoff `z₁(k, p₁)`. -/
def z₁_param (k p₁ : ℕ) : ℕ :=
  max (Z₀_param k) (min (p₁ - 1) (Nat.sqrt ((z_param k) ^ 2 / p₁)))

/-- Concrete Depth-3 Buchstab cutoff `z₃(k, p₁, p₂, p₃)`. -/
def z₃_param (k _p₁ _p₂ p₃ : ℕ) : ℕ :=
  max 2 (min (p₃ - 1) (Z₀_param k))

lemma two_le_Z₀_param (k : ℕ) : 2 ≤ Z₀_param k :=
  le_max_left 2 _

lemma Z₀_param_le_z_param (k : ℕ) : Z₀_param k ≤ z_param k :=
  le_max_left _ _

lemma Z₀_param_le_z₁_param (k p₁ : ℕ) : Z₀_param k ≤ z₁_param k p₁ :=
  le_max_left _ _

lemma z₁_param_le_pred {k p₁ : ℕ} (hp₁ : p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k)) :
    z₁_param k p₁ ≤ p₁ - 1 := by
  have hgt : Z₀_param k < p₁ := (mem_oddPrimesIn.mp hp₁).1
  exact max_le (by omega) (min_le_left _ _)

lemma two_le_z₃_param (k p₁ p₂ p₃ : ℕ) : 2 ≤ z₃_param k p₁ p₂ p₃ :=
  le_max_left 2 _

lemma z₃_param_le_pred {k p₁ p₂ p₃ : ℕ} (hp₃ : p₃ ∈ oddPrimesIn (Z₀_param k) (p₂ - 1)) :
    z₃_param k p₁ p₂ p₃ ≤ p₃ - 1 := by
  have hgt : Z₀_param k < p₃ := (mem_oddPrimesIn.mp hp₃).1
  have hZ₀ : 2 ≤ Z₀_param k := two_le_Z₀_param k
  exact max_le (by omega) (min_le_left _ _)

lemma z₃_param_le_Z₀_param (k p₁ p₂ p₃ : ℕ) :
    z₃_param k p₁ p₂ p₃ ≤ Z₀_param k :=
  max_le (two_le_Z₀_param k) (min_le_right _ _)

lemma rem_param_le (k : ℕ) :
    (2 : ℝ) ^ (Z₀_param k - 2) +
      ∑ _p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k), (2 : ℝ) ^ (Z₀_param k - 2) +
      ∑ p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k),
        ∑ _p₂ ∈ oddPrimesIn (Z₀_param k) (z₁_param k p₁), (2 : ℝ) ^ (Z₀_param k - 2) +
      ∑ p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k),
        ∑ p₂ ∈ oddPrimesIn (Z₀_param k) (z₁_param k p₁),
          ∑ p₃ ∈ oddPrimesIn (Z₀_param k) (p₂ - 1), (2 : ℝ) ^ (z₃_param k p₁ p₂ p₃ - 2) ≤
    (1 + (z_param k : ℝ) + ∑ p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k), (z₁_param k p₁ : ℝ) +
      ∑ p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k), (z₁_param k p₁ : ℝ) ^ 2) *
      (2 : ℝ) ^ (Z₀_param k - 2) := by
  have h := depth3_remainder_le (Z₀ := Z₀_param k) (z := z_param k) (Z_max := Z₀_param k)
    (z₁_param k) (z₃_param k) (fun p₁ _ p₂ _ p₃ _ => z₃_param_le_Z₀_param k p₁ p₂ p₃)
  linarith

lemma z₁_param_le_z_param {k p₁ : ℕ} (hp₁ : p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k)) :
    z₁_param k p₁ ≤ z_param k := by
  have h1 : z₁_param k p₁ ≤ p₁ - 1 := z₁_param_le_pred hp₁
  have h2 : p₁ ≤ z_param k := (mem_oddPrimesIn.mp hp₁).2.1
  omega

lemma sum_z₁_param_le (k : ℕ) :
    ∑ p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k), (z₁_param k p₁ : ℝ) ≤ (z_param k : ℝ) ^ 2 := by
  calc ∑ p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k), (z₁_param k p₁ : ℝ)
      ≤ ∑ _p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k), (z_param k : ℝ) := by
        apply Finset.sum_le_sum
        intro p₁ hp₁
        exact_mod_cast z₁_param_le_z_param hp₁
    _ = ((oddPrimesIn (Z₀_param k) (z_param k)).card : ℝ) * (z_param k : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (z_param k : ℝ) * (z_param k : ℝ) := by
        have hcard : ((oddPrimesIn (Z₀_param k) (z_param k)).card : ℝ) ≤ (z_param k : ℝ) := by
          exact_mod_cast card_oddPrimesIn_le (Z₀_param k) (z_param k)
        exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)
    _ = (z_param k : ℝ) ^ 2 := by ring

lemma sum_z₁_param_sq_le (k : ℕ) :
    ∑ p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k), (z₁_param k p₁ : ℝ) ^ 2 ≤ (z_param k : ℝ) ^ 3 := by
  calc ∑ p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k), (z₁_param k p₁ : ℝ) ^ 2
      ≤ ∑ _p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k), (z_param k : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro p₁ hp₁
        have hle : (z₁_param k p₁ : ℝ) ≤ (z_param k : ℝ) := by
          exact_mod_cast z₁_param_le_z_param hp₁
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
    _ = ((oddPrimesIn (Z₀_param k) (z_param k)).card : ℝ) * (z_param k : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (z_param k : ℝ) * (z_param k : ℝ) ^ 2 := by
        have hcard : ((oddPrimesIn (Z₀_param k) (z_param k)).card : ℝ) ≤ (z_param k : ℝ) := by
          exact_mod_cast card_oddPrimesIn_le (Z₀_param k) (z_param k)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (z_param k : ℝ) ^ 3 := by ring

lemma rem_param_cubic_le (k : ℕ) :
    (2 : ℝ) ^ (Z₀_param k - 2) +
      ∑ _p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k), (2 : ℝ) ^ (Z₀_param k - 2) +
      ∑ p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k),
        ∑ _p₂ ∈ oddPrimesIn (Z₀_param k) (z₁_param k p₁), (2 : ℝ) ^ (Z₀_param k - 2) +
      ∑ p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k),
        ∑ p₂ ∈ oddPrimesIn (Z₀_param k) (z₁_param k p₁),
          ∑ p₃ ∈ oddPrimesIn (Z₀_param k) (p₂ - 1), (2 : ℝ) ^ (z₃_param k p₁ p₂ p₃ - 2) ≤
    (1 + (z_param k : ℝ) + (z_param k : ℝ) ^ 2 + (z_param k : ℝ) ^ 3) *
      (2 : ℝ) ^ (Z₀_param k - 2) := by
  have hrem := rem_param_le k
  have h1 := sum_z₁_param_le k
  have h2 := sum_z₁_param_sq_le k
  have hsum : 1 + (z_param k : ℝ) + ∑ p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k), (z₁_param k p₁ : ℝ) +
      ∑ p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k), (z₁_param k p₁ : ℝ) ^ 2 ≤
      1 + (z_param k : ℝ) + (z_param k : ℝ) ^ 2 + (z_param k : ℝ) ^ 3 := by linarith
  exact le_trans hrem (mul_le_mul_of_nonneg_right hsum (by positivity))

/--
Let $h(k)$ be Jacobsthal's function, defined to as the minimal $m$ such that, if $n$ has at most $k$ prime factors, then in any set of $m$ consecutive integers there exists an integer coprime to $n$. Determine the order of magnitude of $h(k)$. In particular, is it true that $$h(k) \ll k^2?$$
-/
theorem erdos_970 : 
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  have hmain : ∃ K₀ C₁ : ℕ, 1 ≤ K₀ ∧ ∀ k, K₀ ≤ k →
      (k : ℝ) * (((C₁ * k ^ 2 : ℕ) : ℝ) * oddEulerProd (Z₀_param k) / (z_param k : ℝ) +
        (2 : ℝ) ^ (Z₀_param k - 2)) +
      ((2 : ℝ) ^ (Z₀_param k - 2) +
        ∑ _p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k), (2 : ℝ) ^ (Z₀_param k - 2) +
        ∑ p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k),
          ∑ _p₂ ∈ oddPrimesIn (Z₀_param k) (z₁_param k p₁), (2 : ℝ) ^ (Z₀_param k - 2) +
        ∑ p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k),
          ∑ p₂ ∈ oddPrimesIn (Z₀_param k) (z₁_param k p₁),
            ∑ p₃ ∈ oddPrimesIn (Z₀_param k) (p₂ - 1), (2 : ℝ) ^ (z₃_param k p₁ p₂ p₃ - 2)) <
      ((C₁ * k ^ 2 : ℕ) : ℝ) *
        (oddEulerProd (z_param k) -
          ∑ p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k),
            (oddEulerProd (z₁_param k p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) -
          ∑ p₁ ∈ oddPrimesIn (Z₀_param k) (z_param k),
            ∑ p₂ ∈ oddPrimesIn (Z₀_param k) (z₁_param k p₁),
              ∑ p₃ ∈ oddPrimesIn (Z₀_param k) (p₂ - 1),
                (oddEulerProd (z₃_param k p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) /
                  ((p₁ * p₂ * p₃ : ℕ) : ℝ)) := by
    sorry
  obtain ⟨K₀, C₁, hK₀, hmain'⟩ := hmain
  exact erdos_970_of_depth3_sieve K₀ C₁ hK₀ Z₀_param z_param z₁_param z₃_param
    (fun k _ => two_le_Z₀_param k)
    (fun k _ => Z₀_param_le_z_param k)
    (fun k _ p₁ _ => Z₀_param_le_z₁_param k p₁)
    (fun k _ p₁ hp₁ => z₁_param_le_pred hp₁)
    (fun k _ p₁ _ p₂ _ p₃ _ => two_le_z₃_param k p₁ p₂ p₃)
    (fun k _ _ _ _ _ _ hp₃ => z₃_param_le_pred hp₃)
    hmain'

end Erdos970

theorem Erdos970.erdos_970.disproof : ¬ (type_of% @Erdos970.erdos_970) := sorry
