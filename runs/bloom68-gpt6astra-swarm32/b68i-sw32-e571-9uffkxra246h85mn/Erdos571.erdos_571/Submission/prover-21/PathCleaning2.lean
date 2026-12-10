import Submission.PathExtensions2

/-! Quantitative local-good-path counting with real-valued error bounds. -/

open Finset Fintype

namespace Erdos571.PathCounting

open GoodPaths24

variable {V : Type*} [Fintype V] (G : SimpleGraph V)
open scoped Classical

lemma card_not_locallyGood_le_uniform_bad_real (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (f : ℕ → ℕ) (hf0 : 1 ≤ f 0) (hf1 : 1 ≤ f 1) (L n : ℕ)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ k ∈ badLengths n L,
      ((badAdmissibleSequences G f k.val).card : ℝ) * (D : ℝ) ^ (n - k.val) ≤ B) :
    ((pathSequences G n \ locallyGoodSequences G f L n).card : ℝ) ≤
      (n + 1 : ℝ) ^ 2 * B := by
  classical
  have h := card_not_locallyGood_le_sum_bad G D hD f hf0 hf1 L n
  have hc : ((badLengths n L).card : ℝ) ≤ n + 1 := by
    exact_mod_cast (show (badLengths n L).card ≤ n + 1 from by
      simpa [badLengths] using
        (Finset.card_le_card (Finset.filter_subset
          (fun k : Fin (n + 1) => 2 ≤ k.val ∧ k.val ≤ L) Finset.univ)))
  calc
    _ ≤ ∑ k ∈ badLengths n L, ((n - k.val + 1 : ℕ) : ℝ) *
        (((badAdmissibleSequences G f k.val).card : ℝ) * (D : ℝ) ^ (n - k.val)) := by
      exact_mod_cast h
    _ ≤ ∑ _k ∈ badLengths n L, (n + 1 : ℝ) * B := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : ((n - k.val + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast (Nat.add_le_add_right (Nat.sub_le n k.val) 1)
      calc
        _ ≤ ((n - k.val + 1 : ℕ) : ℝ) * B := mul_le_mul_of_nonneg_left (hB k hk) (by positivity)
        _ ≤ (n + 1 : ℝ) * B := mul_le_mul_of_nonneg_right hk' hB0
    _ = ((badLengths n L).card : ℝ) * ((n + 1 : ℝ) * B) := by simp
    _ ≤ (n + 1 : ℝ) * ((n + 1 : ℝ) * B) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (n + 1 : ℝ) ^ 2 * B := by ring

/-- Bad admissible short paths costing at most half the greedy lower bound leave
at least half that lower bound in locally good long paths. -/
lemma twice_locallyGood_card_ge (d D : ℕ) {n : ℕ}
    (hdeg : ∀ v, d + (n + 1) ≤ G.degree v) (hD : ∀ v, G.degree v ≤ D)
    (f : ℕ → ℕ) (hf0 : 1 ≤ f 0) (hf1 : 1 ≤ f 1) (L : ℕ)
    (hB : ∀ k ∈ badLengths n L,
      ((badAdmissibleSequences G f k.val).card : ℝ) * (D : ℝ) ^ (n - k.val) ≤
        (Fintype.card V : ℝ) * (d : ℝ) ^ n / (2 * (n + 1 : ℝ) ^ 2)) :
    (Fintype.card V : ℝ) * (d : ℝ) ^ n ≤ 2 * (locallyGoodSequences G f L n).card := by
  classical
  have htotal : (Fintype.card V : ℝ) * (d : ℝ) ^ n ≤ (pathSequences G n).card := by
    rw [pathSequences_eq_paths]
    exact_mod_cast paths_card_lower G d n hdeg
  have hsub : locallyGoodSequences G f L n ⊆ pathSequences G n := by
    intro p hp
    exact mem_pathSequences.mpr (mem_locallyGoodSequences.mp hp).1
  have hc : ((pathSequences G n \ locallyGoodSequences G f L n).card : ℝ) +
      (locallyGoodSequences G f L n).card = (pathSequences G n).card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hbad := card_not_locallyGood_le_uniform_bad_real G D hD f hf0 hf1 L n
    ((Fintype.card V : ℝ) * (d : ℝ) ^ n / (2 * (n + 1 : ℝ) ^ 2)) (by positivity) hB
  have hn : (n + 1 : ℝ) ^ 2 ≠ 0 := by positivity
  have he : (n + 1 : ℝ) ^ 2 *
      ((Fintype.card V : ℝ) * (d : ℝ) ^ n / (2 * (n + 1 : ℝ) ^ 2)) =
      (Fintype.card V : ℝ) * (d : ℝ) ^ n / 2 := by
    field_simp
  rw [he] at hbad
  linarith


/-- Version normalized by the host's actual minimum degree. -/
lemma locallyGood_card_minDegree_lower (δ D : ℕ) {n : ℕ} (hδ : 2 * (n + 1) ≤ δ)
    (hdeg : ∀ v, δ ≤ G.degree v) (hD : ∀ v, G.degree v ≤ D)
    (f : ℕ → ℕ) (hf0 : 1 ≤ f 0) (hf1 : 1 ≤ f 1) (L : ℕ)
    (hB : ∀ k ∈ badLengths n L,
      ((badAdmissibleSequences G f k.val).card : ℝ) * (D : ℝ) ^ (n - k.val) ≤
        (Fintype.card V : ℝ) * (δ : ℝ) ^ n /
          ((2 : ℝ) ^ (n + 1) * (n + 1 : ℝ) ^ 2)) :
    (Fintype.card V : ℝ) * (δ : ℝ) ^ n ≤
      (2 : ℝ) ^ (n + 1) * (locallyGoodSequences G f L n).card := by
  classical
  let d := δ - (n + 1)
  have hd : ∀ v, d + (n + 1) ≤ G.degree v := by
    intro v
    have h := hdeg v
    dsimp [d]
    omega
  have hδd : (δ : ℝ) ≤ 2 * (d : ℝ) := by
    exact_mod_cast (show δ ≤ 2 * d from by dsimp [d]; omega)
  have hpow : (δ : ℝ) ^ n ≤ (2 : ℝ) ^ n * (d : ℝ) ^ n := by
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ δ) hδd n
  have hB' : ∀ k ∈ badLengths n L,
      ((badAdmissibleSequences G f k.val).card : ℝ) * (D : ℝ) ^ (n - k.val) ≤
        (Fintype.card V : ℝ) * (d : ℝ) ^ n / (2 * (n + 1 : ℝ) ^ 2) := by
    intro k hk
    apply (hB k hk).trans
    calc
      _ ≤ (Fintype.card V : ℝ) * ((2 : ℝ) ^ n * (d : ℝ) ^ n) /
          ((2 : ℝ) ^ (n + 1) * (n + 1 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp
  have hnice := twice_locallyGood_card_ge G d D hd hD f hf0 hf1 L hB'
  calc
    _ ≤ (Fintype.card V : ℝ) * ((2 : ℝ) ^ n * (d : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 : ℝ) ^ n * ((Fintype.card V : ℝ) * (d : ℝ) ^ n) := by ring
    _ ≤ (2 : ℝ) ^ n * (2 * (locallyGoodSequences G f L n).card) :=
      mul_le_mul_of_nonneg_left hnice (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- An explicit recursively usable error coefficient for a `K`-almost-regular host.
The threshold required for each bad short length is independent of the host size. -/
lemma locallyGood_card_lower_of_bad_fraction (δ K : ℕ) {n : ℕ} (hK : 1 ≤ K)
    (hδ : 2 * (n + 1) ≤ δ) (hdeg : ∀ v, δ ≤ G.degree v)
    (hD : ∀ v, G.degree v ≤ K * δ)
    (f : ℕ → ℕ) (hf0 : 1 ≤ f 0) (hf1 : 1 ≤ f 1) (L : ℕ)
    (hbad : ∀ k ∈ badLengths n L,
      ((badAdmissibleSequences G f k.val).card : ℝ) ≤
        (Fintype.card V : ℝ) * (δ : ℝ) ^ k.val /
          ((2 : ℝ) ^ (n + 1) * (n + 1 : ℝ) ^ 2 * (K : ℝ) ^ n)) :
    (Fintype.card V : ℝ) * (δ : ℝ) ^ n ≤
      (2 : ℝ) ^ (n + 1) * (locallyGoodSequences G f L n).card := by
  classical
  apply locallyGood_card_minDegree_lower G δ (K * δ) hδ hdeg hD f hf0 hf1 L
  intro k hk
  have hk' : k.val ≤ n := by have := k.isLt; omega
  have hsum : k.val + (n - k.val) = n := Nat.add_sub_of_le hk'
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpow : (K : ℝ) ^ (n - k.val) ≤ (K : ℝ) ^ n :=
    pow_le_pow_right₀ hK' (Nat.sub_le n k.val)
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  calc
    _ ≤ ((Fintype.card V : ℝ) * (δ : ℝ) ^ k.val /
          ((2 : ℝ) ^ (n + 1) * (n + 1 : ℝ) ^ 2 * (K : ℝ) ^ n)) *
        ((K * δ : ℕ) : ℝ) ^ (n - k.val) :=
      mul_le_mul_of_nonneg_right (hbad k hk) (by positivity)
    _ = ((Fintype.card V : ℝ) * (δ : ℝ) ^ n * (K : ℝ) ^ (n - k.val)) /
          ((2 : ℝ) ^ (n + 1) * (n + 1 : ℝ) ^ 2 * (K : ℝ) ^ n) := by
      rw [Nat.cast_mul, mul_pow]
      field_simp
      rw [mul_assoc, ← pow_add, hsum]
    _ ≤ ((Fintype.card V : ℝ) * (δ : ℝ) ^ n * (K : ℝ) ^ n) /
          ((2 : ℝ) ^ (n + 1) * (n + 1 : ℝ) ^ 2 * (K : ℝ) ^ n) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKpow (by positivity)) (by positivity)
    _ = _ := by field_simp

end Erdos571.PathCounting
