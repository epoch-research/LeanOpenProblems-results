import Mathlib

/-!
# Choosing the scales

For length `K*n`, we will color the interval up to `(2^n)^(p*D)`.
Given a target exponent `A`, the sparse recoloring uses each color with probability `1/T`,
where `T` need only depend on `A`. This deals with the union bound on *all* progressions
for the base coloring, since the ones we have to protect have a positive fraction of each
color. We can now take `K` large relative to `D` so the other union bound, over *codes*,
works even with the small success probability `1/T^125` per trial. The dimension `D = p²`
keeps the exponent in the number of codes linear in `D`.
-/

namespace E138
open Filter

namespace Scales

/-- The probability that a packing of one set of at most 125 labels fails to supply
a prescribed color is at most this value. -/
noncomputable def miss (T : ℕ) := 1 - ((T : ℝ)⁻¹)^125

lemma miss_range {T : ℕ} (hT : 2 ≤ T) : 0 ≤ miss T ∧ miss T < 1 := by
  have ht : 1 ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  unfold miss
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)),
    sub_lt_self _ (by positivity)⟩

lemma small_power {r : ℝ} {m : ℕ} (hr : 0 ≤ r) (hs : r ≤ 1/8) (hm : 0 < m) :
    2 * r^m ≤ 1/4 := by
  linarith [pow_le_of_le_one hr (by linarith) hm.ne']

variable {A T H D n p K : ℕ}

lemma all_paths {u : ℕ} (hH : 0 < H) (hD : 0 < D) (hn : 0 < n)
    (hT : (2 : ℝ)^(256*A) * (T : ℝ)⁻¹ ≤ 1/8)
    (hp : p = 128*A*H) (hK : K = 64*(H*D)) (hu : u ≤ (((2^n)^p)^D)^2) :
    2 * (u : ℝ) * ((T : ℝ)⁻¹)^((K*n)/64) ≤ 1/4 := by
  have hsize : (u : ℝ) ≤ ((2 : ℝ)^(256*A))^(H*D*n) := by
    have heq : (((2^n)^p)^D)^2 = ((2 : ℕ)^(256*A))^(H*D*n) := by
      simp only [← pow_mul, hp]
      congr 1
      ring
    exact_mod_cast hu.trans_eq heq
  rw [hK, Nat.mul_assoc 64, Nat.mul_div_cancel_left _ (by decide : 0 < 64)]
  calc
    _ ≤ 2 * ((2 : ℝ)^(256*A))^(H*D*n) * ((T : ℝ)⁻¹)^(H*D*n) := by gcongr
    _ ≤ 1/4 := by
      rw [mul_assoc, ← mul_pow]
      exact small_power (by positivity) hT (by positivity)

lemma short_codes {v : ℕ} (hD : 0 < D) (hn : 0 < n)
    (hT : 2 ≤ T) (hH : (2 : ℝ)^106 * (miss T)^H ≤ 1/8)
    (hp : D = p^2) (hK : K = 64*(H*D)) (hv : v ≤ 2^(n*(3*(D+1)+100*p^2))) :
    2 * (v : ℝ) * (miss T)^((K*n)/2) ≤ 1/4 := by
  obtain ⟨hpos, hlt⟩ := miss_range hT
  have hsize : (v : ℝ) ≤ ((2 : ℝ)^106)^(D*n) := by
    have he : n*(3*(D+1)+100*p^2) ≤ 106*(D*n) := calc
      _ ≤ n*(106*D) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
    rw [← pow_mul]
    exact_mod_cast hv.trans (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  have hcnt : H*(D*n) ≤ (K*n)/2 := by
    rw [Nat.le_div_iff_mul_le (by decide), hK]
    nlinarith [show 0 ≤ H*D*n by positivity]
  calc
    _ ≤ 2 * ((2 : ℝ)^106)^(D*n) * (miss T)^(H*(D*n)) :=
      mul_le_mul (by gcongr) (pow_le_pow_of_le_one hpos hlt.le hcnt) (by positivity) (by positivity)
    _ ≤ 1/4 := by
      rw [pow_mul (miss T), mul_assoc, ← mul_pow]
      exact small_power (by positivity) hH (by positivity)

end Scales

open Scales

theorem choose_scales {A : ℕ} (hA : 0 < A) :
    ∃ D p K T : ℕ, 0 < p ∧ 100000*(D+1) ≤ K ∧ 2 ≤ T ∧ p*D = 2*A*K ∧
      ∀ n : ℕ, 0 < n → ∀ u v : ℕ,
        u ≤ (((2^n)^p)^D)^2 → v ≤ 2^(n*(3*(D+1)+100*p^2)) →
        2 * (u : ℝ) * ((T : ℝ)⁻¹)^((K*n)/64) +
          2 * (v : ℝ) * (1 - ((T : ℝ)⁻¹)^125)^((K*n)/2) < 1 := by
  obtain ⟨T, hT⟩ := exists_nat_ge (8 * (2 : ℝ)^(256*A))
  have ht : (2 : ℝ) ≤ T := by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 256*A)]
  have ht' : 2 ≤ T := by exact_mod_cast ht
  have hratio : (2 : ℝ)^(256*A) * (T : ℝ)⁻¹ ≤ 1/8 := by
    rw [mul_inv_le_iff₀ (by linarith)]
    linarith
  obtain ⟨h₀, h₁⟩ := miss_range ht'
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).const_mul ((2 : ℝ)^106)
  rw [mul_zero] at he
  obtain ⟨H, hH, hm⟩ := ((eventually_ge_atTop 100000).and
    (he.eventually_lt_const (by norm_num : (0 : ℝ) < 1/8))).exists
  have hH' : 0 < H := by omega
  let p := 128*A*H
  let D := p^2
  let K := 64*(H*D)
  have hp : 0 < p := by unfold p; positivity
  have hD : 0 < D := by unfold D; positivity
  have hK : 100000*(D+1) ≤ K := by
    unfold K
    have h := Nat.mul_le_mul_right D hH
    omega
  refine ⟨D, p, K, T, hp, hK, ht', ?_, ?_⟩
  · unfold K p
    ring
  intro n hn u v hu hv
  have hm' : (2:ℝ)^106 * (miss T)^H ≤ 1/8 := hm.le
  have h₁ := all_paths hH' hD hn hratio (p := p) (K := K) rfl rfl hu
  have h₂ := short_codes hD hn ht' hm' (p := p) (K := K) rfl rfl hv
  exact (add_le_add h₁ h₂).trans_lt (by norm_num)

end E138
