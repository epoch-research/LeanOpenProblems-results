import Mathlib
import Submission.Proof.PaletteScheme20

/-! Uniform scalar bounds for descending square-root blocks in a finite Brun sieve. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.ScalarBlock2
open Finset Filter

/-- Uniform in all finite sets of block indices, hence also in a terminal index.
Use `C = 1` or `C = Real.exp (2*A)`; `σ` can vary with the block. -/
theorem factorial_tail {A C ε : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ (s : Finset ℕ) (σ : ℕ → ℝ),
      (∀ j ∈ s, 0 ≤ σ j ∧ σ j ≤ A) →
      C * (∑ j ∈ s, σ j ^ (2*(k+j)+1) / (2*(k+j)+1).factorial) < ε := by
  let f (i : ℕ) : ℝ := C * (A ^ (2*i+1) / (2*i+1).factorial)
  have hi : Function.Injective (fun i : ℕ ↦ 2*i+1) := by intro i j h; dsimp at h; omega
  have hf : Summable f := ((Real.summable_pow_div_factorial A).comp_injective hi).mul_left C
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_sum_nat_add f).eventually_lt_const hε)
  refine ⟨K, fun k hk s σ hσ ↦ ?_⟩
  rw [mul_sum]
  apply lt_of_le_of_lt _ (hK k hk)
  refine (sum_le_sum fun j hj ↦ ?_).trans (((summable_nat_add_iff k).2 hf).sum_le_tsum s
    (fun j _ ↦ by dsimp [f]; positivity))
  dsimp [f]; rw [Nat.add_comm j k]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (hσ j hj).1 (hσ j hj).2 _) (by positivity)) hC

/-- Exact finite geometric budget; the omitted tail term is nonnegative. -/
theorem level_eq (k M : ℕ) :
    (∑ j ∈ range M, (1/2 : ℝ)^j * ((2*(k+j)+1 : ℕ) : ℝ)) =
      4*(k:ℝ)+6 - (1/2 : ℝ)^M * (4*((k+M : ℕ):ℝ)+6) := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih, pow_succ]; push_cast; ring

theorem level_le (k M : ℕ) :
    (∑ j ∈ range M, (1/2 : ℝ)^j * ((2*(k+j)+1 : ℕ) : ℝ)) ≤ 4*(k:ℝ)+6 := by
  rw [level_eq]; exact sub_le_self _ (by positivity)

/-- Distinct primes with pairwise products exceeding N have disjoint sets of
positive multiples up to N. This gives a reciprocal-sum cap without Mertens. -/
theorem recip_le_two (P : Finset ℕ) (N : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ N)
    (hh : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → N < p*q) :
    (∑ p ∈ P, 1/(p:ℝ)) ≤ 2 := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨p₀, h₀⟩
  · simp
  have hN : 0 < (N:ℝ) := by exact_mod_cast (hp p₀ h₀).1.pos.trans_le (hp p₀ h₀).2
  let B (p : ℕ) := (Ioc 0 N).filter fun t ↦ p ∣ t
  have hd : (P : Set ℕ).PairwiseDisjoint B := by
    intro p hp' q hq' hne
    apply disjoint_left.2
    intro n hn hn'
    obtain ⟨hnN, hpn⟩ := mem_filter.1 hn
    obtain ⟨hn0, hnle⟩ := mem_Ioc.1 hnN
    have hc := (Nat.coprime_primes (hp p hp').1 (hp q hq').1).2 hne
    exact ((hh p hp' q hq' hne).not_ge) <| (Nat.le_of_dvd hn0 <|
      hc.mul_dvd_of_dvd_of_dvd hpn (mem_filter.1 hn').2).trans hnle
  have hs : P.biUnion B ⊆ Ioc 0 N := biUnion_subset_iff_forall_subset.2
    fun p _ ↦ filter_subset _ _
  have hc := card_le_card hs
  rw [card_biUnion hd, Nat.card_Ioc, Nat.sub_zero] at hc
  dsimp [B] at hc
  simp only [Nat.Ioc_filter_dvd_card_eq_div] at hc
  have hsum : (∑ p ∈ P, ((N / p : ℕ) : ℝ)) ≤ N := by exact_mod_cast hc
  apply (mul_le_mul_iff_right₀ hN).1
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, 2*((N/p : ℕ):ℝ) := by
      apply sum_le_sum; intro p h
      have hpos := (hp p h).1.pos
      have hflo := Nat.div_pos (hp p h).2 hpos
      have hq : N ≤ 2*(N/p)*p := by
        have hr := Nat.mod_lt N hpos
        have he := Nat.div_add_mod N p
        nlinarith [Nat.mul_le_mul_left p hflo]
      rw [mul_one_div, div_le_iff₀ (by exact_mod_cast hpos)]
      exact_mod_cast hq
    _ ≤ _ := by rw [← mul_sum]; linarith

/-- Primes in `(u,u²]`, with arbitrary omissions. -/
theorem square_recp (u : ℝ) (hu : 0 ≤ u) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ u < p ∧ (p:ℝ) ≤ u^2) :
    (∑ p ∈ P, 1/(p:ℝ)) ≤ 2 := by
  apply recip_le_two P ⌊u^2⌋₊ (fun p h ↦ ⟨(hp p h).1, Nat.le_floor (hp p h).2.2⟩)
  intro p hp' q hq' _
  have h := mul_le_mul_of_nonneg_left (hp q hq').2.1.le hu
  have h' := mul_lt_mul_of_pos_right (hp p hp').2.1 (hu.trans_lt (hp q hq').2.1)
  have hle := Nat.floor_le (sq_nonneg u)
  have : (⌊u^2⌋₊ : ℝ) < (p:ℝ)*q := by nlinarith
  exact_mod_cast this

/-- Dyadic log-price form of the block reciprocal cap, valid down to the last block. -/
theorem block_recp (y : ℝ) (hy : 0 ≤ y) (j : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ y^((1/2 : ℝ)^(j+1)) < p ∧ (p:ℝ) ≤ y^((1/2 : ℝ)^j)) :
    (∑ p ∈ P, 1/(p:ℝ)) ≤ 2 := by
  have he : (y^((1/2 : ℝ)^(j+1)))^2 = y^((1/2 : ℝ)^j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy, pow_succ]; congr 1; push_cast; ring
  exact square_recp _ (Real.rpow_nonneg hy _) P fun p h ↦
    ⟨(hp p h).1, (hp p h).2.1, he.symm ▸ (hp p h).2.2⟩

end Erdos970.ScalarBlock2
