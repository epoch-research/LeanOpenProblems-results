import Submission.ReservoirLocal

/-!
# Sparse edge reservoir for dense retirement

This module exports both reservoir selection and the subgraph degree obstruction
`local_obstruction` from `ReservoirLocal`.

Use `t = 9800` and `q = ⌈s^(1/4800)⌉`. The counting inequality has slack because
`2*(4800+1) < t`. For sufficiently large `s`, the loss factor in the degrees is at
most `s^0.00022`, so that degrees `s^0.9999` give reservoir degrees `s^0.99968`.
-/

namespace EG.Reservoir
open Finset Filter
universe u

private theorem count_budget {s q t k : ℕ} (hs : s ≤ q^k) (hq : 0 < q)
    (ht : (k+1)*2+1 ≤ t) (hP : (2*t)^t < q) :
    (s*q)^(2*t) * (2*t)^(t*t) < q^(t*t) := by
  have hsq : s*q ≤ q^(k+1) := by simpa [pow_succ] using Nat.mul_le_mul_right q hs
  have h : (s*q)^2 * (2*t)^t < q^t := calc
    _ ≤ (q^(k+1))^2 * (2*t)^t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsq 2)
    _ < (q^(k+1))^2 * q := Nat.mul_lt_mul_of_pos_left hP (Nat.pow_pos (Nat.pow_pos hq))
    _ = q^((k+1)*2+1) := by rw [pow_succ q ((k+1)*2), pow_mul]
    _ ≤ q^t := Nat.pow_le_pow_right hq ht
  calc
    _ = ((s*q)^2 * (2*t)^t)^t := by rw [mul_pow ((s*q)^2) ((2*t)^t), ← pow_mul, ← pow_mul]
    _ < (q^t)^t := Nat.pow_lt_pow_left h (by omega)
    _ = _ := (pow_mul ..).symm

private theorem scales (t : ℕ) (ht : 9603 ≤ t) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, 1 ≤ s ∧ ∃ q : ℕ, 2*t ≤ q ∧
      (s*q)^(2*t) * (2*t)^(t*t) < q^(t*t) ∧ (q : ℝ) ≤ (s : ℝ)^(22/100000 : ℝ) := by
  have grow (a M : ℝ) (ha : 0 < a) : ∀ᶠ s : ℕ in atTop, M < (s : ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop M
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1,
    grow (1/4800) (((2*t)^t : ℕ) : ℝ) (by norm_num),
    grow (22/100000 - 1/4800) 2 (by norm_num)] with s hs hbig hslack
  let q := ⌈(s : ℝ)^(1/4800 : ℝ)⌉₊
  have hlo : (s : ℝ)^(1/4800 : ℝ) ≤ q := Nat.le_ceil _
  have hP : (2*t)^t < q := by exact_mod_cast hbig.trans_le hlo
  have hpal : 2*t ≤ q := (Nat.le_self_pow (by omega : t ≠ 0) _).trans hP.le
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hspos : 0 < (s : ℝ) := zero_lt_one.trans_le hs₁
  have hsq : s ≤ q^4800 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hspos.le _) hlo 4800
    rw [← Real.rpow_mul_natCast hspos.le] at h
    norm_num at h
    exact_mod_cast h
  refine ⟨hs, q, hpal, count_budget hsq (by omega) ht hP, ?_⟩
  calc
    (q : ℝ) ≤ 2 * (s : ℝ)^(1/4800 : ℝ) := Nat.ceil_le_two_mul
      ((by norm_num : (2 : ℝ)⁻¹ ≤ 1).trans (Real.one_le_rpow hs₁ (by norm_num)))
    _ ≤ (s : ℝ)^(22/100000 - 1/4800 : ℝ) * (s : ℝ)^(1/4800 : ℝ) :=
      mul_le_mul_of_nonneg_right hslack.le (Real.rpow_nonneg hspos.le _)
    _ = _ := by rw [← Real.rpow_add hspos, sub_add_cancel]

/-- Uniform in the vertex type, vertex set, edge set and high-degree set. Any output
exponent up to and including `0.99968` is available. -/
theorem exists_sparse_of_le (b : ℝ) (hb : b ≤ 99968/100000) :
    ∃ s₀ : ℕ, ∀ {V : Type u} [DecidableEq V] (W : Finset V) (E : ES V) (X : Finset V),
      s₀ ≤ W.card → On W E → X ⊆ W →
      (∀ x ∈ X, (W.card : ℝ)^(9999/10000 : ℝ) ≤ (nb W E x).card) →
      ∃ R ⊆ E, KttFree 9800 R ∧ ∀ x ∈ X, (W.card : ℝ)^b ≤ (nb W R x).card := by
  obtain ⟨s₀, hscale⟩ := scales 9800 (by decide)
  refine ⟨s₀, ?_⟩
  intro V _ W E X hW hOn _ hd
  obtain ⟨hs,q,hpal,hcount,hq⟩ := hscale W.card hW
  obtain ⟨R,hRE,hfree,hdeg⟩ := exists_discrete W E hOn q 9800 (by decide) hpal hcount
  have hs₁ : (1 : ℝ) ≤ W.card := by exact_mod_cast hs
  have hspos : (0 : ℝ) < W.card := zero_lt_one.trans_le hs₁
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2*9800) hpal)
  refine ⟨R,hRE,hfree,?_⟩
  intro x hx
  apply le_of_mul_le_mul_left (a := (q : ℝ)) _ hqpos
  calc
    (q : ℝ) * (W.card : ℝ)^b ≤ (W.card : ℝ)^(22/100000 : ℝ) * (W.card : ℝ)^b :=
      mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hspos.le b)
    _ = (W.card : ℝ)^(22/100000 + b : ℝ) := (Real.rpow_add hspos ..).symm
    _ ≤ (W.card : ℝ)^(9999/10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs₁ (by linarith)
    _ ≤ (nb W E x).card := hd x hx
    _ ≤ _ := by exact_mod_cast hdeg x

/-- The sparse reservoir at the dense-retirement degree threshold `0.9996`. -/
theorem exists_sparse :
    ∃ s₀ : ℕ, ∀ {V : Type u} [DecidableEq V] (W : Finset V) (E : ES V) (X : Finset V),
      s₀ ≤ W.card → On W E → X ⊆ W →
      (∀ x ∈ X, (W.card : ℝ)^(9999/10000 : ℝ) ≤ (nb W E x).card) →
      ∃ R ⊆ E, KttFree 9800 R ∧
        ∀ x ∈ X, (W.card : ℝ)^(9996/10000 : ℝ) ≤ (nb W R x).card :=
  exists_sparse_of_le _ (by norm_num)

end EG.Reservoir
