import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66.Signing

open Finset Real

private def ε (b : Bool) : ℝ := if b then -1 else 1

@[simp] private theorem ε_xor (a b : Bool) : ε (a ^^ b) = ε a * ε b := by
  cases a <;> cases b <;> norm_num [ε]


private theorem moment_linear {V : Type*} [Fintype V] [DecidableEq V] (a : V → ℝ) (t : ℝ) :
    ∑ x : V → Bool, exp (t * ∑ u, a u * ε (x u)) ≤
      Fintype.card (V → Bool) * exp (t ^ 2 / 2 * ∑ u, a u ^ 2) := by
  classical
  have h (y : ℝ) : (∑ b : Bool, exp (y * ε b)) ≤ 2 * exp (y ^ 2 / 2) := by
    rw [Fintype.sum_bool]
    have hc := cosh_le_exp_half_sq y
    rw [cosh_eq] at hc
    simp [ε]
    linarith
  calc
    _ = ∑ x : V → Bool, ∏ u, exp ((t * a u) * ε (x u)) := by
      simp_rw [Finset.mul_sum, ← mul_assoc, Real.exp_sum]
    _ = ∏ u, ∑ b : Bool, exp ((t * a u) * ε b) := (Fintype.prod_sum (fun (u : V) (b : Bool) ↦ exp (t * a u * ε b))).symm
    _ ≤ ∏ u, 2 * exp ((t * a u) ^ 2 / 2) := Finset.prod_le_prod
      (fun u _ ↦ Finset.sum_nonneg (fun b _ ↦ (exp_pos _).le)) (fun u _ ↦ h _)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← exp_sum, Finset.mul_sum]
      simp only [prod_const, card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat]
      congr 2
      apply Finset.sum_congr rfl
      intro u _
      ring

private theorem moment {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V) (v : V → V)
    (hv : ∀ u ∈ s, v u ∉ s) (a : V → ℝ) (t : ℝ) :
    ∑ x : V → Bool, exp (t * ∑ u ∈ s, a u * ε (x u) * ε (x (v u))) ≤
      Fintype.card (V → Bool) * exp (t ^ 2 / 2 * ∑ u ∈ s, a u ^ 2) := by
  classical
  let f : (V → Bool) → (V → Bool) := fun x u ↦ if u ∈ s then x u ^^ x (v u) else x u
  have hff : Function.Involutive f := by
    intro x; funext u
    by_cases hu : u ∈ s
    · simp [f, hu, hv u hu]
    · simp [f, hu]
  let e := hff.toPerm f
  let c : V → ℝ := fun u ↦ if u ∈ s then a u else 0
  have he (x : V → Bool) : (∑ u ∈ s, a u * ε (x u) * ε (x (v u))) =
      ∑ u, c u * ε (e x u) := by
    have h : ∀ u, (c u * ε (e x u)) = if u ∈ s then a u * ε (x u) * ε (x (v u)) else 0 := by
      intro u; by_cases hu : u ∈ s <;> simp [c, e, f, hu, mul_assoc]
    simp_rw [h]; simp [Finset.sum_ite_mem]
  calc
    _ = ∑ x : V → Bool, exp (t * ∑ u, c u * ε (e x u)) := by simp_rw [he]
    _ = ∑ x : V → Bool, exp (t * ∑ u, c u * ε (x u)) := Equiv.sum_comp e (fun x ↦ exp (t * ∑ u, c u * ε (x u)))
    _ ≤ _ := by
      convert! moment_linear c t using 1
      congr 3
      simp [c, apply_ite (fun r : ℝ ↦ r ^ 2), Finset.sum_ite_mem]

/-- A simultaneous real signing for any finite family of separated star forests. For a
constraint `i`, the sources `u ∈ s i` have distinct fresh bits, and their targets
`v i u` lie outside the source set. No assumptions relate different constraints. -/
theorem exists_signing {V I : Type*} [Fintype V] [Fintype I]
    (s : I → Finset V) (v : I → V → V) (a : I → V → ℝ)
    (hv : ∀ i u, u ∈ s i → v i u ∉ s i) {L Q : ℝ} (hQ : 0 < Q) (hL : 0 ≤ L)
    (hvar : ∀ i, ∑ u ∈ s i, a i u ^ 2 ≤ Q)
    (hcount : 2 * (Fintype.card I : ℝ) * exp (-(L ^ 2) / (2 * Q)) < 1) :
    ∃ x : V → ℝ, (∀ u, x u = 1 ∨ x u = -1) ∧
      ∀ i, |∑ u ∈ s i, a i u * x u * x (v i u)| ≤ L := by
  classical
  let t := L / Q
  let X : (V → Bool) → I → ℝ := fun x i ↦ ∑ u ∈ s i, a i u * ε (x u) * ε (x (v i u))
  let S : (V → Bool) → I → ℝ := fun x i ↦ exp (t * X x i) + exp (-t * X x i)
  let K := 2 * Fintype.card I * exp (t ^ 2 / 2 * Q)
  have hbound (r : ℝ) (i : I) : ∑ x, exp (r * X x i) ≤
      Fintype.card (V → Bool) * exp (r ^ 2 / 2 * Q) := by
    refine (moment _ _ (hv i) _ _).trans ?_
    gcongr; exact hvar i
  have hsum : (∑ x, ∑ i, S x i) ≤ ∑ _x : V → Bool, K := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i : I, (Fintype.card (V → Bool) * exp (t ^ 2 / 2 * Q) +
          Fintype.card (V → Bool) * exp (t ^ 2 / 2 * Q)) := by
        apply Finset.sum_le_sum; intro i _
        simp only [S, Finset.sum_add_distrib]
        exact add_le_add (hbound t i) (by simpa using hbound (-t) i)
      _ = _ := by simp [K]; ring
  obtain ⟨x, -, hx⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨fun u ↦ ε (x u), ?_, ?_⟩
  · intro u; cases hxu : x u <;> simp [ε, hxu]
  · intro i
    change |X x i| ≤ L
    have hK : K < exp (t * L) := by
      dsimp [K, t]
      have hid : -(L ^ 2) / (2 * Q) + L / Q * L = (L / Q) ^ 2 / 2 * Q := by
        field_simp; ring
      rw [← hid, Real.exp_add, ← mul_assoc]
      simpa using (mul_lt_mul_of_pos_right hcount (exp_pos (L / Q * L)))
    have hi : S x i ≤ ∑ j, S x j := Finset.single_le_sum (f := S x)
      (fun j _ ↦ add_nonneg (exp_pos _).le (exp_pos _).le) (Finset.mem_univ i)
    have hb : exp (t * |X x i|) ≤ S x i := by
      by_cases hs : 0 ≤ X x i
      · rw [abs_of_nonneg hs]; exact le_add_of_nonneg_right (exp_pos _).le
      · rw [abs_of_neg (lt_of_not_ge hs), mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (exp_pos _).le
    have hp := exp_lt_exp.mp (hb.trans_lt (hi.trans_lt (hx.trans_lt hK)))
    by_contra! h
    exact (not_le_of_gt hp) (mul_le_mul_of_nonneg_left h.le (div_nonneg hL hQ.le))

end Erdos66.Signing
