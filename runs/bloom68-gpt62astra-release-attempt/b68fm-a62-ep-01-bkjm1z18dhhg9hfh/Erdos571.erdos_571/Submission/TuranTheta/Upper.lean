import Submission.TuranTheta.Conflict
import Submission.TuranTheta.Fibers
import Submission.TuranTheta.Split
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Sharp exponent for ordinary theta graphs in unrestricted finite hosts. -/
namespace TuranTheta
open SimpleGraph Finset

/-- Ordered arm-pair tests times cyclic collision tests. -/
def tests (m t : ℕ) := t^2 * (((m+2)+(m+2))*(m+2))

/-- Interpolated trace bound in a graph labelled by a locally injective
homomorphism into a theta-free graph. -/
theorem free_moment {V U : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H : SimpleGraph U} (π : V → U)
    (hom : ∀ ⦃u v⦄, G.Adj u v → H.Adj (π u) (π v)) (hloc : LocInj G π)
    {D m t : ℕ} (hd : ∀ x, G.degree x ≤ D) (ht : 2 ≤ t) (hf : (theta m t).Free H) :
    Z G (m+2) ≤ Fintype.card V * (tests m t ^ 2 * D)^(m+2) := by
  have h₁ : Z G (m+2) ≤ t^2 * badCount G π (m+1) := pair_fiber_bound G π hom ht hf
  have h₂ := (h₁.trans (Nat.mul_le_mul_left _ (badCount_le G π hloc hd (m+1))))
  rw [← mul_assoc] at h₂
  change Z G (m+2) ≤ tests m t * Nat.sqrt (D * Z G (m+1) * Z G (m+2)) at h₂
  have hlast : Z G (m+2) ≤ (tests m t ^ 2 * D) * Z G (m+1) := by
    by_cases hz : Z G (m+2) = 0
    · simp [hz]
    have hh := Nat.pow_le_pow_left h₂ 2
    rw [mul_pow] at hh
    apply Nat.le_of_mul_le_mul_right (c := Z G (m+2)) _ (Nat.pos_of_ne_zero hz)
    calc _ = Z G (m+2)^2 := (sq _).symm
         _ ≤ _ := hh.trans (Nat.mul_le_mul_left _ (Nat.sqrt_le' _))
         _ = _ := by ac_rfl
  simpa only [Z_zero] using backward_moment (Z_convex G) _ (m+1) hlast

/-- Bound on the integer part of `e/n` after degree splitting. All the counting
and interpolation, including this corollary, use natural numbers only. -/
theorem theta_density_power {m t n : ℕ} (ht : 2 ≤ t) (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hf : (theta m t).Free G) :
    (G.edgeFinset.card / n)^(m+2) ≤ n * (8 * tests m t^2)^(m+2) := by
  classical
  let d := G.edgeFinset.card / n
  change d^(m+2) ≤ _
  by_cases hz : d = 0
  · simp [hz]
  let D := 2*(d+1)
  have hD : 0 < D := by dsimp only [D]; positivity
  let S := splitGraph G D
  let π (a : Clones G D) := a.1
  have he : G.edgeFinset.card < n*(d+1) := Nat.lt_mul_div_succ _ hn
  have hsum : ∑ v, G.degree v ≤ D*n := calc
    _ = 2*G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    _ ≤ 2*(n*(d+1)) := Nat.mul_le_mul_left 2 he.le
    _ = _ := by dsimp only [D]; ac_rfl
  have hc : Fintype.card (Clones G D) ≤ 2*n := by
    have h := card_clones G D hD
    rw [Fintype.card_fin] at h; have := Nat.div_le_of_le_mul hsum; omega
  have hN : 0 < Fintype.card (Clones G D) := Fintype.card_pos_iff.mpr ⟨⟨⟨0,hn⟩,0⟩⟩
  have havg : Fintype.card (Clones G D)*d ≤ ∑ a, S.degree a := calc
    _ ≤ (2*n)*d := Nat.mul_le_mul_right d hc
    _ = 2*(d*n) := by ac_rfl
    _ ≤ 2*G.edgeFinset.card := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = _ := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ _ := split_darts G D
  have hm := free_moment S π (fun {_ _} h ↦ h.choose) (fun {_ _ _} ↦ split_local G)
    (split_degree G D hD) ht hf
  have hlow := (avg_pow_le_Z S hN havg (m+2)).trans hm
  have hD' : D ≤ 4*d := by dsimp [D]; omega
  let B := 4 * tests m t^2
  have hcap : tests m t^2 * D ≤ B*d := calc
    _ ≤ tests m t^2 * (4*d) := Nat.mul_le_mul_left _ hD'
    _ = _ := by dsimp only [B]; ac_rfl
  apply Nat.le_of_mul_le_mul_right (c := d^(m+2)) _ (pow_pos (Nat.pos_of_ne_zero hz) _)
  calc d^(m+2) * d^(m+2) = (d^2)^(m+2) := by rw [sq d, mul_pow]
       _ ≤ _ := hlow
       _ ≤ (2*n)*(B*d)^(m+2) := Nat.mul_le_mul hc (Nat.pow_le_pow_left hcap _)
       _ = n*(2*B^(m+2))*d^(m+2) := by rw [mul_pow]; ac_rfl
       _ ≤ n*(2^(m+2)*B^(m+2))*d^(m+2) := by gcongr; exact Nat.le_self_pow (by omega) 2
       _ = _ := by rw [← mul_pow, show 2*B = 8*tests m t^2 by dsimp [B]; ring]

/-- An upper constant depending only on the forbidden graph. -/
def upperConst (m t : ℕ) := 8 * tests m t^2 + 1

/-- All host orders `n ≥ 1`, with ordinary non-induced copies and no
almost-regularity or bipartiteness hypothesis on the host. -/
theorem theta_upper (m t : ℕ) (ht : 2 ≤ t) (n : ℕ) (hn : 1 ≤ n) :
    (extremalNumber n (theta m t) : ℝ) ≤ (upperConst m t : ℝ) *
      (n : ℝ) ^ (1 + 1 / ((m+2 : ℕ) : ℝ)) := by
  conv_lhs => rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg (V := Fin n) _ (by positivity)).mpr
  intro G _ hf
  let B := 8 * tests m t^2
  let d := G.edgeFinset.card / n
  let r := 1 / ((m+2 : ℕ) : ℝ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrk : r * ((m+2 : ℕ) : ℝ) = 1 := div_mul_cancel₀ _ (by positivity)
  have hd : (d : ℝ) ≤ B * (n : ℝ)^r := by
    apply le_of_pow_le_pow_left₀ (n := m+2) (by omega) (by positivity)
    rw [mul_pow, ← Real.rpow_mul_natCast n.cast_nonneg, hrk, Real.rpow_one, mul_comm]
    exact_mod_cast theta_density_power ht hn G hf
  have h₁ : 1 ≤ (n : ℝ)^r := Real.one_le_rpow (by exact_mod_cast hn) hr
  have he : (G.edgeFinset.card : ℝ) ≤ n * ((d : ℝ)+1) := by exact_mod_cast (Nat.lt_mul_div_succ G.edgeFinset.card hn).le
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  change (G.edgeFinset.card : ℝ) ≤ ((B+1 : ℕ) : ℝ) * (n : ℝ)^(1+r)
  rw [Real.rpow_add hn', Real.rpow_one, Nat.cast_add_one]
  calc _ ≤ _ := he
       _ ≤ (n : ℝ) * (B*(n:ℝ)^r + (n:ℝ)^r) := mul_le_mul_of_nonneg_left (add_le_add hd h₁) hn'.le
       _ = _ := by ring

end TuranTheta
