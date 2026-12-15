import Submission.SplitFanGeneral

/-!
# General split-fan upper bound with the note's explicit constant

Taking two `s`-th roots of the finite polynomial estimate gives, for a
weak-`F_s`-free bipartite graph with `n` vertices on each shore,

`e ≤ (s-1)n + (s-1 + (s! * (1 + choose(2s-1,s)))^(1/s))^(1/s)
      * n^(2-1/s)`.

The proof covers all `s ≥ 1` (the note states it for `s ≥ 2`) and includes
`n=0`.  Under `K_{s+1,s+1}`-freeness the same inequality holds with only an
induced fan forbidden.
-/

namespace Erdos714SplitFan

/-- Exact root extraction from the general-order integral polynomial estimate. -/
theorem general_polynomial_to_real (s n e : ℕ) (hs : 1 ≤ s)
    (hpoly : (((e - (s-1)*n)^s - (s-1)*n^(2*s-1))^s) ≤
      fanPowerConstant s * n^((2*s-1)*s)) :
    (e : ℝ) ≤ ((s-1 : ℕ) : ℝ) * (n : ℝ) +
      (((s-1 : ℕ) : ℝ) + ((fanPowerConstant s : ℕ) : ℝ)^(1/(s : ℝ)))^(1/(s : ℝ)) *
        (n : ℝ)^((2 : ℝ) - 1/(s : ℝ)) := by
  let k : ℕ := s-1
  let β : ℕ := 2*s-1
  let a : ℕ := e-k*n
  let b : ℕ := a^s-k*n^β
  let F : ℝ := (fanPowerConstant s : ℝ)
  let q : ℝ := F^(1/(s : ℝ))
  let c : ℝ := ((k : ℝ)+q)^(1/(s : ℝ))
  let α : ℝ := 2-1/(s : ℝ)
  have hspos : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hsne : (s : ℝ) ≠ 0 := ne_of_gt hspos
  have hsnat : s ≠ 0 := by omega
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hq : 0 ≤ q := by dsimp [q]; exact Real.rpow_nonneg hF _
  have hcbase : 0 ≤ (k : ℝ)+q := add_nonneg (Nat.cast_nonneg k) hq
  have hc : 0 ≤ c := by dsimp [c]; exact Real.rpow_nonneg hcbase _
  have hr : (1 : ℝ)/(s : ℝ)*(s : ℝ) = 1 := by field_simp
  have hqpow : q^s = F := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hF, hr, Real.rpow_one]
  have hcpow : c^s = (k : ℝ)+q := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcbase, hr, Real.rpow_one]
  have hα : α * (s : ℝ) = (β : ℝ) := by
    have hsub : 1 ≤ 2*s := by omega
    dsimp [β]
    rw [Nat.cast_sub (R := ℝ) hsub]
    push_cast
    dsimp [α]
    field_simp
  have hnpow : ((n : ℝ)^α)^s = (n : ℝ)^β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), hα,
      Real.rpow_natCast]
  have hbpoly : b^s ≤ fanPowerConstant s*n^(β*s) := by
    dsimp [b, a, k, β]
    exact hpoly
  have hbcast : (b : ℝ)^s ≤ F*(n : ℝ)^(β*s) := by
    dsimp [F]
    exact_mod_cast hbpoly
  have hbroot : (b : ℝ) ≤ q*(n : ℝ)^β := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg b)
      (mul_nonneg hq (pow_nonneg (Nat.cast_nonneg n) _)) hsnat).mp
    rw [mul_pow, hqpow, ← pow_mul]
    exact hbcast
  have ha_nat : a^s ≤ b+k*n^β := by dsimp [b]; omega
  have ha_cast : (a : ℝ)^s ≤ (b : ℝ) + (k : ℝ)*(n : ℝ)^β := by
    exact_mod_cast ha_nat
  have hapow : (a : ℝ)^s ≤ ((k : ℝ)+q)*(n : ℝ)^β := by
    calc
      _ ≤ (b : ℝ) + (k : ℝ)*(n : ℝ)^β := ha_cast
      _ ≤ q*(n : ℝ)^β + (k : ℝ)*(n : ℝ)^β := add_le_add hbroot le_rfl
      _ = ((k : ℝ)+q)*(n : ℝ)^β := by ring
  have haroot : (a : ℝ) ≤ c*(n : ℝ)^α := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg a)
      (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hsnat).mp
    rw [mul_pow, hcpow, hnpow]
    exact hapow
  have he_nat : e ≤ a+k*n := by dsimp [a]; omega
  have he_cast : (e : ℝ) ≤ (a : ℝ) + (k : ℝ)*(n : ℝ) := by exact_mod_cast he_nat
  change (e : ℝ) ≤ (k : ℝ)*(n : ℝ) + c*(n : ℝ)^α
  linarith

variable {A B : Type*} [Fintype A] [Fintype B]

/-- General explicit split-fan extremal upper bound, with no biclique
assumption when the weak fan is forbidden. -/
theorem edge_real_bound_general (s n : ℕ) (hs : 1 ≤ s) (E : A → B → Prop)
    (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n) (hF : ¬ HasFan s E) :
    (edgeCount E : ℝ) ≤ ((s-1 : ℕ) : ℝ) * (n : ℝ) +
      (((s-1 : ℕ) : ℝ) + ((fanPowerConstant s : ℕ) : ℝ)^(1/(s : ℝ)))^(1/(s : ℝ)) *
        (n : ℝ)^((2 : ℝ) - 1/(s : ℝ)) :=
  general_polynomial_to_real s n (edgeCount E) hs (edge_polynomial_general s n hs E hA hB hF)

/-- General induced-fan theorem for `K_{s+1,s+1}`-free graphs. -/
theorem edge_real_bound_general_induced (s n : ℕ) (hs : 1 ≤ s) (E : A → B → Prop)
    (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n)
    (hK : NoBiclique (s+1) E) (hF : ¬ HasInducedFan s E) :
    (edgeCount E : ℝ) ≤ ((s-1 : ℕ) : ℝ) * (n : ℝ) +
      (((s-1 : ℕ) : ℝ) + ((fanPowerConstant s : ℕ) : ℝ)^(1/(s : ℝ)))^(1/(s : ℝ)) *
        (n : ℝ)^((2 : ℝ) - 1/(s : ℝ)) :=
  general_polynomial_to_real s n (edgeCount E) hs
    (edge_polynomial_general_induced s n hs E hA hB hK hF)

#print axioms general_polynomial_to_real
#print axioms edge_real_bound_general
#print axioms edge_real_bound_general_induced

end Erdos714SplitFan
