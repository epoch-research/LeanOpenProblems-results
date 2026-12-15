import Mathlib

/-!
# A dense-core obstruction to tower counterexamples

This file does not import `Submission.Spec`.  It proves a general necessary
condition on any putative sharp extremal exponent: an unbounded sequence of
subgraphs with a strictly larger power-law edge lower bound must eventually
contain the fixed forbidden graph.  It also checks the irrational exponent
used in the accompanying vector-space-tower investigation.

No existence of the finite-field graphs or of an irrational extremal exponent
is asserted here.
-/

open Filter SimpleGraph Asymptotics Topology

namespace Erdos713TowerCore

open scoped Classical in
/-- If the ordinary extremal number has a positive sharp exponent `a`, then
    H-free cores of unbounded order cannot have a larger power `b`.  In fact
    such dense cores eventually contain H. -/
theorem dense_cores_eventually_contain {q : ℕ} (H : SimpleGraph (Fin q))
    (m : ℕ → ℕ) (B : ∀ k, SimpleGraph (Fin (m k)))
    {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hd : 0 < d)
    (hm : Tendsto m atTop atTop)
    (heq : IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a))
    (hdense : ∀ᶠ k in atTop,
      d * (m k : ℝ) ^ b ≤ ((B k).edgeFinset.card : ℝ)) :
    ∀ᶠ k in atTop, H ⊑ B k := by
  have hden : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact ne_of_gt (mul_pos hc (Real.rpow_pos_of_pos hnpos a))
  have hone : Tendsto (fun n : ℕ => (extremalNumber n H : ℝ) /
      (c * (n : ℝ) ^ a)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hden).mp heq
  have hneg : a - b = -(b - a) := by ring
  have hpow : Tendsto (fun n : ℕ => (c / d) * (n : ℝ) ^ (a - b))
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [hneg, mul_zero, Function.comp_apply] using h.const_mul (c / d)
  have hmodel : Tendsto (fun n : ℕ => (c * (n : ℝ) ^ a) /
      (d * (n : ℝ) ^ b)) atTop (𝓝 0) := by
    apply hpow.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [Real.rpow_sub hnpos]
    ring
  have hratio : Tendsto (fun n : ℕ => (extremalNumber n H : ℝ) /
      (d * (n : ℝ) ^ b)) atTop (𝓝 0) := by
    have hprod := hone.mul hmodel
    simp only [one_mul] at hprod
    apply hprod.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hcn : c * (n : ℝ) ^ a ≠ 0 :=
      ne_of_gt (mul_pos hc (Real.rpow_pos_of_pos hnpos a))
    field_simp
  have hsmall : ∀ᶠ k in atTop,
      (extremalNumber (m k) H : ℝ) / (d * (m k : ℝ) ^ b) < 1 :=
    (tendsto_order.mp (hratio.comp hm)).2 1 (by norm_num)
  have hmpos : ∀ᶠ k in atTop, 1 ≤ m k := hm.eventually (eventually_ge_atTop 1)
  filter_upwards [hsmall, hdense, hmpos] with k hsmallk hdensek hmk
  by_contra hnot
  have hfree : H.Free (B k) := hnot
  have hcard : (B k).edgeFinset.card ≤ extremalNumber (m k) H := by
    simpa only [Fintype.card_fin] using
      (SimpleGraph.card_edgeFinset_le_extremalNumber hfree)
  have hbound : d * (m k : ℝ) ^ b ≤ (extremalNumber (m k) H : ℝ) :=
    hdensek.trans (by exact_mod_cast hcard)
  have hmkpos : 0 < (m k : ℝ) := by exact_mod_cast (show 0 < m k by omega)
  have hpositive : 0 < d * (m k : ℝ) ^ b :=
    mul_pos hd (Real.rpow_pos_of_pos hmkpos b)
  have honele : 1 ≤ (extremalNumber (m k) H : ℝ) / (d * (m k : ℝ) ^ b) :=
    (one_le_div hpositive).2 hbound
  linarith

open scoped Classical in
/-- If each larger graph contains one of the dense cores, the larger graphs
    also eventually contain the forbidden graph. -/
theorem towers_eventually_contain_of_dense_cores {q : ℕ}
    (H : SimpleGraph (Fin q)) (m n : ℕ → ℕ)
    (B : ∀ k, SimpleGraph (Fin (m k))) (T : ∀ k, SimpleGraph (Fin (n k)))
    {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hd : 0 < d)
    (hm : Tendsto m atTop atTop)
    (heq : IsEquivalent atTop
      (fun r : ℕ => (extremalNumber r H : ℝ))
      (fun r : ℕ => c * (r : ℝ) ^ a))
    (hdense : ∀ᶠ k in atTop,
      d * (m k : ℝ) ^ b ≤ ((B k).edgeFinset.card : ℝ))
    (hembed : ∀ᶠ k in atTop, B k ⊑ T k) :
    ∀ᶠ k in atTop, H ⊑ T k := by
  filter_upwards [dense_cores_eventually_contain H m B hab hc hd hm heq hdense,
    hembed] with k hB hBT
  exact hB.trans hBT

/-- The concrete restricted-tower exponent is irrational and lies in the
    standard cube interval `(3/2, 8/5)`, strictly below `5/3`. -/
theorem restricted_tower_exponent :
    Irrational (3 - Real.sqrt 2) ∧
    (3 / 2 : ℝ) < 3 - Real.sqrt 2 ∧
    3 - Real.sqrt 2 < (8 / 5 : ℝ) ∧
    3 - Real.sqrt 2 < (5 / 3 : ℝ) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using irrational_sqrt_two.natCast_sub 3
  all_goals nlinarith

end Erdos713TowerCore
