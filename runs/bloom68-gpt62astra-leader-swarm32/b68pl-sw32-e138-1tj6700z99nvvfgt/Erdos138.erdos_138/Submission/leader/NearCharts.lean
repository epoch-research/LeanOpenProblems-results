import Submission.Defs
import Submission.Stagger21

/-! # Affine progressions in staggered charts away from a small exceptional set -/
namespace E138

private theorem chart_ap_expand (m K R a d t i j : ℕ) :
    chart m K R (a+t*d) i j =
    ⌊((K:ℝ)*a/R^i) + (t:ℝ)*((K:ℝ)*d/R^i) + (j:ℝ)/m⌋ := by
  unfold chart
  congr 1
  push_cast; ring

/-- Almost all staggered charts read the *same* integer slope in each coordinate.
The slopes additionally retain the near-rotation estimates (for the exceptional charts). -/
theorem near_affine_charts {B m k K R a d : ℕ} (hm : 0 < m) (hk : 0 < k)
    (h : Near B m k K R d) :
    ∃ z : Fin (B+1) → ℤ, ∃ S : Finset (Fin m), S.card ≤ 2*(B+1) ∧
      (∀ i, |(K:ℝ)*d/R^i.val - (z i:ℝ)| * k ≤ (1:ℝ)/m) ∧
      ∀ (j : Fin m), j ∉ S → ∀ (i : Fin (B+1)) (t : Fin k),
        chart m K R (a+t.val*d) i.val j.val = chart m K R a i.val j.val + (t.val:ℤ)*z i := by
  choose z hz using h
  let x (i : Fin (B+1)) : ℝ := (K:ℝ)*a/R^i.val
  let y (i : Fin (B+1)) : ℝ := (K:ℝ)*d/R^i.val
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hnear (i : Fin (B+1)) : |y i - z i| * k * m ≤ (1:ℕ) := by
    have hh := (le_div_iff₀ (by positivity : 0 < (10*(m:ℝ)*(k:ℝ)))).mp (hz i)
    simp only [y, Nat.cast_one]
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg ((K:ℝ)*d/R^i.val - z i)) hk'.le) hm'.le]
  obtain ⟨S,hS,hgood⟩ := Erdos138.Stagger21.exists_bad_charts hm x y z hnear
  refine ⟨z, S, by simpa [Nat.mul_comm] using hS, ?_, ?_⟩
  · intro i; apply (le_div_iff₀ hm').mpr; simpa only [y, Nat.cast_one] using hnear i
  · intro j hj i t
    rw [chart_ap_expand]
    exact hgood j hj i t.val t.isLt

/-- Squared digit length is a quadratic along a progression inside any affine chart. -/
theorem energy_good {B m k K R a d : ℕ} (j : Fin m) (z : Fin (B+1) → ℤ)
    (hz : ∀ (i : Fin (B+1)) (t : Fin k),
      chart m K R (a+t.val*d) i.val j.val = chart m K R a i.val j.val + (t.val:ℤ)*z i) :
    ∃ A L C : ℤ, ∀ t : Fin k,
      energy B m K R (a+t.val*d) j.val = A + (t.val:ℤ)*L + (t.val:ℤ)^2*C := by
  let A (i : Fin B) := dig m K R a i.val j.val
  let D (i : Fin B) := z i.castSucc - (R:ℤ)*z i.succ
  have hD (t : Fin k) (i : Fin B) : dig m K R (a+t.val*d) i.val j.val = A i + (t.val:ℤ)*D i := by
    change chart m K R (a+t.val*d) i.castSucc.val j.val - (R:ℤ)*chart m K R (a+t.val*d) i.succ.val j.val = _
    rw [hz, hz]
    simp only [A, D, dig, Fin.val_castSucc, Fin.val_succ]
    ring
  refine ⟨∑ i, A i ^ 2, ∑ i, 2 * A i * D i, ∑ i, D i ^ 2, ?_⟩
  intro t
  change (∑ i : Fin B, (dig m K R (a+t.val*d) i.val j.val) ^ 2) = _
  simp only [hD, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ ↦ by ring)

end E138
