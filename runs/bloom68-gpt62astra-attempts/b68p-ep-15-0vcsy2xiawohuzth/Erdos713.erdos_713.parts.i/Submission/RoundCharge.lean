import Submission.SeqAPI
import Submission.NormalizeVariance

/-! # Saturation of the reciprocal-chunk budget

All flags are oriented.  We keep the errors on their natural counting scales:
vertices, flags, and two-paths have scales `n`, `n √n`, and `n²` respectively.
-/
namespace E713.Round
open Finset SimpleGraph Capture Normalize
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

abbrev rt (V : Type*) [Fintype V] := Real.sqrt (Fintype.card V)

def dev (G : SimpleGraph V) : ℝ := ∑ v, |(G.degree v : ℝ) - 2 * rt V|

theorem dev_le (G : SimpleGraph V) (hn : 0 < Fintype.card V) :
    dev G ≤ size32 (Fintype.card V) * Real.sqrt (variance G / (Fintype.card V : ℝ)^2) := by
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1:ℝ))
    (fun v => |(G.degree v : ℝ) - 2 * rt V|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at cs
  change (dev G)^2 ≤ (Fintype.card V : ℝ) * variance G at cs
  have hp : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
  apply (Real.le_sqrt_of_sq_le cs).trans_eq
  rw [Real.sqrt_mul hp.le, Real.sqrt_div (variance_nonneg _), Real.sqrt_sq hp.le]
  field_simp

def offSize {G : SimpleGraph V} (L : Layout G) : Finset (V × V) :=
  (arcs G).filter fun a => (L.chunk a.1 a.2).card ≠ 4 ∨ (L.chunk a.2 a.1).card ≠ 4

/-- The first positive integer slack is attained by `3,5`. -/
lemma reciprocal_gap {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hs : p+q ≤ 8) :
    (1:ℝ)/2 + (if p ≠ 4 ∨ q ≠ 4 then 1 else 0) / 30 ≤ 1/(p : ℝ) + 1/(q : ℝ) := by
  have p7 : p ≤ 7 := by omega
  have q7 : q ≤ 7 := by omega
  interval_cases p <;> interval_cases q <;> norm_num at *

/-- The total cost of substituting the typical degree in the reciprocal
charge is bounded by the trim times the `L¹` degree error. -/
theorem saturation {G : SimpleGraph V} (L : Layout G) {D : ℝ} (trim : DegTrim D G) :
    rt V * ec G + rt V * ((offSize L).card : ℝ) / 30 ≤
      (Fintype.card V : ℝ)^2 + layoutErr L + D * rt V * dev G := by
  let s := rt V
  let w (u v : V) := 1 / ((L.chunk u v).card : ℝ)
  let d (v : V) : ℝ := G.degree v
  let b (v : V) := |d v - 2*s|
  have pw {u v : V} (h : G.Adj u v) : 0 ≤ w u v ∧ w u v ≤ 1 := by
    have p : (1:ℝ) ≤ (L.chunk u v).card := by exact_mod_cast chunk_pos L h
    exact ⟨by dsimp [w]; positivity, (div_le_one (by linarith)).mpr p⟩
  have replaceDeg (u v : V) (h : G.Adj u v) : (2*s)*w u v ≤ d v / (L.chunk u v).card + b v := by
    have h₁ : 2*s - d v ≤ b v := by simpa [b] using neg_le_abs (d v - 2*s)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (pw h).1
    have h₃ := mul_le_mul_of_nonneg_left (pw h).2 (abs_nonneg (d v - 2*s))
    change b v * w u v ≤ b v * 1 at h₃
    rw [show d v / (L.chunk u v).card = d v * w u v by simp [w, div_eq_mul_inv]]
    linarith only [h₂,h₃]
  have total := sum_le_sum (s := arcs G) fun a ha => replaceDeg a.1 a.2 (mem_arcs.mp ha)
  rw [← mul_sum, sum_add_distrib, arcs_flip G (fun u _ => b u), arcs_src] at total
  change (2*s)*(∑ a ∈ arcs G, w a.1 a.2) ≤ charge L + ∑ u, (G.degree u : ℝ)*b u at total
  have err : (∑ u, (G.degree u : ℝ)*b u) ≤ D*s*dev G := by
    change _ ≤ (D*s)*∑ u, b u
    rw [mul_sum]; exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (trim u) (abs_nonneg _)
  have point (a : V × V) (ha : a ∈ arcs G) :
      (1:ℝ)/2 + (if (L.chunk a.1 a.2).card ≠ 4 ∨ (L.chunk a.2 a.1).card ≠ 4 then 1 else 0)/30 ≤ w a.1 a.2 + w a.2 a.1 :=
    reciprocal_gap (chunk_pos L (mem_arcs.mp ha)) (chunk_pos L (mem_arcs.mp ha).symm)
      (L.bound _ _ (mem_arcs.mp ha))
  have gap := sum_le_sum point
  rw [sum_add_distrib, sum_add_distrib, arcs_flip, ← sum_div, ← sum_div, arcs_one, sum_boole] at gap
  change 2*ec G/2 + ((offSize L).card : ℝ)/30 ≤ _ at gap
  have scaled := mul_le_mul_of_nonneg_left gap (Real.sqrt_nonneg (Fintype.card V))
  change s * _ ≤ s * _ at scaled
  change s * ec G + s * _ / 30 ≤ _ + _ + D*s*dev G
  linarith only [scaled,total,err,charge_le L]

end
end E713.Round
