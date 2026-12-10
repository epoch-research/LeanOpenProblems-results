import Submission.Erdos713.BoolGridData
/-! Degree concentration for an approximate incidence plane from its total codegree defect. -/
namespace Erdos713.BoolNet
open Finset Function
open scoped Classical
noncomputable section
universe u
variable {X : Type u} [Fintype X] (Q : SimpleGraph X)

private theorem incidence_sum (B : Finset X) :
    ∑ x : X, ((N Q x) ∩ B).card = ∑ y ∈ B, Dg Q y := by
  have h (x : X) : N Q x ∩ B = B.filter (Q.Adj x) := by ext y; simp [N, and_comm]
  simp_rw [h, card_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b hb
  simp only [Dg, N, card_filter]
  apply sum_congr rfl
  intro a ha
  rw [Q.adj_comm]

/-- Summed pair codegrees count all ordered length-two walks, including closed walks. -/
theorem total_codegrees : ∑ x : X, ∑ y : X, CoDg Q x y = ∑ x : X, (Dg Q x)^2 := by
  have h (x : X) : (∑ y : X, CoDg Q x y) = ∑ z ∈ N Q x, Dg Q z := by
    simpa only [CoDg, inter_comm (N Q x)] using incidence_sum Q (N Q x)
  simp_rw [h, N, sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro z hz
  have hh (x : X) : (if Q.Adj x z then Dg Q z else 0) = if Q.Adj z x then Dg Q z else 0 := by rw [Q.adj_comm]
  simp_rw [hh, ←Finset.sum_filter]
  simp [Dg, N, pow_two]

/-- Consequence of the codegree-sum identity giving an upper bound on the second moment. -/
theorem sum_sq_degrees_le : ∑ x : X, (Dg Q x : ℝ)^2 ≤
    (Fintype.card X : ℝ)^2 + (∑ x : X, (Dg Q x : ℝ)) + defect Q := by
  have hs : ∑ x : X, ∑ y : X, (CoDg Q x y : ℝ) = ∑ x : X, (Dg Q x : ℝ)^2 := by
    exact_mod_cast total_codegrees Q
  have hc (x y : X) : (CoDg Q x y : ℝ) ≤ (1 + (if x=y then (Dg Q x : ℝ) else 0)) +
      (if x=y then 0 else |(CoDg Q x y : ℝ)-1|) := by
    by_cases h : x=y
    · subst y; simp [CoDg, Dg]
    · simp only [if_neg h, add_zero]; linarith [le_abs_self ((CoDg Q x y : ℝ)-1)]
  rw [←hs]
  apply (sum_le_sum (fun i (_ : i ∈ univ) ↦ sum_le_sum (fun j (_ : j ∈ univ) ↦ hc i j))).trans_eq
  simp [sum_add_distrib, defect, pow_two]

/-- Strong regularity bound. No maximum degree bound is required, since the diagonal
contribution to the second moment is just the first moment. -/
theorem few_irregular_of_defect (q : ℝ) (hq : 10^85 ≤ q)
    (hn : (Fintype.card X : ℝ) = q^2)
    (havg : (1-1/10^80) * Fintype.card X * q ≤ ∑ x : X, (Dg Q x : ℝ))
    (hdef : defect Q ≤ q^4/10^80) :
    ((univ.filter fun x ↦ (Dg Q x : ℝ) ∉ Set.Icc ((1-1/10^32)*q) ((1+1/10^32)*q)).card : ℝ)
      ≤ Fintype.card X / 10^6 := by
  let d (x : X) : ℝ := Dg Q x
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hs : (∑ x, (d x)^2) ≤ (q^2)^2 + (∑ x, d x) + q^4/10^80 :=
    (sum_sq_degrees_le Q).trans (by rw [hn]; linarith)
  have hv : (∑ x : X, (d x-q)^2) = (∑ x, (d x)^2) + (Fintype.card X : ℝ)*q^2 - (2*q)*(∑ x, d x) := by
    have he (x : X) : (d x-q)^2 = (d x)^2 + q^2 - (2*q)*(d x) := by ring
    simp_rw [he, sum_sub_distrib, sum_add_distrib, ←mul_sum]
    simp
  have hA : (2*q-1)*((1-1/10^80)*q^2*q) ≤ (2*q-1)*(∑ x, d x) := by
    rw [←hn]; exact mul_le_mul_of_nonneg_left havg (by linarith)
  have hupper : q^3 ≤ q^4 / 10^80 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 10^80 ≤ q by linarith) (pow_nonneg hq0.le 3)]
  have hvu : (∑ x : X, (d x-q)^2) ≤ q^4/10^70 := by
    rw [hv,hn]
    nlinarith only [hs,hA,hupper,pow_nonneg hq0.le 3,pow_nonneg hq0.le 4]
  let B := univ.filter fun x ↦ d x ∉ Set.Icc ((1-1/10^32)*q) ((1+1/10^32)*q)
  have hbad {x : X} (hx : x ∈ B) : q/10^32 ≤ |d x-q| := by
    by_contra! h
    apply (mem_filter.mp hx).2
    constructor
    · linarith [neg_le_abs (d x-q)]
    · linarith [le_abs_self (d x-q)]
  have hl : (B.card : ℝ)*(q/10^32)^2 ≤ ∑ x : X, (d x-q)^2 := calc
    _ = ∑ _ ∈ B, (q/10^32)^2 := by simp
    _ ≤ ∑ x ∈ B, (d x - q)^2 := sum_le_sum fun x hx ↦ by
      rw [←sq_abs (d x-q)]
      exact pow_le_pow_left₀ (by positivity) (hbad hx) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  change (B.card : ℝ) ≤ _
  rw [hn]
  apply le_of_mul_le_mul_right (a := (q/10^32)^2) _ (by positivity)
  exact (hl.trans hvu).trans_eq (by ring)
end
end Erdos713.BoolNet
