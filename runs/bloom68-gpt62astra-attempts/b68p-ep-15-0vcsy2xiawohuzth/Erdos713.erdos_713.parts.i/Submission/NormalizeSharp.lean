import Submission.NormalizeCharge

/-! # The sharp numerical layout bound, for capacity four

Two scalar Cauchy inequalities suffice. There is no degree cap and no
spectral-radius estimate in this argument.
-/
namespace E713.Normalize
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

abbrev rootDeg (G : SimpleGraph V) (u : V) := Real.sqrt (G.degree u)

private lemma root_sq (G : SimpleGraph V) (u : V) : rootDeg G u ^ 2 = G.degree u :=
  Real.sq_sqrt (Nat.cast_nonneg _)

private lemma root_pos {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : 0 < rootDeg G u :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.degree_pos_left)

/-- The two endpoint charges pay for the square of the sum of the two
square roots. The constant is the bound on the *sum* of the chunk sizes. -/
private lemma endpoints {a b p q : ℝ} (hp : 0 < p) (hq : 0 < q) (room : p + q ≤ 8) :
    (a+b)^2 ≤ 8 * (a^2/p+b^2/q) := by
  calc
    (a+b)^2 ≤ (p+q) * (a^2/p+b^2/q) := by
      field_simp
      nlinarith only [sq_nonneg (a*q-b*p)]
    _ ≤ _ := mul_le_mul_of_nonneg_right room (add_nonneg (div_nonneg (sq_nonneg _) hp.le)
        (div_nonneg (sq_nonneg _) hq.le))

private lemma pair_budget {G : SimpleGraph V} (L : Layout G) :
    (∑ u, (G.degree u : ℝ)^2) + (∑ a ∈ arcs G, rootDeg G a.1 * rootDeg G a.2) ≤ 8 * charge L := by
  let d (u : V) : ℝ := G.degree u
  let r := rootDeg G
  let c (u v : V) : ℝ := d v / (L.chunk u v).card
  have cost (u v : V) (e : G.Adj u v) : d u + d v + 2 * (r u * r v) ≤ 8 * (c u v + c v u) := by
    have hp : 0 < ((L.chunk u v).card : ℝ) := Nat.cast_pos.mpr (chunk_pos L e)
    have hq : 0 < ((L.chunk v u).card : ℝ) := Nat.cast_pos.mpr (chunk_pos L e.symm)
    have bd : ((L.chunk u v).card : ℝ) + (L.chunk v u).card ≤ 8 := by exact_mod_cast L.bound u v e
    have h := endpoints (a := r v) (b := r u) hp hq bd
    dsimp only [c,d,r] at *
    rw [root_sq, root_sq] at h
    nlinarith only [h,root_sq G u,root_sq G v]
  have total := sum_le_sum (s := arcs G) fun a ha => cost a.1 a.2 (mem_arcs.mp ha)
  simp only [sum_add_distrib, ← mul_sum, arcs_flip G c, arcs_flip G (fun u _ => d u), arcs_src] at total
  have eq : (∑ u, (G.degree u : ℝ)*d u) = ∑ u, (G.degree u : ℝ)^2 := by simp only [d,sq]
  rw [eq] at total
  change _ ≤ 8 * (charge L + charge L) at total
  linarith only [total]

/-- The reciprocal of the geometric-mean degree on an arc is at most the
average of the reciprocal endpoint degrees. Each nonisolated vertex thus
contributes one unit to the summed bound; an isolate contributes zero. -/
private lemma reciprocal_le (G : SimpleGraph V) :
    (∑ a ∈ arcs G, 1 / (rootDeg G a.1 * rootDeg G a.2)) ≤ Fintype.card V := by
  let r := rootDeg G
  let f (u : V) : ℝ := 1 / G.degree u
  have am (u v : V) : 2 * (1 / (r u * r v)) ≤ f u + f v := by
    dsimp only [f,r]
    rw [← root_sq G u, ← root_sq G v]
    simp only [one_div, mul_inv, ← inv_pow]
    nlinarith only [sq_nonneg ((rootDeg G u)⁻¹ - (rootDeg G v)⁻¹)]
  have tot := sum_le_sum (s := arcs G) fun a _ => am a.1 a.2
  rw [← mul_sum, sum_add_distrib, arcs_flip G (fun u _ => f u), arcs_src] at tot
  have row (u : V) : (G.degree u : ℝ) * f u ≤ 1 := by simpa only [f,one_div] using (mul_inv_le_one (a := (G.degree u : ℝ)))
  have bd := sum_le_sum (s := univ) fun u _ => row u
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at bd
  linarith only [tot,bd]

/-- Reciprocal Cauchy on oriented edges, with no division by the degree of
an isolated vertex. -/
theorem edge_root_lower (G : SimpleGraph V) : (2 * ec G)^2 / Fintype.card V ≤
    ∑ a ∈ arcs G, rootDeg G a.1 * rootDeg G a.2 := by
  let w (a : V × V) := rootDeg G a.1 * rootDeg G a.2
  have pos (a : V × V) (h : a ∈ arcs G) : 0 < w a :=
    mul_pos (root_pos (mem_arcs.mp h)) (root_pos (mem_arcs.mp h).symm)
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul (arcs G) (r := fun _ => (1 : ℝ))
    (f := w) (g := fun a => 1 / w a) (fun a h => (pos a h).le)
    (fun a h => one_div_nonneg.mpr (pos a h).le) (fun a h => by simp [(pos a h).ne'])
  rw [arcs_one] at cs
  have nn := sum_nonneg (s := arcs G) fun a ha => (pos a ha).le
  exact div_le_of_le_mul₀ (by positivity) nn (cs.trans (mul_le_mul_of_nonneg_left (reciprocal_le G) nn))

/-- Sharp moment inequality in terms of the actual reciprocal-chunk charge. -/
theorem moment_le_charge {G : SimpleGraph V} (L : Layout G) :
    (∑ u, (G.degree u : ℝ)^2) + (2 * ec G)^2 / Fintype.card V ≤ 8 * charge L :=
  (add_le_add_right (edge_root_lower G) _).trans (pair_budget L)

/-- Sharp numerical bound with only the API layout error on the right. -/
theorem moment_bound {G : SimpleGraph V} (L : Layout G) :
    (∑ u, (G.degree u : ℝ)^2) + (2 * ec G)^2 / Fintype.card V ≤
      8 * ((Fintype.card V : ℝ)^2 + layoutErr L) :=
  (moment_le_charge L).trans (mul_le_mul_of_nonneg_left (charge_le L) (by norm_num))

/-- In particular `e² ≤ n (n² + err)`. -/
theorem edge_sq_bound {G : SimpleGraph V} (L : Layout G) :
    (ec G)^2 ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ)^2 + layoutErr L) := by
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1:ℝ)) (fun u => (G.degree u : ℝ))
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_deg] at cs
  have h := moment_bound L
  by_cases hz : Fintype.card V = 0
  · simp only [hz, Nat.cast_zero, zero_mul] at cs ⊢; nlinarith only [cs]
  · have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have hm := mul_le_mul_of_nonneg_right h hn.le
    rw [add_mul,div_mul_cancel₀ _ hn.ne'] at hm
    nlinarith only [hm,cs]

end
end E713.Normalize
