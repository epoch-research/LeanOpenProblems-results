import Submission.NonFano.StarLaw

/-! # Codegree counts used in star separation

All pairs are ordered. The square mass includes the diagonal; the tail in
`richMass G (B+1)` does not. The diagonal contributes exactly `Z G`.
-/
namespace NonFano.StarTest
open Finset
open ThickUI (codeg)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Common upper bound on the point probabilities for a single slot. -/
noncomputable def atomCap : ℝ := (G.maxDegree : ℝ)^2 / Z G

theorem atomCap_nonneg : 0 ≤ atomCap G := div_nonneg (sq_nonneg _) (Z_nonneg G)

/-- Second moment summed over *all* ordered pairs (not averaged). -/
def sqCodegMass : ℝ := ∑ p : V × V, (codeg G p.1 p.2 : ℝ)^2

theorem sqCodegMass_nonneg : 0 ≤ sqCodegMass G := sum_nonneg fun _ _ => sq_nonneg _

theorem sep_codeg_le_maxDegree (x y : V) : codeg G x y ≤ G.maxDegree :=
  (card_le_card inter_subset_left).trans (G.degree_le_maxDegree x)

theorem sep_sum_codeg : (∑ p : V × V, (codeg G p.1 p.2 : ℝ)) = Z G := by
  unfold Z; exact_mod_cast (sum_sq_degrees_eq_codeg G).symm

omit [DecidableEq V] in
theorem sep_Z_le : Z G ≤ (Fintype.card V : ℝ) * (G.maxDegree : ℝ)^2 := by
  unfold Z; calc
    _ ≤ ∑ _ : V, (G.maxDegree : ℝ)^2 := sum_le_sum fun x _ =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast G.degree_le_maxDegree x) 2
    _ = _ := by simp

/-- Low off-diagonal codegrees cost `B` times the first moment, diagonal
squares cost `Z`, and a rich off-diagonal square costs at most `Δ*c`. -/
theorem sqCodegMass_le (B : ℕ) : sqCodegMass G ≤
    ((B : ℝ)+1) * Z G + (G.maxDegree : ℝ) * richMass G (B+1) := by
  classical
  let c (p : V × V) := (codeg G p.1 p.2 : ℝ)
  let R (p : V × V) := p.1 ≠ p.2 ∧ B < codeg G p.1 p.2
  have hp (p : V × V) (_ : p ∈ univ) : c p ^ 2 ≤
      (B : ℝ) * c p + (if p.1 = p.2 then (G.degree p.1 : ℝ)^2 else 0) +
      (G.maxDegree : ℝ) * (if R p then c p else 0) := by
    rcases p with ⟨x,y⟩
    by_cases h : x = y
    · subst y; simp [R, c, codeg]; positivity
    · by_cases hb : B < codeg G x y
      · simp [h, hb, R, c]; rw [sq]; exact le_add_of_nonneg_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast sep_codeg_le_maxDegree G x y) (by positivity))
      · simp [h, hb, R, c]; rw [sq]; gcongr; exact_mod_cast le_of_not_gt hb
  have hd : (∑ p : V × V, if p.1 = p.2 then (G.degree p.1 : ℝ)^2 else 0) = Z G := by
    simp [Fintype.sum_prod_type, Z]
  have hr : (∑ p : V × V, if R p then c p else 0) = (richMass G (B+1) : ℝ) := by
    rw [richMass_succ_eq_sum_strict]; push_cast; exact (sum_filter ..).symm
  have H := sum_le_sum hp
  simp only [sum_add_distrib, ← mul_sum, hd, hr] at H
  change sqCodegMass G ≤ (B : ℝ) * (∑ p : V × V, c p) + Z G + _ at H
  rw [show (∑ p : V × V, c p) = Z G from sep_sum_codeg G] at H
  linarith

/-- Weighted wedge identity: the middle vertex can be chosen in exactly
`c(x,y)` ways, including when `x = y`. -/
theorem sum_neighbor_codeg_eq_sqCodegMass :
    (∑ v : V, ∑ p : V × V with G.Adj v p.1 ∧ G.Adj v p.2, (codeg G p.1 p.2 : ℝ)) =
      sqCodegMass G := by
  classical
  simp_rw [sum_filter]; rw [sum_comm]; apply sum_congr rfl; intro p _
  have h : univ.filter (fun v => G.Adj v p.1 ∧ G.Adj v p.2) =
      G.neighborFinset p.1 ∩ G.neighborFinset p.2 := by ext v; simp [G.adj_comm v]
  simp [← sum_filter, h, codeg, sq]

omit [DecidableEq V] in
theorem sep_card_adj_le :
    (univ.filter (fun p : V × V => G.Adj p.1 p.2)).card ≤ Fintype.card V * G.maxDegree := by
  classical
  have h (x : V) : univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
  calc
    _ = ∑ x : V, G.degree x := by
      rw [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]; simp [h]
    _ ≤ ∑ _ : V, G.maxDegree := sum_le_sum fun x _ => G.degree_le_maxDegree x
    _ = _ := by simp

/-- Adjacent ordered pairs are off-diagonal. Split their codegree mass at `B`;
there are at most `n*Δ` terms below or at the cutoff. -/
theorem adj_codeg_le (B : ℕ) :
    (∑ p : V × V with G.Adj p.1 p.2, (codeg G p.1 p.2 : ℝ)) ≤
      (B : ℝ) * (Fintype.card V : ℝ) * G.maxDegree + richMass G (B+1) := by
  classical
  let A := univ.filter (fun p : V × V => G.Adj p.1 p.2)
  let R (p : V × V) := p.1 ≠ p.2 ∧ B < codeg G p.1 p.2
  calc
    _ ≤ ∑ p ∈ A, ((B : ℝ) + if R p then (codeg G p.1 p.2 : ℝ) else 0) := by
      apply sum_le_sum; intro p hp
      have hxy : p.1 ≠ p.2 := (mem_filter.mp hp).2.ne
      by_cases h : B < codeg G p.1 p.2
      · simp [R, h, hxy]
      · simp [R, h]; exact_mod_cast le_of_not_gt h
    _ = (B : ℝ) * A.card + ∑ p ∈ A with R p, (codeg G p.1 p.2 : ℝ) := by
      simp [sum_add_distrib, sum_filter, mul_comm]
    _ ≤ (B : ℝ) * (Fintype.card V * G.maxDegree : ℕ) +
          ∑ p : V × V with R p, (codeg G p.1 p.2 : ℝ) := by
      apply add_le_add
      · gcongr; exact sep_card_adj_le G
      · exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ A))
          (fun _ _ _ => by positivity)
    _ = _ := by rw [richMass_succ_eq_sum_strict]; push_cast; dsimp [R]; ring

end NonFano.StarTest
