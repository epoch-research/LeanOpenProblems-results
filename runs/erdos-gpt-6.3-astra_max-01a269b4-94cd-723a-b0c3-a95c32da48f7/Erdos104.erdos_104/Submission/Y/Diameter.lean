import Submission.Y.Base

/-! Bound the number of centers witnessed by diameters by counting ordered
pairs at distance two and estimating the second moment of their degrees. -/

noncomputable section
namespace Erdos104.Count
open Erdos104 Cu A D Filter Topology Finset
open scoped Classical EuclideanGeometry
variable {P Q : Finset Pt}

private def diamEdge (z x : Pt) : ℝ := if A.sq (z - x) = 4 then 1 else 0

-- An ordered pair determines its midpoint.
private lemma diam_pairs (h : ∀ p ∈ Q, Diam P p) :
    (Q.card : ℝ) ≤ ∑ z ∈ P, ∑ x ∈ P, diamEdge z x := by
  unfold Diam at h
  choose! a ha b hb hab using h
  let E := (P ×ˢ P).filter fun e => A.sq (e.1 - e.2) = 4
  have hE : Q.card ≤ E.card := by
    refine card_le_card_of_injOn (fun p => (a p, b p)) ?_ ?_
    · intro p hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha p hp, hb p hp⟩, (hab p hp).1⟩
    · intro p hp q hq he
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      apply smul_right_injective Pt (two_ne_zero : (2 : ℝ) ≠ 0)
      change (2 : ℝ) • p = (2 : ℝ) • q
      rw [← (hab p hp).2, ← (hab q hq).2, h₁, h₂]
  refine (Nat.cast_le.mpr hE : (Q.card : ℝ) ≤ E.card).trans_eq ?_
  unfold E
  rw [← sum_boole, sum_product]
  rfl

-- Away from the diagonal, the side of the line through x and y distinguishes
-- the common neighbors. On the diagonal we use the full size of P.
private lemma diam_codegree (P : Finset Pt) (x y : Pt) :
    ∑ z ∈ P, diamEdge z x * diamEdge z y ≤ 2 + if x = y then (P.card : ℝ) else 0 := by
  let C := P.filter fun z => A.sq (z - x) = 4 ∧ A.sq (z - y) = 4
  have he : ∑ z ∈ P, diamEdge z x * diamEdge z y = (C.card : ℝ) := by
    unfold C
    rw [← sum_boole]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : A.sq (z - x) = 4 <;> simp [diamEdge, hz]
  rw [he]
  split
  · exact le_add_of_nonneg_of_le (by norm_num) (Nat.cast_le.mpr (card_filter_le _ _))
  · rename_i hxy
    have hc : C.card ≤ (univ : Finset Bool).card := by
      refine card_le_card_of_injOn (side · x y) (fun _ _ => mem_univ _) ?_
      intro z hz w hw hs
      obtain ⟨hzx, hzy⟩ := (mem_filter.mp hz).2
      obtain ⟨hwx, hwy⟩ := (mem_filter.mp hw).2
      exact fixed hxy (hzx.trans hwx.symm) (hzy.trans hwy.symm) hs
    rw [card_univ, Fintype.card_bool] at hc
    rw [add_zero]
    exact_mod_cast hc

theorem diameter (h : ∀ p ∈ Q, Diam P p) : (Q.card:ℝ)^2 ≤ 3 * (P.card:ℝ)^3 := by
  calc
    (Q.card : ℝ)^2 ≤ (∑ z ∈ P, ∑ x ∈ P, diamEdge z x)^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (diam_pairs h) _
    _ ≤ (P.card : ℝ) * ∑ z ∈ P, (∑ x ∈ P, diamEdge z x)^2 := sq_sum_le_card_mul_sum_sq
    _ = (P.card : ℝ) * ∑ x ∈ P, ∑ y ∈ P, ∑ z ∈ P, diamEdge z x * diamEdge z y := by
      simp_rw [pow_two, sum_mul_sum]
      rw [sum_comm]
      exact congrArg ((P.card : ℝ) * ·) (sum_congr rfl fun _ _ => sum_comm)
    _ ≤ (P.card : ℝ) * ∑ _x ∈ P, ((P.card : ℝ) * 2 + P.card) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => ?_) (Nat.cast_nonneg _)
      calc
        _ ≤ ∑ y ∈ P, (2 + if x = y then (P.card : ℝ) else 0) :=
          sum_le_sum fun y _ => diam_codegree P x y
        _ = _ := by simp [sum_add_distrib, hx, nsmul_eq_mul]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end Erdos104.Count
