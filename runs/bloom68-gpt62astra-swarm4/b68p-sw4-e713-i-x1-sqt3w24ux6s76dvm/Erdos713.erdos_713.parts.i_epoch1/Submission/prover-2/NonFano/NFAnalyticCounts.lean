import Submission.NonFano.NFGeometryDefs

/-! # Degree moments, pair defect and trimming

All counts are for ordered pairs in the original label set, even after high-degree
vertices have been isolated. No codegree cap is assumed. -/

namespace NonFano.Geo.Analytic
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n))

private def arc (x y : Fin n) : ℕ := if G.Adj x y then 1 else 0

private lemma sum_arc (x : Fin n) : ∑ y, arc G x y = G.degree x := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
  rfl

private lemma sum_arc_col (y : Fin n) : ∑ x, arc G x y = G.degree y := by
  simpa only [arc, G.adj_comm y] using sum_arc G y

private lemma cn_expansion (x y : Fin n) :
    cn G x y = ∑ z, arc G z x * arc G z y := by
  rw [cn, card_filter]
  apply sum_congr rfl; intro z _
  rw [G.adj_comm x z, G.adj_comm y z]
  by_cases hx : G.Adj z x <;> by_cases hy : G.Adj z y <;> simp [arc,hx,hy]

lemma cn_diag (x : Fin n) : cn G x x = G.degree x := by
  simp only [cn, and_self, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]

/-- Count ordered two-step walks by their middle vertex. -/
lemma sum_cn_eq_degree_sq : (∑ x, ∑ y, cn G x y) = ∑ v, G.degree v ^ 2 := by
  simp_rw [cn_expansion]
  conv_lhs => enter [2,x]; rw [sum_comm]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_arc, ← sum_mul, sum_arc, sq]

private lemma offdiag_add_diag :
    (∑ x, ∑ y, if x = y then 0 else cn G x y) + (∑ x, G.degree x) =
      ∑ x, ∑ y, cn G x y := by
  rw [← sum_add_distrib]; apply sum_congr rfl; intro x _
  have hd : G.degree x = ∑ y, if x = y then cn G x y else 0 := by simp [cn_diag]
  rw [hd, ← sum_add_distrib]; apply sum_congr rfl; intro y _
  by_cases h : x = y <;> simp [h]

/-- Off-diagonal codegrees count ordered non-returning two-step walks. -/
lemma wedges_eq_offdiag : (∑ v, G.degree v * (G.degree v - 1)) =
    ∑ x, ∑ y, if x = y then 0 else cn G x y := by
  apply Nat.add_right_cancel (m := ∑ x, G.degree x)
  rw [offdiag_add_diag, sum_cn_eq_degree_sq, ← sum_add_distrib]
  apply sum_congr rfl; intro x _
  cases G.degree x with
  | zero => decide
  | succ d => simp only [Nat.succ_sub_one]; ring

lemma offdiag_le : (∑ x, ∑ y, if x = y then 0 else cn G x y) ≤ n^2 + excess G := by
  calc
    _ ≤ ∑ x, ∑ y, (1 + if x = y then 0 else cn G x y - 1) := by
      apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
      by_cases h : x = y <;> simp only [h, if_true, if_false] <;> omega
    _ = _ := by
      simp [sum_add_distrib, excess, sq]
      apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
      by_cases h : x = y <;> simp [h]

/-- Useful form of the upper second moment, including the diagonal. -/
lemma degree_sq_le : (∑ v, G.degree v ^ 2) ≤ n^2 + excess G + ∑ v, G.degree v := by
  rw [← sum_cn_eq_degree_sq, ← offdiag_add_diag]
  exact Nat.add_le_add_right (offdiag_le G) _

/-- On distinct pairs of codegree `c`, the bad weight plus `c` is at most
`1 + 4*(c-1)_+`: this pays both for the holes and for *weighted* multiple
pairs. On the diagonal it is `1 + 2*degree`. -/
lemma badMass_add_degree_sq_le :
    badMass G + (∑ v, G.degree v ^ 2) ≤ n^2 + 4 * excess G + 2 * ∑ v, G.degree v := by
  rw [← sum_cn_eq_degree_sq, badMass, ← sum_add_distrib]
  calc
    _ ≤ ∑ x, ∑ y, (1 + 4 * (if x = y then 0 else cn G x y - 1) +
        (if x = y then 2 * G.degree x else 0)) := by
      apply sum_le_sum; intro x _; rw [← sum_add_distrib]; apply sum_le_sum; intro y _
      rw [uniq_of_cn]
      by_cases h : x = y
      · subst y; simp [cn_diag]; omega
      · by_cases h1 : cn G x y = 1 <;> simp [h,h1]; omega
    _ = _ := by
      simp [sum_add_distrib, ← mul_sum, excess, sq]
      simp only [mul_sum]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
      by_cases h : x = y <;> simp [h]

lemma cn_mono {H : SimpleGraph (Fin n)} (h : H ≤ G) (x y : Fin n) : cn H x y ≤ cn G x y :=
  card_le_card fun _ hz => mem_filter.mpr ⟨mem_univ _, h (mem_filter.mp hz).2.1, h (mem_filter.mp hz).2.2⟩

lemma excess_mono {H : SimpleGraph (Fin n)} (h : H ≤ G) : excess H ≤ excess G := by
  unfold excess; apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
  by_cases e : x = y
  · simp [e]
  · simpa [e] using Nat.sub_le_sub_right (cn_mono G h x y) 1

/-- The low-degree induced graph with all discarded vertices kept as isolates. -/
def trim (D : ℕ) : SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∧ G.degree x ≤ D ∧ G.degree y ≤ D
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

lemma trim_le (D : ℕ) : trim G D ≤ G := fun _ _ h => h.1

lemma degree_trim_le (D : ℕ) (x : Fin n) : (trim G D).degree x ≤ D := by
  by_cases h : G.degree x ≤ D
  · exact ((trim G D).degree_le_of_le (v := x) (trim_le G D)).trans h
  · have hz : (trim G D).degree x = 0 := (trim G D).degree_eq_zero x |>.mpr fun y hy => h hy.2.1
    omega

/-- Twice the degree sum of the discarded vertices pays for *both* ends of
all removed edges, also when a removed edge joins two discarded vertices. -/
lemma degree_sum_trim (D : ℕ) : (∑ x, G.degree x) ≤ (∑ x, (trim G D).degree x) +
    2 * ∑ x, (if D < G.degree x then G.degree x else 0) := by
  have pt (x y : Fin n) : arc G x y ≤ arc (trim G D) x y +
      (if D < G.degree x then arc G x y else 0) +
      (if D < G.degree y then arc G x y else 0) := by
    by_cases hx : G.degree x ≤ D <;> by_cases hy : G.degree y ≤ D <;>
      by_cases ha : G.Adj x y <;> simp [arc, trim, ha, hx, hy, not_lt.mpr, Nat.lt_of_not_ge]
  have hs := sum_le_sum (s := (univ : Finset (Fin n))) (fun x _ =>
    sum_le_sum (s := (univ : Finset (Fin n))) (fun y _ => pt x y))
  have col : (∑ x, ∑ y, if D < G.degree y then arc G x y else 0) =
      ∑ y, if D < G.degree y then G.degree y else 0 := by
    rw [sum_comm]; apply sum_congr rfl; intro y _; split_ifs <;> simp [*,sum_arc_col]
  have row (x : Fin n) : (∑ y, if D < G.degree x then arc G x y else 0) =
      if D < G.degree x then G.degree x else 0 := by split_ifs <;> simp [*,sum_arc]
  simpa only [sum_add_distrib,sum_arc,row,col,two_mul,add_assoc] using hs

end
end NonFano.Geo.Analytic
