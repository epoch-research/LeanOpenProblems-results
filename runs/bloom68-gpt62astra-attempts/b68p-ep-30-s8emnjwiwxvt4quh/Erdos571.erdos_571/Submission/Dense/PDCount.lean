import Submission.Reduction.PARegular

/-! The four-walk count behind Erdős–Simonovits densification. Fix `u` and
sum the squares of the degrees *into its neighborhood*. The averaging is
over a neighbor `v`, so the two new centers are themselves adjacent. -/
namespace PP.PD
open SimpleGraph Finset PA
noncomputable section
open Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V)

private theorem row_all (v : V) : row G univ v = G.degree v := by
  rw [row, ← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree]

theorem sum_rows (U : Finset V) : ∑ w, row G U w = ∑ v ∈ U, G.degree v := by
  rw [← arcs_rows, arcs_comm, arcs_rows]; simp only [row_all]

theorem sum_row_squares (U : Finset V) :
    ∑ w, (row G U w)^2 = ∑ v ∈ U, arcs G (G.neighborFinset v) U := by
  simp_rw [arcs_rows, G.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro w _
  simp_rw [show ∀ v, G.Adj v w ↔ G.Adj w v from fun z => G.adj_comm z w]
  rw [← sum_filter]; simp [row, pow_two]

/-- An adjacent pair with at least `d³/(K*m)` ordered edges between its
neighborhoods. We have not yet discarded centers. -/
theorem dense_pair {m d K : ℕ} (G : SimpleGraph (Fin m)) (hm : 0 < m) (hd : 0 < d)
    (hlo : ∀ v, d ≤ G.degree v) (hhi : ∀ v, G.degree v ≤ K*d) :
    ∃ u v, G.Adj u v ∧ d^3 ≤ m*K*arcs G (G.neighborFinset v) (G.neighborFinset u) := by
  let u : Fin m := ⟨0,hm⟩
  let U := G.neighborFinset u
  have hU : U.card = G.degree u := card_neighborFinset_eq_degree ..
  have hsum : d^2 ≤ ∑ w, row G U w := calc
    _ ≤ U.card*d := by rw [sq,hU]; gcongr; exact hlo u
    _ = ∑ _v ∈ U, d := by simp
    _ ≤ _ := by rw [sum_rows]; exact sum_le_sum fun v _ => hlo v
  obtain ⟨v,hv,hmx⟩ := exists_max_image U (fun v => arcs G (G.neighborFinset v) U)
    (card_pos.mp (hU ▸ hd.trans_le (hlo u)))
  let k := arcs G (G.neighborFinset v) U
  have hs : ∑ w ∈ U, arcs G (G.neighborFinset w) U ≤ (K*d)*k := calc
    _ ≤ ∑ _w ∈ U, k := sum_le_sum hmx
    _ = U.card*k := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hU.le.trans (hhi u))
  refine ⟨u,v,(G.mem_neighborFinset u v).mp hv,Nat.le_of_mul_le_mul_right ?_ hd⟩
  calc d^3*d = (d^2)^2 := by ring
       _ ≤ (∑ w, row G U w)^2 := by gcongr
       _ ≤ m * ∑ w, (row G U w)^2 := by simpa only [card_univ,Fintype.card_fin,Nat.cast_id] using
            (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=row G U))
       _ ≤ m*((K*d)*k) := by rw [sum_row_squares]; gcongr
       _ = m*K*k*d := by ring

/-- Use the *induced graph on the remaining vertices*, not a spanning graph
with isolates: its order, paid for by the sparse upper, is at most `2Kd`. -/
def window (u v : V) := (G.neighborFinset u ∪ G.neighborFinset v) \ {u,v}

theorem mem_window {u v w : V} (hw : w ∈ window G u v) :
    (G.Adj u w ∨ G.Adj v w) ∧ w ≠ u ∧ w ≠ v := by
  simpa only [window,mem_sdiff,mem_union,mem_neighborFinset,mem_insert,mem_singleton,not_or] using hw

theorem window_size {u v : V} {D : ℕ} (hu : G.degree u ≤ D) (hv : G.degree v ≤ D) :
    (window G u v).card ≤ 2*D := by
  apply (card_le_card sdiff_subset).trans
  exact (card_union_le ..).trans (by simpa only [card_neighborFinset_eq_degree,two_mul] using Nat.add_le_add hu hv)

theorem arcs_le_window {u v : V} {D : ℕ} (hhi : ∀ w, G.degree w ≤ D) :
    arcs G (G.neighborFinset v) (G.neighborFinset u) ≤
      4*D + 2*(G.induce (window G u v : Set V)).edgeFinset.card := by
  let S := G.neighborFinset u ∪ G.neighborFinset v
  have ha : arcs G {u,v} S ≤ 2*D := calc
    _ ≤ ∑ _w ∈ ({u,v} : Finset V), D := by
      rw [arcs_rows]; apply sum_le_sum; intro w _
      exact (row_mono G (subset_univ _) w).trans ((row_all ..).le.trans (hhi w))
    _ ≤ 2*D := by simp only [sum_const,smul_eq_mul]; gcongr; exact card_le_two
  have h := arcs_delete_le G S {u,v}
  rw [arcs_induce G (S \ {u,v})] at h
  calc _ ≤ arcs G S S := arcs_mono G subset_union_right subset_union_left
       _ ≤ _ := h.trans (by change _ ≤ 4*D + 2*(G.induce (↑(S \ {u,v}) : Set V)).edgeFinset.card; omega)

end
end PP.PD
