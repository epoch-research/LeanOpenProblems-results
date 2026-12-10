import Submission.SeqAPI

/-! # The path charge of a layout

The sum over the middle vertex of a two-path is compared to the reciprocal
of its endpoints' codegree. Each exceptional *path*, not just an exceptional
endpoint pair, is allowed one extra unit in this comparison.
-/
namespace E713.Normalize
open Finset SimpleGraph Capture
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- Oriented edges of the graph. Both orientations are included. -/
def arcs (G : SimpleGraph V) : Finset (V × V) := univ.filter fun a => G.Adj a.1 a.2

@[simp] lemma mem_arcs {G : SimpleGraph V} {a : V × V} : a ∈ arcs G ↔ G.Adj a.1 a.2 := by
  simp [arcs]

lemma arcs_rows (G : SimpleGraph V) (f : V → V → ℝ) :
    (∑ a ∈ arcs G, f a.1 a.2) = ∑ u, ∑ v ∈ N G u, f u v := by
  have row (u : V) : N G u = univ.filter (G.Adj u) := by ext; simp
  simp only [arcs, sum_filter, Fintype.sum_prod_type, row]

lemma arcs_flip (G : SimpleGraph V) (f : V → V → ℝ) :
    (∑ a ∈ arcs G, f a.2 a.1) = ∑ a ∈ arcs G, f a.1 a.2 := by
  simp only [arcs, sum_filter, Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  rw [G.adj_comm]

lemma arcs_src (G : SimpleGraph V) (f : V → ℝ) :
    (∑ a ∈ arcs G, f a.1) = ∑ u, (G.degree u : ℝ) * f u := by
  rw [arcs_rows G (fun u _ => f u)]
  simp only [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]

lemma sum_deg (G : SimpleGraph V) : ∑ u, (G.degree u : ℝ) = 2 * ec G := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

lemma arcs_one (G : SimpleGraph V) : (∑ _a ∈ arcs G, (1 : ℝ)) = 2 * ec G := by
  simpa only [mul_one] using (arcs_src G (fun _ => 1)).trans (by simpa using sum_deg G)

/-- `Q` in the numerical bound: sum of the directed weight times the degree
at the head. -/
def charge {G : SimpleGraph V} (L : Layout G) : ℝ :=
  ∑ a ∈ arcs G, (G.degree a.2 : ℝ) / (L.chunk a.1 a.2).card

lemma chunk_pos {G : SimpleGraph V} (L : Layout G) {u v : V} (h : G.Adj u v) :
    0 < (L.chunk u v).card := card_pos.mpr ⟨v, L.self u v h⟩

private def outside {G : SimpleGraph V} (L : Layout G) (u x v : V) :=
  ∃ w, G.Adj u w ∧ G.Adj x w ∧ w ∉ L.chunk u v

private lemma err_rows {G : SimpleGraph V} (L : Layout G) :
    (layoutErr L : ℝ) = ∑ u, ∑ x, ∑ v ∈ common G u x, if outside L u x v then (1:ℝ) else 0 := by
  have fiber (u x : V) : common G u x = univ.filter (fun v => G.Adj u v ∧ G.Adj x v) := by
    ext; simp
  simp only [layoutErr, card_filter, Fintype.sum_prod_type, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, fiber, sum_filter, outside]
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro v _
  by_cases hu : G.Adj u v <;> by_cases hx : G.Adj x v <;> simp [hu, hx]
  by_cases hw : ∃ w, G.Adj u w ∧ G.Adj x w ∧ w ∉ L.chunk u v <;> simp [hw]

private lemma charge_rows {G : SimpleGraph V} (L : Layout G) :
    charge L = ∑ u, ∑ x, ∑ v ∈ common G u x, 1 / ((L.chunk u v).card : ℝ) := by
  have row (v : V) : univ.filter (fun x => G.Adj x v) = N G v := by ext; simp [G.adj_comm (v := v)]
  have count (u v : V) : (G.degree v : ℝ) / (L.chunk u v).card =
      ∑ x, if G.Adj x v then 1 / ((L.chunk u v).card : ℝ) else 0 := by
    rw [← sum_filter, row]; simp [div_eq_mul_inv]
  rw [charge, arcs_rows G (fun u v => (G.degree v : ℝ) / (L.chunk u v).card)]
  simp_rw [count]
  apply sum_congr rfl; intro u _; rw [sum_comm]
  apply sum_congr rfl; intro x _; rw [← sum_filter]
  have eq : (N G u).filter (fun v => G.Adj x v) = common G u x := by ext; simp
  rw [eq]

/-- Good paths use at most one unit per endpoint pair in total. On every
other path positivity of the chunk size bounds the charge by one. This does
not require any partition identity for the chunks. -/
theorem charge_le {G : SimpleGraph V} (L : Layout G) :
    charge L ≤ (Fintype.card V : ℝ)^2 + layoutErr L := by
  have pay (u x v : V) (hv : v ∈ common G u x) :
      1 / ((L.chunk u v).card : ℝ) ≤ 1 / ((common G u x).card : ℝ) +
        if outside L u x v then (1 : ℝ) else 0 := by
    have hC : 0 < ((common G u x).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨v,hv⟩)
    by_cases bad : outside L u x v
    · rw [if_pos bad]
      have hp : (1:ℝ) ≤ (L.chunk u v).card := by exact_mod_cast chunk_pos L (memCommon.mp hv).1
      exact ((div_le_one (by linarith : 0 < ((L.chunk u v).card : ℝ))).mpr hp).trans
        (le_add_of_nonneg_left (one_div_nonneg.mpr hC.le))
    · rw [if_neg bad, add_zero]
      apply one_div_le_one_div_of_le hC
      apply Nat.cast_le.mpr; apply card_le_card; intro w hw
      exact not_not.mp fun hn => bad ⟨w,(memCommon.mp hw).1,(memCommon.mp hw).2,hn⟩
  have pair (u x : V) : (∑ v ∈ common G u x, 1 / ((L.chunk u v).card : ℝ)) ≤
      1 + ∑ v ∈ common G u x, if outside L u x v then (1 : ℝ) else 0 := by
    have h := sum_le_sum (s := common G u x) (fun v hv => pay u x v hv)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h
    apply h.trans; apply add_le_add_left
    by_cases hz : (common G u x).card = 0 <;> simp [hz]
  rw [charge_rows, err_rows]
  have h := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun x _ => pair u x
  simpa only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sq] using h

end
end E713.Normalize
