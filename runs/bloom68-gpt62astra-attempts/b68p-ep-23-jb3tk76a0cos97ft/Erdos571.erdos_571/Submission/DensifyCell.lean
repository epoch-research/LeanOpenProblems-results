import Submission.RegCounting

/-!
# The edge-neighbourhood count for the Erdős–Simonovits reduction

Fix `x` and put `s = N(x)`. Write `f(v) = |N(v) ∩ s|`. Summing the
ordered edge count between `N(y)` and `s` over `y ∈ s` gives `∑ f(v)^2`.
Cauchy–Schwarz finds an **edge** `xy` whose two neighbourhoods span at
least `d³/n` ordered edges. We bound the cost of removing both anchors.
-/

namespace E571.Densify
open SimpleGraph Finset E571.Reg
noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
/-- The host for the old graph; neither anchor is in it. -/
def cell (x y : V) : Finset V := (G.neighborFinset x ∪ G.neighborFinset y) \ {x,y}

open scoped Classical in
lemma mem_cell {x y z : V} : z ∈ cell G x y ↔
    (G.Adj x z ∨ G.Adj y z) ∧ z ≠ x ∧ z ≠ y := by
  simp [cell, not_or]

open scoped Classical in
private lemma sum_neighborhood_mass (s : Finset V) :
    ∑ y ∈ s, mass G (G.neighborFinset y) s = ∑ v, (row G s v)^2 := by
  classical
  simp only [mass, neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [pow_two]
  conv_rhs => lhs; unfold row
  rw [sum_mul]
  exact sum_congr rfl fun y _ => by by_cases h : G.Adj y v <;> simp [entry, G.adj_comm v y,h]

omit [Fintype V] in
open scoped Classical in
/-- Sum of the two-sided degrees on an induced vertex set, in terms of ordinary edges. -/
lemma mass_induce (s : Finset V) : mass G s s = 2 * (#(G.induce (s : Set V)).edgeFinset : ℝ) := by
  classical
  rw [mass, ← sum_attach, ← univ_eq_attach]
  simp only [row_induce, ← Nat.cast_sum, sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

open scoped Classical in
/-- Local second moment, with the loss from deleting the endpoints charged explicitly. -/
theorem exists_dense_cell {n d K : ℕ} (H : Host n) (hn : 0 < n) (hd : 0 < d)
    (hreg : H.Regular d K) : ∃ x y, H.G.Adj x y ∧ #(cell H.G x y) ≤ 2*K*d ∧
      (d:ℝ)^3 ≤ n * (2 * (#(H.G.induce (cell H.G x y : Set (Fin n))).edgeFinset : ℝ) + 4*K*d) := by
  classical
  let x : Fin n := ⟨0, hn⟩
  let s := H.G.neighborFinset x
  have hdeg : #s = H.G.degree x := rfl
  have hs : d ≤ #s := hdeg ▸ (hreg x).1
  have hs' : (0:ℝ) < #s := by exact_mod_cast hd.trans_le hs
  let M (y : Fin n) := mass H.G (H.G.neighborFinset y) s
  obtain ⟨y, hy, hmax⟩ := exists_max_image s M (card_pos.mp (hd.trans_le hs))
  have hxy := (H.G.mem_neighborFinset x y).mp hy
  have hsum : (#s : ℝ) * d ≤ ∑ v, row H.G s v := by
    change _ ≤ mass H.G univ s
    rw [mass_symm, mass]
    calc
      _ = ∑ _ ∈ s, (d:ℝ) := by simp
      _ ≤ _ := sum_le_sum fun v _ => by rw [row_univ]; exact_mod_cast (hreg v).1
  have hsq := sq_sum_le_card_mul_sum_sq (s := univ) (f := row H.G s)
  simp only [card_univ, Fintype.card_fin] at hsq
  have hu : ∑ v, (row H.G s v)^2 ≤ (#s:ℝ) * M y := by
    rw [← sum_neighborhood_mass]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := s) (g := fun _ => M y) hmax
  have hprod := (pow_le_pow_left₀ (by positivity) hsum 2).trans
    (hsq.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)))
  have hc : (#s:ℝ) * (d:ℝ)^2 ≤ n * M y := (mul_le_mul_iff_right₀ hs').mp (by
    convert hprod using 1 <;> ring)
  have hdense : (d:ℝ)^3 ≤ n * M y := calc
    _ = (d:ℝ) * d^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (d:ℝ) ≤ #s) (sq_nonneg _)).trans hc
  let u := s ∪ H.G.neighborFinset y
  have hww : ({x,y} : Finset (Fin n)) ⊆ u := by
    simp [insert_subset_iff, u,s, hxy, hxy.symm]
  have hloss := mass_sdiff_loss H.G hww
  have hrow (v : Fin n) : row H.G u v ≤ (K:ℝ)*d := calc
    _ ≤ row H.G univ v := row_mono H.G (subset_univ _) _
    _ = _ := row_univ ..
    _ ≤ _ := by exact_mod_cast (hreg v).2
  have hbad : mass H.G {x,y} u ≤ 2 * ((K:ℝ)*d) := by
    simp only [mass, sum_insert (show x ∉ ({y} : Finset _) by simpa using hxy.ne), sum_singleton]
    linarith only [hrow x,hrow y]
  have hM : M y ≤ mass H.G u u := mass_mono H.G subset_union_right subset_union_left
  have hcell : u \ {x,y} = cell H.G x y := by ext v; simp [cell,u,s]
  rw [hcell] at hloss
  rw [mass_induce _ (cell H.G x y)] at hloss
  refine ⟨x,y,hxy,?_,hdense.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))⟩
  · rw [← hcell]
    apply (card_le_card sdiff_subset).trans
    have hh := card_union_le s (H.G.neighborFinset y)
    rw [hdeg, card_neighborFinset_eq_degree] at hh
    exact hh.trans (by rw [two_mul, add_mul]; exact add_le_add (hreg x).2 (hreg y).2)
  · linarith only [hM,hloss,hbad]

end
end E571.Densify
