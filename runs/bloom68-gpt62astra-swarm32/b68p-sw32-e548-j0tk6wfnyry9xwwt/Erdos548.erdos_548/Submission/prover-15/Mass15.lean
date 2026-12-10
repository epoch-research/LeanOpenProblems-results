import Submission.Lubell15

/-! The loss summed over the directed edges of the host graph. -/
namespace Erdos548.Main15
open Finset SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W]

noncomputable def ground (u v : W) : Finset W := (univ.erase u).erase v

@[simp] lemma mem_ground {u v x : W} : x ∈ ground u v ↔ x ≠ v ∧ x ≠ u := by simp [ground]
lemma ground_comm (u v : W) : ground u v = ground v u := by ext; simp [and_comm]

noncomputable def mass (G : SimpleGraph W) (P : W → Finset W → Prop) : ℚ :=
  ∑ u, ∑ v ∈ G.neighborFinset u, loss (ground u v) (P u)

lemma mass_flip (G : SimpleGraph W) (P : W → Finset W → Prop) :
    (∑ u, ∑ v ∈ G.neighborFinset u, loss (ground u v) (P v)) = mass G P := by
  classical
  have h (w : W) : G.neighborFinset w = univ.filter (G.Adj w) := by ext; simp
  simp only [mass, h, sum_filter]
  rw [sum_comm]; apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
  rw [@adj_comm _ G v u, ground_comm v u]

lemma mass_full (G : SimpleGraph W) (P : W → Finset W → Prop)
    (h : ∀ u v, G.Adj u v → ∀ S ⊆ ground u v, ¬ P u S) :
    mass G P = 2 * (G.edgeSet.ncard : ℚ) := by
  classical
  calc mass G P = ∑ u : W, ∑ _v ∈ G.neighborFinset u, (1:ℚ) := by
        apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v hv
        exact loss_false _ _ (h u v <| by simpa using hv)
    _ = 2 * (G.edgeFinset.card : ℚ) := by
        simp only [sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree]
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
    _ = _ := by rw [Set.ncard_eq_toFinset_card']; rfl

lemma mass_zero (G : SimpleGraph W) (P : W → Finset W → Prop) (h : ∀ u S, P u S) : mass G P = 0 := by
  exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => loss_true _ _ (fun S _ => h _ S)

lemma mass_glue (G : SimpleGraph W) {P Q R : W → Finset W → Prop}
    (h : ∀ u U, u ∉ U → ∀ A ⊆ U, P u A → Q u (U \ A) → R u U) :
    mass G R ≤ mass G P + mass G Q := by
  classical
  unfold mass
  rw [← sum_add_distrib]; apply sum_le_sum; intro u _
  rw [← sum_add_distrib]; apply sum_le_sum; intro v _
  exact loss_glue _ (fun U hU => h u U (fun hu => (mem_ground.mp (hU hu)).2 rfl))

lemma mass_unary (G : SimpleGraph W) {P Q : W → Finset W → Prop}
    (hQ : ∀ u, Monotone (Q u)) (h : ∀ u v, G.Adj u v → ∀ S ⊆ ground u v, P v S → Q u (insert v S)) :
    mass G Q ≤ Fintype.card W + mass G P := by
  classical
  have hlocal (u : W) : (∑ v ∈ G.neighborFinset u, loss (ground u v) (Q u) -
      (∑ v ∈ G.neighborFinset u, loss (ground u v) (P v))) ≤ 1 := by
    let X := (univ : Finset W).erase u
    let J (v : W) := loss (ground u v) (Q u) - loss (ground u v) (fun S => Q u (insert v S))
    have hJ (v : W) : 0 ≤ J v := sub_nonneg.mpr (loss_mono _ (fun S _ => hQ u (subset_insert _ _)))
    have hs : G.neighborFinset u ⊆ X := by
      intro v hv; exact mem_erase.mpr ⟨(G.mem_neighborFinset u v |>.mp hv).ne.symm, mem_univ v⟩
    have hj1 : (∑ v ∈ X, J v) = bad (Q u) ∅ - bad (Q u) X := pivot_exact X _
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ v ∈ G.neighborFinset u, J v := by
           apply sum_le_sum; intro v hv; apply sub_le_sub_left
           exact loss_mono _ (h u v (by simpa using hv))
         _ ≤ ∑ v ∈ X, J v := sum_le_sum_of_subset_of_nonneg hs (fun v _ _ => hJ v)
         _ ≤ 1 := by rw [hj1]; unfold bad; split <;> split <;> norm_num
  rw [← mass_flip G P]
  have hsum := sum_le_sum (s := (univ : Finset W)) (fun u _ => hlocal u)
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hsum
  exact sub_le_iff_le_add.mp hsum

end Erdos548.Main15
