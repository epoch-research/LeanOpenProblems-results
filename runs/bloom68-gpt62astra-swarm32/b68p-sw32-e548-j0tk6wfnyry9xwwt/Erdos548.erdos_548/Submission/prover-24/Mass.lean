import Submission.Lubell

/-! # Total mass of rooted obstructions on darts -/
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Erdos548.Rank
variable {W : Type*} [Fintype W]

lemma loss_anti (X : Finset W) (P R : Finset W → Prop)
    (h : ∀ S ⊆ X, P S → R S) : loss X R ≤ loss X P := by
  apply avg_mono; intro s hs
  by_cases hp : P s
  · simp [bad,hp,h s hs hp]
  · unfold bad; split <;> simp_all

def ground (u v : W) : Finset W := (univ.erase u).erase v

theorem ground_comm (u v : W) : ground u v = ground v u := by
  ext z; simp [ground, and_comm]

variable (G : SimpleGraph W)
def mass (P : W → Finset W → Prop) : ℚ :=
  ∑ u : W, ∑ v ∈ G.neighborFinset u, loss (ground u v) (P u)

lemma reverse_mass (P : W → Finset W → Prop) :
    (∑ u : W, ∑ v ∈ G.neighborFinset u, loss (ground u v) (P v)) = mass G P := by
  simp only [mass, G.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  rw [G.adj_comm v u, ground_comm v u]

theorem mass_unary {P R : W → Finset W → Prop}
    (hr : ∀ u, Monotone (R u))
    (hglue : ∀ u v, G.Adj u v → ∀ S ⊆ ground u v, P v S → R u (insert v S)) :
    mass G R ≤ (Fintype.card W : ℚ) + mass G P := by
  have hlocal (u : W) : (∑ v ∈ G.neighborFinset u, loss (ground u v) (R u)) ≤
      1 + ∑ v ∈ G.neighborFinset u, loss (ground u v) (P v) := by
    let X : Finset W := univ.erase u
    let d (v : W) : ℚ := loss (ground u v) (R u) - loss (ground u v) (fun S => R u (insert v S))
    have dpos (v : W) : 0 ≤ d v := sub_nonneg.mpr <| loss_anti _ _ _
      fun S _ hs => hr u (subset_insert v S) hs
    have dsum : (∑ v ∈ G.neighborFinset u, d v) ≤ 1 := by
      have hs : G.neighborFinset u ⊆ X := fun v hv => mem_erase.mpr
        ⟨(G.mem_neighborFinset u v |>.mp hv).ne.symm, mem_univ _⟩
      apply (sum_le_sum_of_subset_of_nonneg hs fun v _ _ => dpos v).trans
      change ∑ v ∈ X, (avg (X.erase v) (bad (R u)) - avg (X.erase v) (fun s => bad (R u) (insert v s))) ≤ 1
      rw [pivot]; unfold bad; split <;> split <;> norm_num
    calc
      _ ≤ ∑ v ∈ G.neighborFinset u, (d v + loss (ground u v) (P v)) := by
        apply Finset.sum_le_sum; intro v hv
        have hi := loss_anti (ground u v) (P v) (fun S => R u (insert v S))
          (hglue u v ((G.mem_neighborFinset u v).mp hv))
        dsimp [d]; linarith
      _ ≤ _ := by rw [Finset.sum_add_distrib]; gcongr
  calc
    mass G R ≤ ∑ u : W, (1 + ∑ v ∈ G.neighborFinset u, loss (ground u v) (P v)) :=
      sum_le_sum fun u _ => hlocal u
    _ = _ := by rw [Finset.sum_add_distrib, reverse_mass]; simp

theorem mass_merge {P Q R : W → Finset W → Prop}
    (hglue : ∀ u v, G.Adj u v → ∀ S ⊆ ground u v, ∀ A ⊆ S, P u A → Q u (S \ A) → R u S) :
    mass G R ≤ mass G P + mass G Q := by
  simp only [mass, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro u _
  apply Finset.sum_le_sum; intro v hv
  exact loss_subadd _ _ _ _ (hglue u v ((G.mem_neighborFinset u v).mp hv))

lemma mass_zero {P : W → Finset W → Prop}
    (hP : ∀ u v, G.Adj u v → ∀ S ⊆ ground u v, P u S) : mass G P = 0 := by
  apply Finset.sum_eq_zero; intro u _
  apply Finset.sum_eq_zero; intro v hv
  change avg (ground u v) _ = 0
  rw [← avg_const (ground u v) 0]
  apply avg_congr; intro s hs
  simp [bad,hP u v ((G.mem_neighborFinset u v).mp hv) s hs]

lemma mass_full {P : W → Finset W → Prop}
    (hP : ∀ u v, G.Adj u v → ∀ S ⊆ ground u v, ¬P u S) :
    mass G P = 2 * (G.edgeSet.ncard : ℚ) := by
  have hfull (u : W) : (∑ v ∈ G.neighborFinset u, loss (ground u v) (P u)) = (G.degree u : ℚ) := by
    calc
      _ = ∑ _v ∈ G.neighborFinset u, (1 : ℚ) := by
        apply sum_congr rfl; intro v hv
        change avg (ground u v) _ = 1
        rw [← avg_const (ground u v) 1]
        apply avg_congr; intro s hs
        simp [bad, hP u v ((G.mem_neighborFinset u v).mp hv) s hs]
      _ = _ := by simp
  have e : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  simp only [mass, hfull, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, e, Nat.cast_mul, Nat.cast_ofNat]

end Erdos548.Rank
