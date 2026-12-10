import Submission.Average

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Erdos548
open Average

variable {W : Type*} [Fintype W] (G : SimpleGraph W)

def ground (u v : W) : Finset W := (univ.erase u).erase v
lemma ground_comm (u v : W) : ground u v = ground v u := by ext z; simp [ground, and_comm]

def mass (P : W → Finset W → Prop) : ℚ :=
  ∑ u : W, ∑ v ∈ G.neighborFinset u, tau (ground u v) (P u)

lemma reverse_mass (P : W → Finset W → Prop) :
    (∑ u : W, ∑ v ∈ G.neighborFinset u, tau (ground u v) (P v)) = mass G P := by
  simp only [mass, G.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  rw [G.adj_comm v u, ground_comm v u]

/-- Adding a new root attached to the old one charges at most one per host vertex. -/
theorem mass_unary {P R : W → Finset W → Prop}
    (hr : ∀ u, Monotone (R u))
    (hglue : ∀ u v, G.Adj u v → ∀ S ⊆ ground u v, P v S → R u (insert v S)) :
    mass G R ≤ (Fintype.card W : ℚ) + mass G P := by
  have hlocal (u : W) : (∑ v ∈ G.neighborFinset u, tau (ground u v) (R u)) ≤
      1 + ∑ v ∈ G.neighborFinset u, tau (ground u v) (P v) := by
    let X : Finset W := univ.erase u
    let d (v : W) : ℚ := tau (ground u v) (R u) - tau (ground u v) (fun S => R u (insert v S))
    have dpos (v : W) : 0 ≤ d v := sub_nonneg.mpr <| anti _
      fun S _ hs => hr u (subset_insert v S) hs
    have dsum : (∑ v ∈ G.neighborFinset u, d v) ≤ 1 := by
      have hs : G.neighborFinset u ⊆ X := fun v hv => mem_erase.mpr
        ⟨(G.mem_neighborFinset u v |>.mp hv).ne.symm, mem_univ _⟩
      exact (sum_le_sum_of_subset_of_nonneg hs fun v _ _ => dpos v).trans (tau_piv X (R u))
    calc
      _ ≤ ∑ v ∈ G.neighborFinset u, (d v + tau (ground u v) (P v)) := by
        apply Finset.sum_le_sum; intro v hv
        have hi := anti (ground u v) (hglue u v ((G.mem_neighborFinset u v).mp hv))
        dsimp [d]; linarith
      _ ≤ _ := by rw [Finset.sum_add_distrib]; gcongr
  calc
    mass G R ≤ ∑ u : W, (1 + ∑ v ∈ G.neighborFinset u, tau (ground u v) (P v)) :=
      sum_le_sum fun u _ => hlocal u
    _ = _ := by rw [Finset.sum_add_distrib, reverse_mass]; simp

theorem mass_merge {P Q R : W → Finset W → Prop}
    (hglue : ∀ u v, G.Adj u v → ∀ S ⊆ ground u v, ∀ A ⊆ S, P u A → Q u (S \ A) → R u S) :
    mass G R ≤ mass G P + mass G Q := by
  simp only [mass, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro u _
  apply Finset.sum_le_sum; intro v hv
  exact Average.merge (ground u v) (P u) (Q u) (R u) (hglue u v ((G.mem_neighborFinset u v).mp hv))

lemma mass_zero {P : W → Finset W → Prop}
    (hP : ∀ u v, G.Adj u v → ∀ S ⊆ ground u v, P u S) : mass G P = 0 := by
  apply Finset.sum_eq_zero; intro u _
  apply Finset.sum_eq_zero; intro v hv
  exact tau_true _ _ (hP u v ((G.mem_neighborFinset u v).mp hv))

lemma mass_full {P : W → Finset W → Prop}
    (hP : ∀ u v, G.Adj u v → ∀ S ⊆ ground u v, ¬P u S) :
    mass G P = 2 * (G.edgeSet.ncard : ℚ) := by
  have hfull (u : W) : (∑ v ∈ G.neighborFinset u, tau (ground u v) (P u)) = (G.degree u : ℚ) := by
    calc
      _ = ∑ _v ∈ G.neighborFinset u, (1 : ℚ) := Finset.sum_congr rfl fun v hv =>
        tau_false _ _ (hP u v ((G.mem_neighborFinset u v).mp hv))
      _ = _ := by simp
  have e : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  simp only [mass, hfull, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, e, Nat.cast_mul, Nat.cast_ofNat]

end Erdos548
