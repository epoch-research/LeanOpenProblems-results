import FormalConjecturesUtil

/-! Summing rooted obstructions over directed edges of a finite host graph. -/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Erdos548.RootMass6

/-- The finite-set hitting deficit and the laws required of it. -/
structure Kernel (W : Type*) where
  tau : Finset W → (Finset W → Prop) → ℚ
  anti (X : Finset W) (P R : Finset W → Prop) :
    (∀ S ⊆ X, P S → R S) → tau X R ≤ tau X P
  merge (X : Finset W) (P Q R : Finset W → Prop) :
    Monotone R → (∀ S ⊆ X, ∀ A ⊆ S, P A → Q (S \ A) → R S) →
    tau X R ≤ tau X P + tau X Q
  piv (X : Finset W) (P : Finset W → Prop) : Monotone P →
    (∑ v ∈ X, (tau (X.erase v) P - tau (X.erase v) (fun S => P (insert v S)))) ≤ 1
  vanish (X : Finset W) (P : Finset W → Prop) : (∀ S ⊆ X, P S) → tau X P = 0
  full (X : Finset W) (P : Finset W → Prop) : (∀ S ⊆ X, ¬P S) → tau X P = 1

variable {W : Type*} [Fintype W] (G : SimpleGraph W) (K : Kernel W)

def ground (u v : W) : Finset W := (univ.erase u).erase v

theorem ground_comm (u v : W) : ground u v = ground v u := by
  ext z; simp [ground, and_comm]

/-- Total directed-edge mass of blocked rooted realizations. -/
def mass (P : W → Finset W → Prop) : ℚ :=
  ∑ u : W, ∑ v ∈ G.neighborFinset u, K.tau (ground u v) (P u)

lemma reverse_mass (P : W → Finset W → Prop) :
    (∑ u : W, ∑ v ∈ G.neighborFinset u, K.tau (ground u v) (P v)) = mass G K P := by
  simp only [mass, G.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  rw [G.adj_comm v u, ground_comm v u]

/-- A rooted branch extended at its old root by a single new parent. -/
theorem mass_unary {P R : W → Finset W → Prop}
    (hr : ∀ u, Monotone (R u))
    (hglue : ∀ u v, G.Adj u v → ∀ S ⊆ ground u v, P v S → R u (insert v S)) :
    mass G K R ≤ (Fintype.card W : ℚ) + mass G K P := by
  have hlocal (u : W) : (∑ v ∈ G.neighborFinset u, K.tau (ground u v) (R u)) ≤
      1 + ∑ v ∈ G.neighborFinset u, K.tau (ground u v) (P v) := by
    let X : Finset W := univ.erase u
    let d (v : W) : ℚ := K.tau (ground u v) (R u) - K.tau (ground u v) (fun S => R u (insert v S))
    have dpos (v : W) : 0 ≤ d v := sub_nonneg.mpr <| K.anti _ _ _
      fun S _ hs => hr u (subset_insert v S) hs
    have dsum : (∑ v ∈ G.neighborFinset u, d v) ≤ 1 := by
      have hs : G.neighborFinset u ⊆ X := fun v hv => mem_erase.mpr
        ⟨(G.mem_neighborFinset u v |>.mp hv).ne.symm, mem_univ _⟩
      exact (sum_le_sum_of_subset_of_nonneg hs fun v _ _ => dpos v).trans (K.piv X (R u) (hr u))
    calc
      _ ≤ ∑ v ∈ G.neighborFinset u, (d v + K.tau (ground u v) (P v)) := by
        apply Finset.sum_le_sum; intro v hv
        have hi := K.anti (ground u v) (P v) (fun S => R u (insert v S))
          (hglue u v ((G.mem_neighborFinset u v).mp hv))
        dsimp [d]; linarith
      _ ≤ _ := by rw [Finset.sum_add_distrib]; gcongr
  calc
    mass G K R ≤ ∑ u : W, (1 + ∑ v ∈ G.neighborFinset u, K.tau (ground u v) (P v)) :=
      sum_le_sum fun u _ => hlocal u
    _ = _ := by rw [Finset.sum_add_distrib, reverse_mass]; simp

/-- Branches at the same root can be assembled if their nonroot vertices are disjoint. -/
theorem mass_merge {P Q R : W → Finset W → Prop}
    (hr : ∀ u, Monotone (R u))
    (hglue : ∀ u v, G.Adj u v → ∀ S ⊆ ground u v, ∀ A ⊆ S, P u A → Q u (S \ A) → R u S) :
    mass G K R ≤ mass G K P + mass G K Q := by
  simp only [mass, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro u _
  apply Finset.sum_le_sum; intro v hv
  exact K.merge (ground u v) (P u) (Q u) (R u) (hr u) (hglue u v ((G.mem_neighborFinset u v).mp hv))

lemma mass_zero {P : W → Finset W → Prop}
    (hP : ∀ u v, G.Adj u v → ∀ S ⊆ ground u v, P u S) : mass G K P = 0 := by
  apply Finset.sum_eq_zero; intro u _
  apply Finset.sum_eq_zero; intro v hv
  exact K.vanish _ _ (hP u v ((G.mem_neighborFinset u v).mp hv))

lemma mass_full {P : W → Finset W → Prop}
    (hP : ∀ u v, G.Adj u v → ∀ S ⊆ ground u v, ¬P u S) :
    mass G K P = 2 * (G.edgeSet.ncard : ℚ) := by
  have hfull (u : W) : (∑ v ∈ G.neighborFinset u, K.tau (ground u v) (P u)) = (G.degree u : ℚ) := by
    calc
      _ = ∑ _v ∈ G.neighborFinset u, (1 : ℚ) := Finset.sum_congr rfl fun v hv =>
        K.full _ _ (hP u v ((G.mem_neighborFinset u v).mp hv))
      _ = _ := by simp
  have e : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  simp only [mass, hfull, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, e, Nat.cast_mul, Nat.cast_ofNat]

end Erdos548.RootMass6
