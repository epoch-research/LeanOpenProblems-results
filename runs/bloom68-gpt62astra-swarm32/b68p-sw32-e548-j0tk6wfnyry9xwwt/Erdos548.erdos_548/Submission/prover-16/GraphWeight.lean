import Submission.Assemble

/-! # The rooted mass is the sum of missing probabilities over both orientations of the edges. -/
open Finset SimpleGraph
namespace Erdos548.Rank
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Local laws of the missing mass on subsets of a finite ground set. -/
structure Mass (V : Type*) [DecidableEq V] where
  h : Finset V → (Finset V → Prop) → ℚ
  zero : ∀ X P, (∀ S ⊆ X, P S) → h X P = 0
  one : ∀ X P, (∀ S ⊆ X, ¬P S) → h X P = 1
  anti : ∀ X P R, (∀ S ⊆ X, P S → R S) → h X R ≤ h X P
  glue : ∀ X P Q R, Monotone P → Monotone Q → Monotone R →
    (∀ S ⊆ X, ∀ U ⊆ S, P U → Q (S\U) → R S) → h X R ≤ h X P + h X Q
  pivot : ∀ X P, Monotone P →
    (∑ v ∈ X, (h (X.erase v) P - h (X.erase v) (fun S => P (insert v S)))) ≤ 1

noncomputable def onDarts (G : SimpleGraph V) [DecidableRel G.Adj] (K : Mass V)
    (P : V → Finset V → Prop) : ℚ :=
  ∑ u : V, ∑ v ∈ G.neighborFinset u, K.h ((univ.erase u).erase v) (P u)

private theorem swapDarts {G : SimpleGraph V} [DecidableRel G.Adj] (f : V → V → ℚ) :
    ∑ u : V, ∑ v ∈ G.neighborFinset u, f v u = ∑ u : V, ∑ v ∈ G.neighborFinset u, f u v := by
  classical
  simp_rw [show ∀ u, G.neighborFinset u = univ.filter (G.Adj u) by intro u; ext; simp,
    Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by by_cases h : G.Adj u v <;> simp [h, (G.adj_comm v u).2, G.adj_comm v u]

noncomputable def lawsOfMass (G : SimpleGraph V) [DecidableRel G.Adj] (K : Mass V) : WeightLaws G where
  q := onDarts G K
  point P h := by
    classical
    simp [onDarts, K.zero _ _ (fun _ _ => h _ _)]
  unary P R hP hR hlink := by
    classical
    let Y : V → Finset V := fun u => univ.erase u
    let X : V → V → Finset V := fun u v => (Y u).erase v
    let d (u v : V) := K.h (X u v) (R u) - K.h (X u v) (fun S => R u (insert v S))
    have hd (u v) : 0 ≤ d u v := by
      apply sub_nonneg.mpr
      exact K.anti (X u v) (R u) _ (fun S _ hS => hR u (Finset.subset_insert v S) hS)
    have hd' (u) : (∑ v ∈ G.neighborFinset u, d u v) ≤ 1 := by
      calc _ ≤ ∑ v ∈ Y u, d u v := Finset.sum_le_sum_of_subset_of_nonneg (by
             intro v hv
             exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hv).ne.symm, mem_univ _⟩)
             (fun v _ _ => hd u v)
           _ ≤ 1 := K.pivot (Y u) (R u) (hR u)
    have hadt (u v) (huv : G.Adj u v) : K.h (X u v) (R u) ≤ d u v + K.h (X v u) (P v) := by
      have hh := K.anti (X u v) (P v) (fun S => R u (insert v S)) (by
        intro S hS h
        exact hlink u v huv S (fun hu => Finset.notMem_erase _ _ (Finset.mem_erase.mp (hS hu)).2)
          (fun hv => Finset.notMem_erase _ _ (hS hv)) h)
      have hx : X v u = X u v := by ext w; simp [X, Y, and_comm]
      rw [hx]; dsimp [d]; linarith
    change ∑ u : V, ∑ v ∈ G.neighborFinset u, K.h (X u v) (R u) ≤ _
    calc _ ≤ ∑ u : V, ∑ v ∈ G.neighborFinset u, (d u v + K.h (X v u) (P v)) :=
           Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => hadt u v ((G.mem_neighborFinset _ _).mp hv)
         _ = (∑ u : V, ∑ v ∈ G.neighborFinset u, d u v) + onDarts G K P := by
           simp only [Finset.sum_add_distrib]
           congr 1
           exact swapDarts (G := G) (fun u v => K.h (X u v) (P u))
         _ ≤ _ := add_le_add (by simpa using Finset.sum_le_sum (s := (univ : Finset V)) (fun u _ => hd' u)) le_rfl
  merge P Q R hP hQ hR hlink := by
    classical
    simp only [onDarts, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => K.glue _ _ _ _
      (hP u) (hQ u) (hR u) (by
        intro S _ U hu hP hQ
        exact (Finset.union_sdiff_of_subset hu) ▸ hlink u U (S\U) Finset.disjoint_sdiff hP hQ)
  blocked P hblock := by
    classical
    have h1 (u v) (hv : v ∈ G.neighborFinset u) : K.h ((univ.erase u).erase v) (P u) = 1 := by
      exact K.one _ _ fun S hS => hblock u v ((G.mem_neighborFinset _ _).mp hv) S
        (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hS h)).2).1 rfl)
        (fun h => (Finset.mem_erase.mp (hS h)).1 rfl)
    calc _ = ∑ u, (G.degree u : ℚ) := by
          rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]; norm_cast
          simp [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset]
         _ ≤ onDarts G K P := by
          exact Finset.sum_le_sum fun u _ => le_of_eq (by
            rw [← G.card_neighborFinset_eq_degree]
            simp [Finset.sum_congr rfl (fun v hv => h1 u v hv)])

end Erdos548.Rank
