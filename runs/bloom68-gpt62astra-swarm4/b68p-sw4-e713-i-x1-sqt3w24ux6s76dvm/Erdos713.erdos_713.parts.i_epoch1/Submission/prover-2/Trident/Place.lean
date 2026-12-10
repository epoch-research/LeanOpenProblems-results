import Submission.Trident.PlaceA
import Submission.Trident.PlaceB

/-!
# Finite trident placement: both reserve alternatives give ordinary copies

Use `placeA_copy` or `placeB_copy` to keep the prescribed red images and the membership of
every blue image in the common pool, and `placeA` or `placeB` for bare containment.
`contains_of_excess` connects these placements to the finite selection dichotomy.
-/

namespace Trident.Place
open SimpleGraph Finset

variable {V : Type*} [Fintype V] {r b p k : ℕ} (T : Fan r b p) (G : SimpleGraph V)

open Classical in
/-- Bare containment version of the heavy-pair placement. -/
theorem placeA (red : Fin r ↪ V) (U : Finset V) (B D : ℕ)
    (hdeg : ∀ v, G.degree v ≤ D) (hweight : ∀ i u, u ∈ U → B ≤ w G (red i) u)
    (hB : 2 * Fintype.card T.Vertex + 3 ≤ B) (hsize : Fintype.card T.Vertex < U.card)
    (hslack : D < (B - Fintype.card T.Vertex) * (U.card - Fintype.card T.Vertex)) : T.graph ⊑ G :=
  (placeA_copy T G red U B D hdeg hweight hB hsize hslack).contains

open Classical in
/-- Bare containment version of the disjoint-list placement. -/
theorem placeB (red : Fin r ↪ V) (U : Finset V) (D : ℕ) (hcap : T.Capped k)
    (hdeg : ∀ v, G.degree v ≤ D) (hsize : (Fintype.card T.Vertex + 1) * (D+1) < U.card)
    (hweight : ∀ i u, u ∈ U → k+1 ≤ w G (red i) u) (hblue : ∀ i u, u ∈ U → ¬G.Adj (red i) u)
    (havoid : ∀ i j, i ≠ j → ∀ l ∈ cn G (red i) (red j), ∀ u ∈ U, ¬G.Adj l u) : T.graph ⊑ G :=
  (placeB_copy T G red U D hcap hdeg hsize hweight hblue havoid).contains

open Classical in
/-- In a degree-trimmed host of sufficiently large order, positive normalized excess
forces an ordinary copy. The order is a function only of the fan, `k`, `P`, and `K`. -/
theorem contains_of_excess (hcap : T.Capped k) (P K D : ℕ) (hP : 0 < P) (hK : 0 < K)
    (hdeg : ∀ v, G.degree v ≤ D) (hscale : D^2 ≤ K^2 * Fintype.card V)
    (hn : Reserve.excessOrder k r P K (budget T) ≤ Fintype.card V)
    (he : Fintype.card V ^ 2 ≤ P * excess k G) : T.graph ⊑ G := by
  obtain ⟨_,_,_,h,hs,ht⟩ | ⟨_,_,h,_,ht⟩ :=
    Reserve.reserve_of_excess G k r P K D (budget T) hP hK hdeg hscale hn he
  · exact (placeA_of_reserve T G h hdeg hs ht).contains
  · have hN : Fintype.card T.Vertex + 1 ≤ budget T := by unfold budget; omega
    exact (placeB_of_reserve T G hcap h hdeg ((Nat.mul_le_mul_right _ hN).trans_lt ht)).contains

end Trident.Place
