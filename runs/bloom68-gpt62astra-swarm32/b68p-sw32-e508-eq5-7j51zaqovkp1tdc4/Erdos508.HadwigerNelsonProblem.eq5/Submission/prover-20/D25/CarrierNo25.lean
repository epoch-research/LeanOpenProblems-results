import Submission.D25.MeshSquare25
import Submission.D25.CompactDefect25

/-! The closed-carrier square theorem: a cycle of nontrivial dyad components must remain. -/

open Set SimpleGraph
namespace CarrierNo25

abbrev X := MeshSquare25.X

/-- A compact carrier of closed graph edges and closed label pieces indexed by `W`
cannot give a connected Sperner cover by forests with isolated cyclic exceptions
whose incident nontrivial edge-continuum components also form forests. -/
theorem no_square {W : Type*} [Fintype W] (G : X → SimpleGraph W) (K : W → Set X)
    (q : W → Fin 3) (hK : ∀ a, IsClosed (K a)) (hcov : ∀ x, ∃ a, x ∈ K a)
    (hreach : ∀ x a b, x ∈ K a → x ∈ K b → (G x).Reachable a b)
    (hint : ∀ x ⦃a b⦄, (G x).Adj a b → x ∈ K a ∩ K b)
    (hb : ∀ x a, x ∈ K a → x.2 = 0 → q a ≠ 2)
    (hl : ∀ x a, x ∈ K a → x.1 = 0 → q a ≠ 1)
    (ht : ∀ x a, x ∈ K a → x.2 = 1 → q a ≠ 0)
    (hr : ∀ x a, x ∈ K a → x.1 = 1 → q a ≠ 0)
    (S : Finset X) (hsafe : Disjoint MeshSquare25.boundary (S : Set X))
    (hG : ∀ a b, IsClosed {x | (G x).Adj a b})
    (hreg : ∀ x ∉ S, (G x).IsAcyclic)
    (A : S → SimpleGraph W) (ha : ∀ p, (A p).IsAcyclic)
    (hc : ∀ (p : S) a b, ¬(A p).Adj a b →
      connectedComponentIn {x | (G x).Adj a b} (p : X) ⊆ {(p : X)}) : False :=
  Defect25.not_fine_meshes S MeshSquare25.isClosed_boundary hsafe hG hreg A ha hc
    (fun _ h => MeshSquare25.exists_mesh G K q hK hcov hreach hint hb hl ht hr h)

end CarrierNo25

#print axioms CarrierNo25.no_square
