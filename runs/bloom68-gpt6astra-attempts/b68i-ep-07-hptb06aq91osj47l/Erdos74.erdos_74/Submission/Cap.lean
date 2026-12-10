import Submission.CapColoring
import Submission.CapSmall

/-! Distant two-vertex cap descent with transfer of every bounded-size witness. -/

namespace E74

open SimpleGraph
universe u

/-- Cap the prefix at level `a + M`. Its reference defect cost is bounded by the
larger prefix cost, its three-colorability implies that of the original graph,
and every witness of order at most `M` transfers to original vertices without
increasing order or decreasing the available cut budget. -/
theorem cap_descent {V : Type u} [Finite V] (G : SimpleGraph V)
    (p rho : V → Bool) (lev : V → ℕ) (a M D : ℕ) (hM : 1 ≤ M)
    (hD : a + M + 2 ≤ D)
    (hlip : ∀ ⦃x y⦄, G.Adj x y → lev x ≤ lev y + 1)
    (hp : ∀ ⦃x y⦄, G.Adj x y → p x = p y → lev x = 0)
    (hcollar : ∀ ⦃x y⦄, G.Adj x y → lev x ≤ D → lev y ≤ D →
      rho x = rho y → lev x < a ∨ a + M + 2 < lev x) :
    ∃ (W : Type u) (_ : Finite W) (K : SimpleGraph W),
      beta K ≤ cost (G.induce {v | lev v ≤ D}) (rho ∘ Subtype.val) ∧
      (K.Colorable 3 → G.Colorable 3) ∧
      (∀ X : Finset W, X.card ≤ M → ∃ Y : Finset V, Y.card ≤ X.card ∧
        beta (K.induce (X : Set W)) ≤ beta (G.induce (Y : Set V))) := by
  refine ⟨CapVertex lev (a + M), inferInstance, capGraph G rho lev (a + M), ?_, ?_, ?_⟩
  · exact cap_beta_le G rho lev (a + M) D (by omega)
  · exact cap_colorable G p rho lev a (a + M) D (by omega) hD
      (fun {_ _} h => hlip h) (fun {_ _} h he => hp h he)
      (fun {_ _} h hx hy he => hcollar h hx hy he)
  · exact cap_small_witness G rho lev a M D hD
      (fun {_ _} h => hlip h) (fun {_ _} h hx hy he => hcollar h hx hy he)

end E74
