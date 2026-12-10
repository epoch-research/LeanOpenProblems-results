import FormalConjecturesUtil

/-! # Bipartiteness outside the growing exceptional neighborhoods -/

open SimpleGraph

namespace Erdos74
variable {V : Type*}

/-- A walk outside all the expanding regions is unaffected by all the deletions, so
it can be tested for even length at any sufficiently large scale. -/
theorem outsideColorable (G : SimpleGraph V) (U : ℕ → Set V)
    (E : ℕ → Finset (Sym2 V)) (L : ℕ → ℕ)
    (hend : ∀ i {x y : V}, s(x, y) ∈ E i → x ∈ U i)
    (hL : ∀ m, ∃ i, m ≤ L i)
    (hwalk : ∀ i (x : V) (p : (G.deleteEdges (E i)).Walk x x), p.length ≤ L i → Even p.length) :
    (G.induce (⋃ i, U i)ᶜ).IsBipartite := by
  apply two_colorable_iff_forall_loop_even.mpr
  intro x p
  obtain ⟨i, hi⟩ := hL p.length
  let φ : (G.induce (⋃ j, U j)ᶜ) →g G.deleteEdges (E i) :=
    { toFun := Subtype.val
      map_rel' := by
        intro a b hab
        apply deleteEdges_adj.mpr
        refine ⟨hab, ?_⟩
        intro he
        exact a.property (Set.mem_iUnion.mpr ⟨i, hend i he⟩) }
  simpa using hwalk i _ (p.map φ) (by simpa using hi)

end Erdos74
