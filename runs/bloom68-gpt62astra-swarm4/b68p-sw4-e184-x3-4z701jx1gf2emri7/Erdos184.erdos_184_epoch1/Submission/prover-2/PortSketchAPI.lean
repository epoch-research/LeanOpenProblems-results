import Submission.PortAPI

/-! Intermediate contracts for the combinatorial part of sparse compression. -/
namespace E184

/-- All active non-stub links are assembled into wing and pair frames. The unpaired links
are simple after light-fiber projection. No routing assumptions are used here. -/
def MixedPass : Prop := ∀ (v T : Nodes) (cs : List Nodes) (active rest : Edges) (τ L : ℕ),
  let S := carriers cs
  let D := (v\S) ∪ T
  let k := cs.length
  IsGraph v active → IsGraph (v\S) rest → cs.Pairwise Disjoint →
  (∀ c ∈ cs, c ⊆ v ∧ c.Nonempty) → T ⊆ S →
  (∀ z ∈ S\T, (nbrs v active z).card ≤ τ) → inner active cs = ∅ → 1 ≤ L →
  ∃ stubs, rest ⊆ stubs ∧ stubs ⊆ rest ∪ active ∧
    cut stubs (S\T) (S\T) = ∅ ∧ (∀ c ∈ cs, ∀ y ∈ D, (nbrs (c\T) stubs y).card ≤ 1) ∧
    Nonempty (Blueprint ((rest ∪ active)\stubs) (PlainHoles cs)
      (8*S.card + 20*(k*k+k)*(τ+1) + 6*(active.card/L))
      active.card ((k*k+k)*τ) (4*L) (2*L))

/-- Interface supplied to the numeric/routing wrapper. -/
def PortSketch : Prop := ∀ (v : Nodes) (cs : List Nodes) (active rest : Edges) (τ L : ℕ),
  let S := carriers cs
  let k := cs.length
  IsGraph v active → IsGraph (v\S) rest → cs.Pairwise Disjoint →
  (∀ c ∈ cs, c ⊆ v ∧ c.Nonempty) → inner active cs = ∅ → 1 ≤ L →
  ∃ (t : ℕ) (w : Nodes) (f : Edges), t*τ ≤ 2*active.card ∧ IsGraph w f ∧
    w.card ≤ (v\S).card + t + k ∧ f.card ≤ rest.card + active.card ∧
    ∀ p, HasParts f p → Nonempty (Blueprint (rest ∪ active) (PlainHoles cs)
      (p+(8*S.card + 20*(k*k+k)*(τ+1) + 6*(active.card/L)))
      (3*active.card) ((k*k+k+1)*τ) (4*L+t+3) (2*L+k))

end E184
