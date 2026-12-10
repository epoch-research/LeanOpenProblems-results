import Submission.PolyDefs

namespace E571

/-- Polynomial dimension parameters: #free = u, #edges = z+u. -/
abbrev Template.nu (P : Template) := Fintype.card P.U
abbrev Template.ne (P : Template) := Fintype.card P.E
abbrev Template.nz (P : Template) := P.ne - P.nu
abbrev Template.nr (P : Template) := Fintype.card P.R
abbrev Template.samp (P : Template) := P.ne * P.nr + 1
abbrev Template.ns (P : Template) := P.ne * P.samp
abbrev Template.nh (P : Template) := (P.ne+P.nz+1) * (P.ns+1)^2 + 1
abbrev Template.Indices (P : Template) := CIdx P.nu P.nh P.ns

def Template.GenericFree (P : Template) : Prop := ∀ (K : Type) [Field K] [CharZero K]
    (c : P.Indices → K), AlgebraicIndependent ℚ c →
    ¬ Placements P ℝ (PolyGraph (z:=P.nz) c)

def Template.FiniteFree (P : Template) : Prop := ∃ (t N : ℕ), 0 < t ∧ ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
  ∃ c : P.Indices → ZMod p, ¬ Placements P (Fin t) (PolyGraph (z:=P.nz) c)

/-- Compression property for the coordinates of any fixed-size sample. -/
def Template.Compress (P : Template) : Prop := ∀ (K : Type) [Field K] [CharZero K] (c : P.Indices → K)
    (f : (P.R ⊕ (Fin P.samp × P.U)) ↪ Pt P.nz P.nu K),
    (∀ i e, (PolyGraph c).Adj (f (P.atCopy i (P.src e))) (f (P.atCopy i (P.dst e)))) →
    ∃ g : Fin (Fintype.card P.Indices + P.ne * P.nr) → K,
      (∀ i, c i ∈ IntermediateField.adjoin ℚ (Set.range g)) ∧
      ∀ v d, f v d ∈ IntermediateField.adjoin ℚ (Set.range g)

end E571
