import FormalConjecturesUtil

/-! Rooted trees can be constructed by growing a unary root and by gluing at the root.
`Fits` uses a pool of available positions for all vertices *other* than the root. -/
namespace E548

inductive Shape where
  | one
  | adjoin (t : Shape)
  | weld (t u : Shape)

def Shape.edges : Shape → ℕ
  | .one => 0
  | .adjoin t => t.edges + 1
  | .weld t u => t.edges + u.edges

variable {V : Type*} [DecidableEq V]

def Shape.Fits (t : Shape) (G : SimpleGraph V) (x : V) (S : Finset V) : Prop :=
  match t with
  | .one => True
  | .adjoin u => ∃ z ∈ S, G.Adj x z ∧ u.Fits G z (S.erase z)
  | .weld u v => ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ u.Fits G x A ∧ v.Fits G x B

theorem Shape.fits_mono (t : Shape) (G : SimpleGraph V) (x : V) : Monotone (t.Fits G x) := by
  induction t generalizing x with
  | one => intro A B h h'; trivial
  | adjoin t ih =>
    rintro A B h ⟨z, hz, hxz, hu⟩
    exact ⟨z, h hz, hxz, ih z (Finset.erase_subset_erase _ h) hu⟩
  | weld t u _ _ =>
    rintro A B h ⟨C,hC,D,hD,hCD,h₁,h₂⟩
    exact ⟨C, hC.trans h, D, hD.trans h, hCD, h₁, h₂⟩

end E548
