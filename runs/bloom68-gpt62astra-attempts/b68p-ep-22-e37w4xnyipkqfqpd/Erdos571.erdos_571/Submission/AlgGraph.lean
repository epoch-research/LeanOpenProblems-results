import Submission.Core

/-! The polynomial host graph.  Every source vertex and destination tail specify
one destination (whether or not the resulting directed edge is a loop). -/
namespace E571.Alg
open Function
noncomputable section

variable (P : Rooted)
abbrev Head := Fin P.a
abbrev Tail := Fin (P.b - P.a)
abbrev W := Head P ⊕ Tail P
abbrev Z := W P ⊕ Tail P
abbrev V (K : Type*) := (Head P → K) × (Tail P → K)
noncomputable def s := P.b * Nat.card P.R + 1
noncomputable def D := s P * P.b + 1
abbrev J := Z P → Fin (D P)
abbrev I := Head P × J P

def coord {K : Type*} (v : V P K) : W P → K := Sum.elim v.1 v.2

def query {K : Type*} (x : V P K) (u : Tail P → K) : Z P → K := Sum.elim (coord P x) u

def mon {Z K : Type*} [Fintype Z] [CommSemiring K] {d : ℕ} (x : Z → K)
    (j : Z → Fin d) : K := ∏ z, x z ^ (j z).val

def phi {K : Type*} [CommSemiring K] (θ : I P → K) (x : V P K) (u : Tail P → K) : Head P → K :=
  fun h => ∑ j, θ (h,j) * mon (query P x u) j

def graph {K : Type*} [CommSemiring K] (θ : I P → K) : SimpleGraph (V P K) where
  Adj x y := x ≠ y ∧ (y.1 = phi P θ x y.2 ∨ x.1 = phi P θ y x.2)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem graph_adj {K : Type*} [CommSemiring K] (θ : I P → K) (x y : V P K) :
    (graph P θ).Adj x y ↔ x ≠ y ∧ (y.1 = phi P θ x y.2 ∨ x.1 = phi P θ y x.2) := Iff.rfl

end
end E571.Alg
