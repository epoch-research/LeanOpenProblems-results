import Mathlib

namespace HNSix
universe u v
structure TrRep (G : Type u) [AddCommGroup G] (E : Type v) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  U : G → E ≃ₗᵢ[ℝ] E
  zero (v : E) : U 0 v = v
  add (a b : G) (v : E) : U (a+b) v = U a (U b v)

namespace TrRep
variable {G E : Type*} [AddCommGroup G] [TopologicalSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def Sing (π : TrRep G E) (v : E) : Prop :=
  ∀ w : E, Continuous (fun x : G => π.U x w) → inner ℝ w v = 0
end TrRep
end HNSix
