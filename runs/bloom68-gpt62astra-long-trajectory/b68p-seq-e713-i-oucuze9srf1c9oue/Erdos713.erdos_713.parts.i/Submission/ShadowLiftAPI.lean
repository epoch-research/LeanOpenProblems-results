import Submission.ShadowPaths

namespace Shadow713
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- Ends in the closed all-short card, before splitting slot 20. -/
def closedFst : Fin 28 → Fin 15 :=
  ![0,1,4,2,3,4,0,2,5,1,3,5,0,3,6,1,2,6,4,5,6,0,1,2,3,4,5,6]

def closedSnd : Fin 28 → Fin 15 :=
  ![7,7,7,8,8,8,9,9,9,10,10,10,11,11,11,12,12,12,13,13,13,14,14,14,14,14,14,14]

structure ClosedLift {V : Type*} (G : SimpleGraph V) where
  role : Fin 15 → V
  mid : Fin 28 → V
  injRole : Function.Injective role
  injMid : Function.Injective mid
  disjoint : ∀ i j, role i ≠ mid j
  flags : ∀ j, G.Adj (role (closedFst j)) (mid j) ∧ G.Adj (role (closedSnd j)) (mid j)

/-- Fixed-density closed-card lifting for a relation of marked two-paths.
The ambient order may include unoccupied labels. -/
def MarkedLiftBound : Prop := ∀ D ε : ℝ, 0 < D → 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ n → J.Free G →
    (∀ v, (deg G v : ℝ) ≤ D * (n : ℝ)^(1/3 : ℝ)) →
    ∀ R : Finset (V × V), (∀ x y, (x,y) ∈ R → (y,x) ∈ R) →
    (∀ x y, (x,y) ∈ R → x ≠ y ∧ ∃ h, G.Adj x h ∧ G.Adj y h) →
    ε*((n : ℝ)^(1/3 : ℝ))^5 ≤ R.card →
    ∃ f : ClosedLift G, (f.role 6, f.role 13) ∈ R

/-- Cheap cleaning at a fixed degree cap, before normalizing the degree bound
itself to the sharp coefficient. -/
def SupportBound : Prop := ∀ D ε : ℝ, 0 < D → 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ n → J.Free G →
    (∀ v, (deg G v : ℝ) ≤ D * (n : ℝ)^(1/3 : ℝ)) →
    ∃ H : SimpleGraph V, H ≤ G ∧ SquareFree H ∧
      ((hexPairs H).card : ℝ) ≤ ε*((n : ℝ)^(1/3 : ℝ))^5 ∧
      (excess3 H : ℝ) ≤ ε*(n : ℝ)^2 ∧
      (∑ v, (deg G v : ℝ)) ≤ (∑ v, (deg H v : ℝ)) + ε*((n : ℝ)^(1/3 : ℝ))^4

/-- Input to the near-Moore geometry, all on the original vertex set. -/
structure Prepared {V : Type} [Fintype V] (G : SimpleGraph V) (k δ : ℝ) : Prop where
  free : J.Free G
  square_free : SquareFree G
  hex_bound : ((hexPairs G).card : ℝ) ≤ δ*k^5
  cap : ∀ v, (deg G v : ℝ) ≤ (1+δ)*k
  lower : (1-δ)*k^4 ≤ ∑ v, (deg G v : ℝ)

end
end Shadow713
