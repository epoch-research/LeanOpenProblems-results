import Submission.JetPullback

/-!
# Rooted incidence patterns

`R`, `U`, and `E` label roots, internal vertices, and edges. An order on the endpoints of each
edge is used to feed its vertices to a polynomial, but is immaterial to the undirected power.
-/

namespace Erdos571

open MvPolynomial

/-- A formal pattern. The endpoint order is specified by the argument of type `Bool`. -/
structure Pattern (R U E : Type*) where
  endpt : E → Bool → R ⊕ U

namespace Pattern

variable {R U E : Type*} (T : Pattern R U E)

/-- At least one endpoint of each edge is an internal vertex. -/
def HasInternalEnd : Prop := ∀ e, ∃ j u, T.endpt e j = .inr u

/-- Different edges have different ordered pairs. -/
def Distinct : Prop := Function.Injective T.endpt

/-- Edges incident to a set of internal vertices. -/
def Incident (S : Finset U) (e : E) : Prop := ∃ j u, u ∈ S ∧ T.endpt e j = .inr u

/-- Sparsity at the specified ratio, in incidence form. -/
def Balanced [Fintype U] [Fintype E] : Prop := ∀ S : Finset U,
  Fintype.card E * S.card ≤ Fintype.card U * Nat.card {e : E // T.Incident S e}

/-- Substitute the scalar coordinates of the endpoint into an edge polynomial. -/
def subs {K : Type*} (r : R → E → K) (e : E) (i : Bool × E) : U × E ⊕ K :=
  match T.endpt e i.1 with
  | .inl v' => .inr (r v' i.2)
  | .inr u => .inl (u, i.2)

/-- The input point for the edge polynomial, given its endpoint positions. -/
abbrev pt {K : Type*} (r : R → E → K) (x : U × E → K) (e : E) := jetPoint (T.subs r e) x

/-- The tangent motion in edge coordinates. -/
abbrev motion {K : Type*} [Zero K] (r : R → E → K) (h : U × E → K) (e : E) :=
  jetMotion (T.subs r e) h

/-- The full disjoint rooted assignment. -/
def pack {K L : Type*} (r : R → E → K) (x : L → U × E → K) : R ⊕ (L × U) → (E → K) :=
  Sum.elim r (fun lu c => x lu.1 (lu.2,c))

/-- Label a vertex in the `l`-th copy in a rooted power. -/
def atCopy {L : Type*} (l : L) : R ⊕ U → R ⊕ (L × U) := Sum.map id (Prod.mk l)

/-- Shift of all edge polynomials by one color vector. -/
def Hits {K L : Type*} [Field K] (D : ℕ) (r : R → E → K) (x : L → U × E → K)
    (P : U → restrictTotalDegree (Bool × E) K D) (v : U → K) : Prop :=
  ∀ i l e, eval (T.pt r (x l) e) (P i).val = v i

/-- Value and stationary derivative constraints, considered jointly. -/
def JetHits {K L : Type*} [Field K] [Fintype E] (D : ℕ) (r : R → E → K)
    (x h : L → U × E → K) (P : U → restrictTotalDegree (Bool × E) K D) (v : U → K) : Prop :=
  T.Hits D r x P v ∧ ∀ i l e, directionalEval (T.pt r (x l) e) (T.motion r (h l) e) (P i).val = 0

/-- An ordered family of internal placements together with tangent certificates. -/
abbrev JetWitness {K : Type*} [Field K] [Fintype E] (k D : ℕ) (r : R → E → K)
    (P : U → restrictTotalDegree (Bool × E) K D) (v : U → K) :=
  {xh : (Fin k → U × E → K) × (Fin k → U × E → K) //
    Function.Injective (pack r xh.1) ∧ T.JetHits D r xh.1 xh.2 P v ∧ ∀ l, xh.2 l ≠ 0}

/-- A single polynomial sample admits many disjoint base solutions at these roots. -/
def Bad {K : Type*} [Field K] (t D : ℕ) (r : R → E → K)
    (P : U → restrictTotalDegree (Bool × E) K D) (v : U → K) : Prop :=
  ∃ x : Fin t → U × E → K, Function.Injective (pack r x) ∧ T.Hits D r x P v

end Pattern
end Erdos571
