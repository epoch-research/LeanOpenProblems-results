import Submission.Dim
/-! # Generic edges: core definitions -/
noncomputable section
namespace Erdos1083
open Filter

/-- Ultrapower of the reals. -/
abbrev Star {I : Type} (V : Ultrafilter I) := Germ (V : Filter I) ℝ

/-- Scalar at a generic index. -/
def star {I : Type} (V : Ultrafilter I) (x : I → ℝ) : Star V := ↑x

/-- Tuple at a generic index. -/
def vec {I J : Type} (V : Ultrafilter I) (x : I → J → ℝ) : J → Star V :=
  fun j => star V (fun i => x i j)

variable {E : Type}

/-- Parameters not depending on the edge. -/
def base (V : Ultrafilter (ℕ × E)) : Subfield (Star V) where
  carrier := {z | ∃ u : ℕ → ℝ, star V (fun i => u i.1) = z}
  add_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x+y,rfl⟩
  mul_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x*y,rfl⟩
  zero_mem' := ⟨0,rfl⟩
  one_mem' := ⟨1,rfl⟩
  neg_mem' := by rintro _ ⟨x,rfl⟩; exact ⟨-x,rfl⟩
  inv_mem' := by rintro _ ⟨x,rfl⟩; exact ⟨x⁻¹,rfl⟩

open scoped Classical in
def Mass (U : Ultrafilter ℕ) (s : ℕ → Finset E) (S : Set (ℕ × E)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in (U : Filter ℕ),
    c * (s n).card ≤ ((s n).filter fun e => (n,e) ∈ S).card

structure Wide (U : Ultrafilter ℕ) (s : ℕ → Finset E) (V : Ultrafilter (ℕ × E)) : Prop where
  proj : Ultrafilter.map Prod.fst V = U
  support : ∀ᶠ i in (V : Filter (ℕ × E)), i.2 ∈ s i.1
  mass : ∀ S ∈ (V : Filter (ℕ × E)), Mass U s S

variable {J : Type} [Fintype J]

def dg (V : Ultrafilter (ℕ × E)) (f : ℕ × E → J → ℝ) : ℕ :=
  rk (base V) (vals (vec V f))

structure GenericEdge (U : Ultrafilter ℕ) (s : ℕ → Finset E) (f : ℕ × E → J → ℝ)
    (V : Ultrafilter (ℕ × E)) : Prop extends Wide U s V where
  minimal : ∀ W, Wide U s W → dg V f ≤ dg W f

end Erdos1083
