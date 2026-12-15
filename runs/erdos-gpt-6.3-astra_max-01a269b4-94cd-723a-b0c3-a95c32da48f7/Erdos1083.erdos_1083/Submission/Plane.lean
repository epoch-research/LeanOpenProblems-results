import Submission.Free

/-! # Coordinate charts for vector subspaces -/
noncomputable section
namespace Erdos1083
open Module

variable {I : Type} [Fintype I] {K : Type} [Field K]

/-- A vector space written in coordinates. -/
abbrev Space (I K : Type) := I → K
/-- Vector subspaces (not projective dimensions). -/
abbrev Plane (I K : Type) [Field K] := Submodule K (Space I K)

def Over (F : Subfield K) (x : I → K) : Prop := ∀ i, x i ∈ F

/-- A subspace spanned by vectors over the given subfield. -/
def DefOver (F : Subfield K) (A : Plane I K) : Prop :=
  Submodule.span K {x | x ∈ A ∧ Over F x} = A

open scoped Classical in
/-- A normalized, pivoted basis of A. -/
structure Chart (A : Plane I K) (J : Type) [Fintype J] where
  piv : J → I
  vec : J → I → K
  coeff : ∀ i j, vec i (piv j) = if i=j then 1 else 0
  mem : ∀ i, vec i ∈ A
  reconstruct : ∀ x ∈ A, (∑ i, x (piv i) • vec i) = x

/-- Finite set of coordinates of a basis matrix. -/
def entries {J : Type} [Fintype J] (M : J → I → K) := vals (fun ij : J × I => M ij.1 ij.2)

/-- Whether a subspace is annihilated by another. -/
def Perp (B : LinearMap.BilinForm K (I → K)) (A C : Plane I K) : Prop :=
  ∀ x ∈ A, ∀ y ∈ C, B x y = 0

def BOver (F : Subfield K) (B : LinearMap.BilinForm K (I → K)) : Prop :=
  ∀ x y, Over F x → Over F y → B x y ∈ F

def IsoPlane (B : LinearMap.BilinForm K (I → K)) (A : Plane I K) := Perp B A A

/-- Taking annihilators on the left. -/
def ann (B : LinearMap.BilinForm K (I → K)) (A : Plane I K) : Plane I K where
  carrier := {x | ∀ y ∈ A, B x y = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy z hz
    simp only [Set.mem_ofPred_eq] at hx hy
    simp [hx z hz, hy z hz]
  smul_mem' := by
    intro c x hx y hy
    simp only [Set.mem_ofPred_eq] at hx
    simp [hx y hy]

omit [Fintype I] in
@[simp] theorem mem_ann {B : LinearMap.BilinForm K (I → K)} {A : Plane I K} {x : I → K} :
    x ∈ ann B A ↔ ∀ y ∈ A, B x y = 0 := Iff.rfl

/-- The smallest F-defined plane containing A, described by all linear relations. -/
def hull (F : Subfield K) (A : Plane I K) : Plane I K :=
  sInf {U : Plane I K | A ≤ U ∧ DefOver F U}

/-- A vector plane subject to a field embedding. -/
def send {L : Type} [Field L] (φ : K →+* L) (A : Plane I K) : Plane I L :=
  Submodule.span L ((fun x => φ ∘ x) '' (A : Set (I → K)))

open scoped Classical in
/-- Extension of scalars of a bilinear form. -/
def sendB {L : Type} [Field L] (φ : K →+* L) (B : LinearMap.BilinForm K (I → K)) :=
  Matrix.toBilin' ((LinearMap.BilinForm.toMatrix' B).map φ)

end Erdos1083
