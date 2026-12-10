import Mathlib
namespace T571.Alg
abbrev Dim (a b : ℕ) := b + (b - a)
abbrev Inputs (a b : ℕ) (K : Type) := Fin (Dim a b) → K
abbrev Mon (a b M : ℕ) := Fin (Dim a b) → Fin M
abbrev Coeff (a b M : ℕ) := Fin a × Mon a b M

noncomputable def peval {a b M : ℕ} {K : Type} [Field K]
    (c : Coeff a b M → K) (x : Inputs a b K) (i : Fin a) : K :=
  ∑ h : Mon a b M, c (i,h) * ∏ j, x j ^ (h j).val

/-- A finite wiring pattern: all scalar entries for the T sheets and the bounded root data
are among (r+T*a)*b scalars. -/
structure Wiring (a b r T : ℕ) where
  inp : Fin (b*T) → Fin (Dim a b) → Fin ((r+T*a)*b)
  out : Fin (b*T) → Fin a → Fin ((r+T*a)*b)
  sel : Fin T → Fin ((r+T*a)*b)

abbrev Poly (a b T : ℕ) := MvPolynomial (Coeff a b (b*T) ⊕ Fin T) (ZMod 2)

def Constraint (a b r T : ℕ) (w : Wiring a b r T) (P : Poly a b T) : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (v : Fin ((r+T*a)*b) → K)
    (c : Coeff a b (b*T) → K), Function.Injective (fun e j ↦ v (w.inp e j)) →
    (∀ e i, peval c (fun j ↦ v (w.inp e j)) i = v (w.out e i)) →
    MvPolynomial.aeval (Sum.elim c (fun i ↦ v (w.sel i))) P = 0

/-- The coefficient obstruction to a large disjoint packing, formulated only with scalars. -/
def NoLists (a b r B : ℕ) {K : Type} (f : Inputs a b K → Fin a → K) : Prop :=
  ¬ ∃ (y : Fin B ↪ K) (R : Finset K) (S : Fin B → Finset K), R.card ≤ r*b ∧
    (∀ i, (S i).card ≤ a*b) ∧ (∀ i, y i ∈ S i) ∧
    ∀ I : Fin (r*b+1) ↪ Fin B, ∃ x : Fin (b*(r*b+1)) ↪ Inputs a b K,
      let U : Set K := (R : Set K) ∪ ⋃ i, (S (I i) : Set K)
      (∀ e j, x e j ∈ U) ∧ (∀ e i, f (x e) i ∈ U)

def AlgebraicHosts (a b r : ℕ) : Prop := ∃ B Q : ℕ, 0 < B ∧
  ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K], Q ≤ Fintype.card K →
    ∃ f : Inputs a b K → Fin a → K, NoLists a b r B f
end T571.Alg
