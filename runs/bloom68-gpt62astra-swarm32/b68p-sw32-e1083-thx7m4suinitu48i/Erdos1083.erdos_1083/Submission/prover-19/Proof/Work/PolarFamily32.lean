import Submission.Proof.Work.PolarClaims5

/-! # Good polar inputs and the strict-leaf bill

Only parents are admitted instances. A strict leaf is a packet of *parent*-eligible
edges, with size bounds but no child caps and no assumption about child exemptions.
-/

noncomputable section
namespace Erdos1083.PolarForest32
open PolarClaims5 QuadraticMap

/-- Geometry may choose new realizations, not just subsets in a fixed ambient space. -/
structure Family (a b : ℕ) where
  ι : Type 1
  Left : ι → Type
  Right : ι → Type
  R : ι → ℕ
  R_one : ∀ i, 1 ≤ R i
  X : (i : ι) → Finset (Left i)
  Y : (i : ι) → Finset (Right i)
  X_size : ∀ i, (X i).card ≤ R i ^ a
  Y_size : ∀ i, (Y i).card ≤ R i ^ b
  flags : (i : ι) → Finset (Left i × Right i)
  flags_sub : ∀ i, flags i ⊆ X i ×ˢ Y i

variable {a b : ℕ}

abbrev Family.Pair (F : Family a b) (i : F.ι) := F.Left i × F.Right i

/-- The numerical goal counts all and only the eligible parent flags. -/
def Goal (F : Family a b) (i : F.ι) (t : ℝ) : Prop := ((F.flags i).card : ℝ) ≤ t

def Smaller (F : Family a b) (ε : ℝ) (i : F.ι) (K : ℝ) : Prop :=
  ∀ j : F.ι, 2 * F.R j ≤ F.R i → Goal F j (K * price a b (F.R j) ε)

structure StrictLeaf (F : Family a b) (M : ℕ) (i : F.ι) where
  r : ℕ
  r_one : 1 ≤ r
  half : 2 * r ≤ F.R i
  comparable : F.R i ≤ M * r
  Xc : Finset (F.Left i)
  Yc : Finset (F.Right i)
  X_sub : Xc ⊆ F.X i
  Y_sub : Yc ⊆ F.Y i
  X_size : Xc.card ≤ r^a
  Y_size : Yc.card ≤ r^b
  E : Finset (F.Pair i)
  eligible : E ⊆ F.flags i
  ends : E ⊆ Xc ×ˢ Yc

/-- Choose M, then choose one additive constant, *before* the parent, leaf and K. -/
def DirtyBill (F : Family a b) (ε : ℝ) : Prop :=
  ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : F.ι) (l : StrictLeaf F M i) (K : ℝ),
    0 ≤ K → Smaller F ε i K → (l.E.card : ℝ) ≤ C * price a b (F.R i) ε + K * price a b l.r ε

/-- A bundled universe-zero realization of a real quadratic form. -/
structure Ambient where
  V : Type
  [add : AddCommGroup V]
  [module : Module ℝ V]
  [finite : FiniteDimensional ℝ V]
  Q : QuadraticForm ℝ V

attribute [instance] Ambient.add Ambient.module Ambient.finite

structure SplitInput (Cn : CanonicalSystem) (d e f L : ℕ) where
  A : Ambient
  hdim : Module.finrank ℝ A.V = 2*d+2
  hpos : sigPos A.Q = d+1
  hneg : sigNeg A.Q = d+1
  R : ℕ
  R_one : 1 ≤ R
  X : Finset (Space A.V)
  Y : Finset (Space A.V)
  hX : Good (Cn (associated A.Q)) d e R X
  hY : Good (Cn (associated A.Q)) d f R Y

structure TermInput (Cn : CanonicalSystem) (m : Mode) (P B e f : ℕ) where
  A : Ambient
  hdim : Module.finrank ℝ A.V = P+B+1
  R : ℕ
  R_one : 1 ≤ R
  X : Finset (Space (Dual A.V))
  Y : Finset (Space A.V)
  hX : Good LinearCarrier P e R X
  hY : Good (Cn (associated A.Q)) B f R Y
  hadm : Admissible m P B A.Q X

variable {Cn : CanonicalSystem} {d e f L P B : ℕ} {m : Mode}

/-- Same ambient and signatures; the caller must actually prove the child caps. -/
def SplitInput.child (i : SplitInput Cn d e f L) (r : ℕ) (hr : 1 ≤ r)
    (X Y : Finset (Space i.A.V)) (hx : Good (Cn (associated i.A.Q)) d e r X)
    (hy : Good (Cn (associated i.A.Q)) d f r Y) : SplitInput Cn d e f L :=
  { i with R := r, R_one := hr, X := X, Y := Y, hX := hx, hY := hy }

def TermInput.child (i : TermInput Cn m P B e f) (r : ℕ) (hr : 1 ≤ r)
    (X : Finset (Space (Dual i.A.V))) (Y : Finset (Space i.A.V))
    (hx : Good LinearCarrier P e r X) (hy : Good (Cn (associated i.A.Q)) B f r Y)
    (ha : Admissible m P B i.A.Q X) : TermInput Cn m P B e f :=
  { i with R := r, R_one := hr, X := X, Y := Y, hX := hx, hY := hy, hadm := ha }

abbrev splitFamily (Cn : CanonicalSystem) (d e f L : ℕ) : Family (d-e) (d-f) where
  ι := SplitInput Cn d e f L
  Left i := Space i.A.V
  Right i := Space i.A.V
  R i := i.R
  R_one i := i.R_one
  X i := i.X
  Y i := i.Y
  X_size i := i.hX.size
  Y_size i := i.hY.size
  flags i := ordinary (associated i.A.Q) d e f i.R L i.X i.Y
  flags_sub _ := by
    intro z hz
    exact Finset.mem_product.mpr ⟨(mem_flags.mp hz).1, (mem_flags.mp hz).2.1⟩

abbrev termFamily (Cn : CanonicalSystem) (m : Mode) (P B e f : ℕ) : Family (P-e) (B-f) where
  ι := TermInput Cn m P B e f
  Left i := Space (Dual i.A.V)
  Right i := Space i.A.V
  R i := i.R
  R_one i := i.R_one
  X i := i.X
  Y i := i.Y
  X_size i := i.hX.size
  Y_size i := i.hY.size
  flags i := flags Annihilates i.X i.Y
  flags_sub _ := by
    intro z hz
    exact Finset.mem_product.mpr ⟨(mem_flags.mp hz).1, (mem_flags.mp hz).2.1⟩

end Erdos1083.PolarForest32
