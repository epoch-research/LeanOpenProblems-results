import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace SC
open Finset Filter
open scoped Classical
noncomputable section

/-- Finite bipartite host, edges stored from colour false to colour true. -/
structure Host where
  verts : Finset ℕ
  edges : Finset (ℕ × ℕ)
  side : ℕ → Bool
  valid : ∀ e ∈ edges, e.1 ∈ verts ∧ e.2 ∈ verts ∧ side e.1 = false ∧ side e.2 = true

def Host.Adj (H : Host) (x y : ℕ) : Prop := (x,y) ∈ H.edges ∨ (y,x) ∈ H.edges

def Host.nb (H : Host) (x : ℕ) : Finset ℕ := H.verts.filter (H.Adj x)

def Host.Sub (G H : Host) : Prop := G.verts = H.verts ∧ G.side = H.side ∧ G.edges ⊆ H.edges

/-- Labelled finite pattern. `edges` may be oriented in either direction for storage. -/
structure Form where
  verts : Finset ℕ
  edges : Finset (ℕ × ℕ)
  roots : Finset ℕ
  side : ℕ → Bool

abbrev Lab := ℕ → ℕ

def Form.inner (P : Form) := P.verts \ P.roots

def Form.Valid (P : Form) : Prop := P.roots ⊆ P.verts ∧ ∀ e ∈ P.edges,
  e.1 ∈ P.verts ∧ e.2 ∈ P.verts ∧ P.side e.1 ≠ P.side e.2

def Form.Fits (P : Form) (H : Host) (o : Bool) (f : Lab) : Prop :=
  Set.InjOn f ↑P.verts ∧ (∀ x ∈ P.verts, f x ∈ H.verts ∧ H.side (f x) = xor (P.side x) o) ∧
  (∀ e ∈ P.edges, H.Adj (f e.1) (f e.2))

/-- Finite enumerable total assignments, canonical (zero) outside the pattern. -/
def maps (S A : Finset ℕ) : Finset Lab := (univ : Finset (S → A)).image
  (fun f x ↦ if h : x ∈ S then ((f ⟨x,h⟩ : A) : ℕ) else 0)

def rows (P : Form) (H : Host) (o : Bool) : Finset Lab :=
  (maps P.verts H.verts).filter (P.Fits H o)

def rootEq (P : Form) (f g : Lab) : Prop := ∀ x ∈ P.roots, f x = g x

def compat (P : Form) (f g : Lab) : Prop := rootEq P f g ∧
  ∀ x ∈ P.inner, ∀ y ∈ P.inner, f x ≠ g y

def Packing (P : Form) (H : Host) (o : Bool) (b : ℕ) (F : Fin b → Lab) : Prop :=
  (∀ i, P.Fits H o (F i)) ∧ ∀ i j, i ≠ j → compat P (F i) (F j)

def Occurs (P : Form) (H : Host) (o : Bool) (b : ℕ) : Prop := ∃ F, Packing P H o b F

def Ample (P : Form) (H : Host) (o : Bool) (M : ℕ) (f : Lab) : Prop :=
  ∃ F, Packing P H o M F ∧ ∀ i, rootEq P f (F i)

def amps (P : Form) (H : Host) (o : Bool) (M : ℕ) := (rows P H o).filter (Ample P H o M)

/-- Ultrafilter indexing lets us use dense refinements on the same underlying host sequence. -/
structure World where
  u : Ultrafilter ℕ
  n : ℕ → ℕ
  d : ℕ → ℕ
  K : ℕ
  d_top : Tendsto d u.toFilter atTop
  npos : ∀ᶠ i in u.toFilter, 0 < n i

abbrev Seq := ℕ → Host

def World.Dense (W : World) (G : Seq) : Prop :=
  ∃ C : ℕ, ∀ᶠ i in W.u.toFilter, W.n i * W.d i ≤ C * (G i).edges.card

def World.Bounded (W : World) (G : Seq) : Prop := ∀ᶠ i in W.u.toFilter,
  (G i).verts.card ≤ W.n i ∧ ∀ x, ((G i).nb x).card ≤ W.K * W.d i

def World.Ref (W : World) (G H : Seq) : Prop := W.Dense G ∧ ∀ᶠ i in W.u.toFilter, (G i).Sub (H i)

def World.Force (W : World) (G : Seq) (P : Form) (o : Bool) : Prop :=
  ∀ H, W.Ref H G → ∀ b : ℕ, ∀ᶠ i in W.u.toFilter, Occurs P (H i) o b

def World.Negl (W : World) (G : Seq) (P : Form) (o : Bool) : Prop :=
  ∀ C : ℕ, ∃ M : ℕ, ∀ᶠ i in W.u.toFilter,
    C * (amps P (G i) o M).card < W.n i * W.d i ^ P.edges.card

def World.Above (W : World) (p q : ℕ) : Prop :=
  ∀ C : ℕ, ∀ᶠ i in W.u.toFilter, C * W.n i ^ p < W.d i ^ q

end
end SC
