import FormalConjecturesUtil

/-! Finite edge-indexed bipartite diagrams.  All vertices (including any isolates)
are required to be distinct when a diagram is placed in a host. -/
namespace E571
open SimpleGraph

structure Diagram where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  l : E → V
  r : E → V
  side : V → Bool
  side_l : ∀ e, side (l e) = false
  side_r : ∀ e, side (r e) = true

attribute [instance] Diagram.fv Diagram.fe

/-- Placing the diagram with its bipartition respected up to interchange. -/
def Placed {V : Type} (H : Diagram) (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∃ f : H.V ↪ V, (∀ e, G.Adj (f (H.l e)) (f (H.r e))) ∧
    ∃ flip : Bool, ∀ x, c (f x) = xor (H.side x) flip

def Proper {V : Type} (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y

/-- An upper bound for bipartite hosts of arbitrary balance. `d` is the excess over one. -/
def Upper (H : Diagram) (d : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool), Proper G c → C * (Fintype.card V : ℝ) ^ (1 + d) < G.edgeFinset.card →
      Placed H G c

structure Seed where
  R : Type
  I : Type
  E : Type
  [fr : Fintype R]
  [fi : Fintype I]
  [fe : Fintype E]
  l : E → R ⊕ I
  r : E → R ⊕ I
  side : R ⊕ I → Bool
  side_l : ∀ e, side (l e) = false
  side_r : ∀ e, side (r e) = true
  simple : Function.Injective fun e => (l e, r e)
  private_end : ∀ e, (∃ i, l e = .inr i) ∨ (∃ i, r e = .inr i)

attribute [instance] Seed.fr Seed.fi Seed.fe

def Seed.loc (P : Seed) {t : ℕ} (j : Fin t) : P.R ⊕ P.I → P.R ⊕ Fin t × P.I :=
  Sum.map id (fun i => (j, i))

def Seed.forget (P : Seed) {t : ℕ} : P.R ⊕ Fin t × P.I → P.R ⊕ P.I := Sum.map id Prod.snd

@[simp] theorem Seed.forget_loc (P : Seed) {t : ℕ} (j : Fin t) (x : P.R ⊕ P.I) :
    P.forget (P.loc j x) = x := by cases x <;> rfl

def Seed.power (P : Seed) (t : ℕ) : Diagram where
  V := P.R ⊕ Fin t × P.I
  E := Fin t × P.E
  l e := P.loc e.1 (P.l e.2)
  r e := P.loc e.1 (P.r e.2)
  side v := P.side (P.forget v)
  side_l e := by simp [P.side_l]
  side_r e := by simp [P.side_r]

def Diagram.graph (H : Diagram) : SimpleGraph H.V := SimpleGraph.fromRel fun v w =>
  ∃ e, H.l e = v ∧ H.r e = w

/-- Vertices used by the two apices, the old branch vertices, and the private chain interiors. -/
abbrev LiftV (H : Diagram) (s : ℕ) := Bool ⊕ (H.V ⊕ H.E × Fin s)

def chainAt (H : Diagram) (s : ℕ) (e : H.E) (j : ℕ) : LiftV H s :=
  if _h0 : j = 0 then .inr (.inl (H.l e)) else if h : j ≤ s then
    .inr (.inr (e, ⟨j-1, by omega⟩)) else .inr (.inl (H.r e))

def Lift {V : Type} (H : Diagram) (s : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ f : LiftV H s ↪ V,
    (∀ v : H.V, G.Adj (f (.inl (H.side v))) (f (.inr (.inl v)))) ∧
    ∀ e : H.E, ∀ j < s+1, G.Adj (f (chainAt H s e j)) (f (chainAt H s e (j+1)))

/-- Counts the copies of a fixed length path by its sequence of vertices. -/
abbrev Seq (V : Type) (j : ℕ) := Fin (j+1) → V

def IsPath {V : Type} (G : SimpleGraph V) {j : ℕ} (p : Seq V j) : Prop :=
  Function.Injective p ∧ ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)

def first {V : Type} {j : ℕ} (p : Seq V j) := p 0
def last {V : Type} {j : ℕ} (p : Seq V j) := p (Fin.last j)

def seg {V : Type} {j : ℕ} (p : Seq V j) (start len : ℕ) (h : start+len ≤ j) : Seq V len :=
  fun i => p ⟨start+i, by omega⟩

noncomputable def paths {V : Type} [Fintype V] (G : SimpleGraph V) (j : ℕ) : Finset (Seq V j) :=
  open Classical in Finset.univ.filter (IsPath G)

def Diagram.Simple (H : Diagram) : Prop := Function.Injective fun e => (H.l e, H.r e)

noncomputable def endsFiber {V : Type} {j : ℕ} (A : Finset (Seq V j)) (x y : V) : Finset (Seq V j) :=
  open Classical in A.filter fun p => first p = x ∧ last p = y

noncomputable def segments {V : Type} {j : ℕ} (A : Finset (Seq V j)) (i l : ℕ) (h : i+l ≤ j) :
    Finset (Seq V l) := open Classical in A.image fun p => seg p i l h

def SegBound {V : Type} {j : ℕ} (A : Finset (Seq V j)) (m f : ℕ) : Prop :=
  ∀ i l (h : i+l ≤ j), 0 < l → l ≤ m → ∀ x y, (endsFiber (segments A i l h) x y).card ≤ f

noncomputable def heavy {V : Type} {j : ℕ} (A : Finset (Seq V j)) (L : ℕ) : Finset (Seq V j) :=
  open Classical in A.filter fun p => L < (endsFiber A (first p) (last p)).card

end E571
