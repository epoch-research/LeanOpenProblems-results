import Submission.E713.PartialLatin

/-! Two-sided pencil charts in a C₄-free ordinary simple graph. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace E713.Pencil
noncomputable section

variable {V : Type*}
/-- A linear (ordinary, self-dual) incidence relation. -/
def Linear (G : SimpleGraph V) : Prop :=
  ∀ ⦃i j a b : V⦄, i ≠ j → G.Adj i a → G.Adj j a → G.Adj i b → G.Adj j b → a = b

def join (G : SimpleGraph V) (a b : V) : Option V :=
  if h : ∃ w, G.Adj a w ∧ G.Adj b w then some (Classical.choose h) else none

theorem join_adj {G : SimpleGraph V} {a b w : V} (h : join G a b = some w) : G.Adj a w ∧ G.Adj b w := by
  unfold join at h
  split at h
  next hh => cases h; exact Classical.choose_spec hh
  next => contradiction

theorem join_eq {G : SimpleGraph V} (hG : Linear G) {a b w : V} (hab : a ≠ b) (ha : G.Adj a w) (hb : G.Adj b w) : join G a b = some w := by
  have hx : ∃ w, G.Adj a w ∧ G.Adj b w := ⟨w,ha,hb⟩
  rw [join,dif_pos hx]; exact congrArg some (hG hab (Classical.choose_spec hx).1 (Classical.choose_spec hx).2 ha hb)

/-- One candidate line at infinity and two distinct directions. -/
structure Axis (G : SimpleGraph V) where
  l : V
  h : V
  v : V
  lh : G.Adj l h
  lv : G.Adj l v
  hv : h ≠ v

variable {G : SimpleGraph V}

def pencil (G : SimpleGraph V) (i l : V) := {r : V // G.Adj i r ∧ r ≠ l}
abbrev Axis.Row (A : Axis G) := pencil G A.h A.l
abbrev Axis.Col (A : Axis G) := pencil G A.v A.l
instance [Fintype V] (G : SimpleGraph V) (i l : V) : Fintype (pencil G i l) := by unfold pencil; infer_instance

def Axis.cell (A : Axis G) (r : A.Row) (c : A.Col) := join G r.val c.val

def Axis.Symbol (A : Axis G) (i : V) := pencil G i A.l

/-- Direction-dependent partial Latin symbol of a cell. -/
def Axis.word (A : Axis G) (i : V) (r : A.Row) (c : A.Col) : Option (A.Symbol i) := do
  let p ← A.cell r c
  let w ← join G i p
  if h : G.Adj i w ∧ w ≠ A.l then pure ⟨w,h⟩ else none

/-- Ordinary labeled forbidden J, with the 8 point and 7 line roles in fixed order. -/
structure Broken (G : SimpleGraph V) where
  H : V
  Vv : V
  S : V
  T : V
  a : V
  b : V
  c : V
  d : V
  l : V
  r1 : V
  r2 : V
  c1 : V
  c2 : V
  u : V
  v : V
  inj : [H,Vv,S,T,a,b,c,d,l,r1,r2,c1,c2,u,v].Nodup
  at_l : G.Adj H l ∧ G.Adj Vv l ∧ G.Adj S l ∧ G.Adj T l
  at_r1 : G.Adj H r1 ∧ G.Adj a r1 ∧ G.Adj b r1
  at_r2 : G.Adj H r2 ∧ G.Adj c r2 ∧ G.Adj d r2
  at_c1 : G.Adj Vv c1 ∧ G.Adj a c1 ∧ G.Adj c c1
  at_c2 : G.Adj Vv c2 ∧ G.Adj b c2 ∧ G.Adj d c2
  at_u : G.Adj S u ∧ G.Adj a u ∧ G.Adj d u
  at_v : G.Adj T v ∧ G.Adj b v ∧ G.Adj c v

abbrev Axis.Box (A : Axis G) := A.Row × A.Row × A.Col × A.Col

def holes [Fintype V] (G : SimpleGraph V) (a : V) := ((univ : Finset V).filter (fun b => join G a b = none)).card

def totalHoles [Fintype V] (G : SimpleGraph V) := ∑ a, holes G a

/-- Exclude original labels of all row/col names and the infinity line from a point. -/
def Axis.CornerOK (A : Axis G) (x : V) : Prop :=
  x ≠ A.l ∧ ¬G.Adj A.h x ∧ ¬G.Adj A.v x

/-- A joined diagonal with eligible direction, not itself an infinity-point label. -/
def Axis.DiagOK (A : Axis G) (I : Finset V) (p q : V) : Prop :=
  ∃ u s, G.Adj p u ∧ G.Adj q u ∧ s ∈ I ∧ G.Adj s u ∧ ¬ G.Adj A.l u

def Axis.TrueBox (A : Axis G) (I : Finset V) (z : A.Box) : Prop :=
  let (r,r',c,c') := z
  r ≠ r' ∧ c ≠ c' ∧ ¬G.Adj A.l r.val ∧ ¬G.Adj A.l r'.val ∧
  ¬G.Adj A.l c.val ∧ ¬G.Adj A.l c'.val ∧ ∃ a b e d : V,
  A.cell r c = some a ∧ A.cell r c' = some b ∧ A.cell r' c = some e ∧ A.cell r' c' = some d ∧
  A.CornerOK a ∧ A.CornerOK b ∧ A.CornerOK e ∧ A.CornerOK d ∧
  A.DiagOK I a d ∧ A.DiagOK I b e ∧
  ¬(G.Adj a b ∧ G.Adj a e) ∧ ¬(G.Adj b a ∧ G.Adj b d) ∧
  ¬(G.Adj e a ∧ G.Adj e d) ∧ ¬(G.Adj d b ∧ G.Adj d e)

def Axis.holeCells [Fintype V] (A : Axis G) : ℕ :=
  ((univ : Finset (A.Row × A.Col)).filter (fun z => A.cell z.1 z.2 = none)).card

def Axis.badD [Fintype V] (A : Axis G) (I : Finset V) : ℕ :=
  ((univ : Finset (V × V)).filter (fun z => ¬A.DiagOK I z.1 z.2)).card

def Axis.trueCount [Fintype V] (A : Axis G) (I : Finset V) : ℕ :=
  ((univ : Finset A.Box).filter (A.TrueBox I)).card

end
end E713.Pencil
