import Submission.A.Band

/-! Geometry of ordered triples in a chart. -/
noncomputable section
namespace Erdos104.M
open Erdos104 D A Cu

abbrev R := Fin 3
abbrev V := R × ℕ

def idx (e : Edge) (i : R) : ℕ := if i = 0 then fst e else if i = 1 then mid e else lst e
abbrev v (e : Edge) (i : R) : V := (i, idx e i)
def ctr (d : Draw) (l : V) := if l.1 = 0 then d.a l.2 else if l.1 = 1 then d.b l.2 else d.c l.2
abbrev u (d : Draw) (e : Edge) (i : R) := ctr d (v e i)

def verts (E : System) := Finset.univ.biUnion fun i : R => E.image (fun e => v e i)
lemma vertex {E : System} {e : Edge} (he : e ∈ E) (i : R) : v e i ∈ verts E :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ he⟩

/-- `q` is the angular scale; flatten the reference circle with center (0,1). -/
def z (q : ℝ) (p : Pt) : Pt := (p.1,(2*p.2 - p.1^2 - p.2^2)/(2*q))
def w (a p : Pt) : ℝ := p.1*(1-a.2) - a.1*(1-p.2)
def tang (q : ℝ) (a p : Pt) : Pt := (a.2-p.2,w a p/q)
def near (q K : ℝ) (opp : Bool) (p a b : Pt) : Prop :=
  if opp then len (a+b-2•p) ≤ K*q else len (a-b) ≤ K*q

/-- With one of the centers near (0,1), and the other on one of the two
arcs nearly tangent to the first. -/
structure Rough (K q : ℝ) (d : Draw) (E : System) : Prop where
  pos : 0 < q
  le : q ≤ 1
  small : ∀ e ∈ E, len (d.p e) ≤ 1/100
  wide : ∀ e ∈ E, q ≤ K*d.g e
  left : ∀ e ∈ E, len (d.x e - (0,1)) ≤ K*q
  pair : ∀ e ∈ E, ∃ b, near q K b (d.p e) (d.x e) (d.y e)

def Axis (d : Draw) (E : System) (q K : ℝ) (i : R) (b : Bool) : Prop :=
  ∀ e ∈ E, near q K b (d.p e) (d.x e) (u d e i)

/-- A pair of positions each carried by the same two curve indices are at
comparable distances in the chart. -/
def Spread (L : ℝ) (E : System) (P : Edge → Pt) : Prop :=
  ∀ i j : R, i ≠ j → ∀ e ∈ E, ∀ f ∈ E, ∀ g ∈ E, ∀ h ∈ E,
    idx e i = idx g i → idx f j = idx h j →
    ‖P e - P g‖ ≤ L * (‖P e - P f‖ + ‖P g - P h‖)

def Local (T : ℝ) (E : System) (P : Edge → Pt) : Prop :=
  ∃ i, ∀ e ∈ E, ∀ f ∈ E, idx e i = idx f i → ‖P e - P f‖ ≤ T

end Erdos104.M
