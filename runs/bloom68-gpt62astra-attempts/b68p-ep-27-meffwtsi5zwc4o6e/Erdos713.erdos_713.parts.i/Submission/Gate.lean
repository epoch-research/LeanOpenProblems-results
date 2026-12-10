import FormalConjecturesUtil

namespace E713
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- A,B,C,D,P,Q,R; lines are AB,CD,AC,BD,AD,BC,U,V. -/
def row : Fin 7 → Finset (Fin 8) := ![{0,2,4}, {0,3,5}, {1,2,5}, {1,3,4}, {0,1,6}, {2,3,6,7}, {4,5,7}]
def Split {X : Type*} (G : SimpleGraph X) : Prop :=
  ∃ (p : Fin 7 ↪ X) (l : Fin 8 ↪ X), (∀ i j, p i ≠ l j) ∧ ∀ i j, j ∈ row i → G.Adj (p i) (l j)

namespace Gate

def r (k : ℕ) := 200*k^6
def u (k : ℕ) := k^4
def v (k : ℕ) := k^2
def mu (k : ℕ) := 200*k^2
def mainCount (k : ℕ) := 8*mu k+1
def pairCount (k : ℕ) (p : Fin 7) := if p = 5 then 31*k^4 else 62*k^4
def padding (k : ℕ) := 100*k^6+2*mu k+2
abbrev Test (k : ℕ) := (Fin 7 × Fin (mainCount k)) ⊕ (Fin 7 × Fin 8 × Fin 8 × Fin (62*k^4))
abbrev Flag (k : ℕ) := Fin 8 ⊕ Test k
abbrev Port (k : ℕ) := (Test k × Fin 8) ⊕ (Fin 2 × Fin (padding k))
def role {k} : Test k → Fin 7 := Sum.elim Prod.fst Prod.fst

def support {k} : Test k → Finset (Fin 8)
  | .inl (p,_) => row p
  | .inr (p,i,j,b) => if i ∈ row p ∧ j ∈ row p ∧ i < j ∧ b.val < pairCount k p then {i,j} else ∅
def padLine (i : Fin 2) : Fin 8 := if i = 0 then 6 else 7
def line {k} : Port k → Fin 8 := Sum.elim Prod.snd (fun a => padLine a.1)
def attached {k} : Flag k → Port k → Prop
  | .inl l, z => line z = l
  | .inr t, .inl (t',l) => t = t' ∧ l ∈ support t
  | .inr _, .inr _ => False

def width {k} : Flag k → ℕ := Sum.elim (fun _ => u k) (fun _ => v k)
abbrev Private (k : ℕ) := (f : Flag k) × {z : Port k // attached f z} × Fin (width f)
abbrev Small (k : ℕ) := Flag k ⊕ Port k
abbrev Big (k : ℕ) := Flag k ⊕ Private k
abbrev Vertex (k : ℕ) := Small k ⊕ Big k

def incidence {k} : Small k → Big k → Prop
  | .inl a, .inl b => a = b
  | .inr z, .inl b => attached b z
  | .inl a, .inr w => a = w.1
  | .inr z, .inr w => z = w.2.1.val

def adj {k} : Vertex k → Vertex k → Prop
  | .inl x, .inr y => incidence x y
  | .inr y, .inl x => incidence x y
  | _, _ => False

def graph (k : ℕ) : SimpleGraph (Vertex k) where
  Adj := adj
  symm := ⟨by rintro (a|a) (b|b) <;> simp [adj]⟩
  loopless := ⟨by rintro (a|a) <;> simp [adj]⟩

def anchor {k} (f : Flag k) : Vertex k := .inl (.inl f)
def center {k} (f : Flag k) : Vertex k := .inr (.inl f)
def port {k} (z : Port k) : Vertex k := .inl (.inr z)
def witness {k} (f : Flag k) (z : Port k) (ha : attached f z) (i : Fin (width f)) : Vertex k := .inr (.inr ⟨f, ⟨z,ha⟩, i⟩)

theorem bip (k) : (graph k).IsBipartite := by
  refine ⟨Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1), ?_⟩
  rintro (x|x) (y|y) h <;> first | contradiction | exact Fin.zero_ne_one | exact Ne.symm Fin.zero_ne_one

theorem haveCopy {k} {X : Type*} {G : SimpleGraph X} (e : Vertex k ↪ X)
    (h : ∀ x y, incidence x y → G.Adj (e (.inl x)) (e (.inr y))) : graph k ⊑ G := by
  refine ⟨⟨⟨e, ?_⟩, e.injective⟩⟩
  rintro (x|x) (y|y) hh
  · contradiction
  · exact h x y hh
  · exact (h _ _ hh).symm
  · contradiction

def s (k) := Fintype.card (Small k)
def h (k) := Fintype.card (Vertex k)
def extra (k) := 12*u k+64
def cap (k) := s k+extra k

end Gate
end
end E713
