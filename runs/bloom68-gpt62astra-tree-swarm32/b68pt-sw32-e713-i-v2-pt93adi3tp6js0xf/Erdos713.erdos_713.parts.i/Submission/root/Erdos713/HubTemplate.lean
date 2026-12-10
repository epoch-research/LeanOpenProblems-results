import FormalConjecturesUtil

/-! A labelled bipartite pattern and its graph of equality tests. -/

namespace E713

structure Pattern where
  leftSize : ℕ
  rightSize : ℕ
  edgeCount : ℕ
  left : Fin edgeCount → Fin leftSize
  right : Fin edgeCount → Fin rightSize

namespace Pattern

abbrev Role (F : Pattern) := Fin F.leftSize ⊕ Fin F.rightSize
abbrev IEdge (F : Pattern) := Fin F.edgeCount

/-- A realization in which all original role vertices are distinct. -/
def Occurs {A : Type*} (F : Pattern) (G : SimpleGraph A) : Prop :=
  ∃ a : F.Role → A, Function.Injective a ∧
    ∀ e, G.Adj (a (.inl (F.left e))) (a (.inr (F.right e)))

/-- The labels in an equality group, excluding its predecessor. -/
inductive Cell where
  | value | center | wing (side : Bool)
  deriving DecidableEq, Fintype

inductive Core (F : Pattern) (k : ℕ) where
  | role (r : F.Role)
  | mate (r : F.Role)
  | atCell (e : F.IEdge) (j : Fin k) (c : Cell)
  deriving DecidableEq, Fintype

namespace Core

def prev {F : Pattern} {k : ℕ} (e : F.IEdge) (j : Fin k) : Core F k :=
  if h : j.val = 0 then .role (.inr (F.right e))
  else .atCell e ⟨j.val-1, by omega⟩ .value

def last {F : Pattern} (k : ℕ) (e : F.IEdge) : Core F k :=
  if h : k = 0 then .role (.inr (F.right e)) else .atCell e ⟨k-1, by omega⟩ .value

def color {F : Pattern} {k : ℕ} : Core F k → Bool
  | .role (.inl _) | .mate (.inr _) | .atCell _ _ (.wing _) => true
  | _ => false

@[simp] theorem color_prev {F : Pattern} {k : ℕ} (e : F.IEdge) (j : Fin k) :
    (prev e j).color = false := by unfold prev; split <;> rfl
@[simp] theorem color_last {F : Pattern} (k : ℕ) (e : F.IEdge) :
    (last k e).color = false := by unfold last; split <;> rfl

end Core

inductive Book (F : Pattern) (k : ℕ) where
  | role (r : F.Role)
  | tester (e : F.IEdge) (j : Fin k) (s : Bool)
  deriving DecidableEq, Fintype

namespace Book

def length {F : Pattern} {k : ℕ} (t : ℕ) : Book F k → ℕ
  | .role _ => (8 * t) / 5 + 1
  | .tester .. => t + 1

def left {F : Pattern} {k : ℕ} : Book F k → Core F k
  | .role r => .role r
  | .tester e j _ => .atCell e j .center

def right {F : Pattern} {k : ℕ} : Book F k → Core F k
  | .role r => .mate r
  | .tester e j s => .atCell e j (.wing s)

@[simp] theorem color_lr {F : Pattern} {k : ℕ} (b : Book F k) :
    b.right.color = !b.left.color := by
  cases b with
  | role r => cases r <;> rfl
  | tester e j s => rfl

end Book

inductive Vertex (F : Pattern) (k t : ℕ) where
  | core (c : Core F k)
  | ear (b : Book F k) (i : Fin (b.length t)) (nextToRight : Bool)
  deriving DecidableEq, Fintype

inductive Arc (F : Pattern) (k t : ℕ) : Vertex F k t → Vertex F k t → Prop where
  | book (b : Book F k) : Arc F k t (.core b.left) (.core b.right)
  | earL (b : Book F k) (i : Fin (b.length t)) : Arc F k t (.core b.left) (.ear b i false)
  | earM (b : Book F k) (i : Fin (b.length t)) : Arc F k t (.ear b i false) (.ear b i true)
  | earR (b : Book F k) (i : Fin (b.length t)) : Arc F k t (.ear b i true) (.core b.right)
  | oldWing (e : F.IEdge) (j : Fin k) (s : Bool) : Arc F k t (.core (.prev e j)) (.core (.atCell e j (.wing s)))
  | newWing (e : F.IEdge) (j : Fin k) (s : Bool) : Arc F k t (.core (.atCell e j .value)) (.core (.atCell e j (.wing s)))
  | cross (e : F.IEdge) : Arc F k t (.core (.last k e)) (.core (.role (.inl (F.left e))))

def Vertex.color {F : Pattern} {k t : ℕ} : Vertex F k t → Bool
  | .core c => c.color
  | .ear b _ false => b.right.color
  | .ear b _ true => b.left.color

@[simp] theorem arc_color {F : Pattern} {k t : ℕ} {x y : Vertex F k t} (a : Arc F k t x y) :
    y.color = !x.color := by
  cases a <;> simp [Vertex.color] <;> rfl

def graph (F : Pattern) (k t : ℕ) : SimpleGraph (Vertex F k t) :=
  SimpleGraph.fromRel (Arc F k t)

theorem Arc.adj {F : Pattern} {k t : ℕ} {x y : Vertex F k t} (a : Arc F k t x y) :
    (F.graph k t).Adj x y := by
  rw [graph, SimpleGraph.fromRel_adj]
  exact ⟨by rintro rfl; have h := arc_color a; cases x.color <;> simp_all, Or.inl a⟩

theorem graph_bipartite (F : Pattern) (k t : ℕ) : (F.graph k t).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun x => if x.color then 1 else 0) ?_⟩
  intro x y h
  rw [graph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · rw [arc_color h]; cases x.color <;> decide
  · rw [arc_color h]; cases y.color <;> decide

end Pattern
end E713
