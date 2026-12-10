import FormalConjecturesUtil

/-! Counting greedy extensions of edge-rooted schedules using two words and skip slots. -/
namespace SkipTree

open SimpleGraph

structure Plan (V : Type*) where
  x : V
  y : V
  steps : List (V × V)

namespace Plan
variable {V : Type*}
def seed (x y : V) : Plan V := ⟨x, y, []⟩
def add (p : Plan V) (a z : V) : Plan V := ⟨p.x,p.y,p.steps ++ [(a,z)]⟩
def roles (p : Plan V) : List V := p.x :: p.y :: p.steps.map Prod.snd
def parents (p : Plan V) : List V := p.steps.map Prod.fst
def edges (p : Plan V) : List (V × V) := (p.x,p.y) :: p.steps
@[simp] lemma seed_roles (x y : V) : (seed x y).roles = [x,y] := rfl
@[simp] lemma seed_parents (x y : V) : (seed x y).parents = [] := rfl
@[simp] lemma seed_edges (x y : V) : (seed x y).edges = [(x,y)] := rfl
@[simp] lemma add_roles (p : Plan V) (a z : V) : (p.add a z).roles = p.roles ++ [z] := by simp [roles, add]
@[simp] lemma add_parents (p : Plan V) (a z : V) : (p.add a z).parents = p.parents ++ [a] := by simp [parents, add]
@[simp] lemma add_edges (p : Plan V) (a z : V) : (p.add a z).edges = p.edges ++ [(a,z)] := by simp [edges, add]

inductive Legal : Plan V → Prop where
  | seed (x y : V) (h : x ≠ y) : Legal (Plan.seed x y)
  | add {p : Plan V} (hp : Legal p) (a z : V) (ha : a ∈ p.roles) (hz : z ∉ p.roles) : Legal (p.add a z)

/-- Enough relation to transfer the proof fields of an unrooted configuration. -/
structure Rel (p q : Plan V) : Prop where
  roles : p.roles.Perm q.roles
  parents : p.parents.Perm q.parents
  edges : ∀ a b, (a,b) ∈ q.edges → (a,b) ∈ p.edges ∨ (b,a) ∈ p.edges
end Plan

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [Inhabited W]

@[ext] structure Cfg (p : Plan V) (G : SimpleGraph W) where
  f : V → W
  slots : V → List (List W)
  free : List W
  waste : List W
  outside : ∀ a ∉ p.roles, f a = default
  map_edge : ∀ a b, (a,b) ∈ p.edges → G.Adj (f a) (f b)
  size_slots : ∀ v, (slots v).length = p.parents.count v
  skips : ∀ v, ∀ w ∈ (slots v).flatten, ¬G.Adj (f v) w
  bag : (↑(p.roles.map f) : Multiset W) + (∑ v, (↑(slots v).flatten : Multiset W)) + (↑free : Multiset W) + (↑waste : Multiset W) = Finset.univ.val

/-- A configuration in which a leaf at `a` can be attached by scanning the free word. -/
abbrev Live {p : Plan V} {G : SimpleGraph W} (a : V) (c : Cfg p G) : Prop :=
  ∃ w ∈ c.free, G.Adj (c.f a) w

end SkipTree
