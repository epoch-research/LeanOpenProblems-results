import Submission.Chains
import Submission.Grow
import Submission.RoutingAPI

namespace E184

structure Hole where
  x : ℕ
  y : ℕ
  dom : Nodes
  allow : Nodes
  deriving DecidableEq

def Hole.edge (j : Hole) : Edge := s(j.x,j.y)
def Hole.tips (j : Hole) : List ℕ := [j.x, j.y]

structure Frame where
  body : List ℕ
  holes : List Hole
  deriving DecidableEq

def Frame.fixed (f : Frame) : Edges := cedges f.body \ (f.holes.map Hole.edge).toFinset

def Frame.Valid (f : Frame) : Prop :=
  f.body.Nodup ∧ (3 ≤ f.body.length ∨ (f.body.length = 2 ∧ f.holes = [])) ∧
  (f.holes.map Hole.edge).Nodup ∧ ∀ j ∈ f.holes,
    j.edge ∈ cedges f.body ∧ j.x ≠ j.y ∧ j.x ∈ j.dom ∧ j.y ∈ j.dom ∧ j.allow ⊆ j.dom

/-- Resolved paths for the holes of one frame, in request order. Interior vertices are
 disjoint from the frame and each other. -/
def Frame.Filled (f : Frame) (ps : List (List ℕ)) : Prop :=
  List.Forall₂ (fun j p => p.Nodup ∧ p.head? = some j.x ∧ p.getLast? = some j.y ∧
    ∀ z ∈ p, z ≠ j.x → z ≠ j.y → z ∉ f.body) f.holes ps ∧
  (ps.map (fun p => p.tail.dropLast)).Pairwise List.Disjoint

def FramesLoad (fs : List Frame) (z : ℕ) : ℕ := ((fs.flatMap Frame.holes).flatMap Hole.tips).count z

structure CoreFamily (v : Nodes) (e : Edges) (h : ℕ) (cs : List Nodes) : Prop where
  pairwise_disjoint : cs.Pairwise Disjoint
  sub : ∀ c ∈ cs, c ⊆ v
  two : ∀ c ∈ cs, 2 ≤ c.card
  expansion : ∀ c ∈ cs, Expand c e h

def carriers (cs : List Nodes) : Nodes := cs.foldr (· ∪ ·) ∅

noncomputable def inner (e : Edges) (cs : List Nodes) : Edges := Union (cs.map (fun c => cut e c c))

def RichSet (v : Nodes) (e : Edges) (cs : List Nodes) (r : ℕ) : Nodes :=
  (v \ carriers cs).filter (fun y => cs.any (fun c => decide (r ≤ (nbrs c e y).card)))

/-- A linear estimate for graphs entirely partitioned into internally expanding classes,
 with arbitrary cross edges. Sufficiently large fixed power margin: n ≤ h * n^.0001. -/
def DenseSolver : Prop := ∃ K : ℕ, ∀ (v : Nodes) (e : Edges) (h q : ℕ) (cs : List Nodes),
  IsGraph v e → CoreFamily v e h cs → carriers cs = v →
  v.card ≤ h*q → q^10000 ≤ v.card → HasParts e (K*v.card)

end E184
