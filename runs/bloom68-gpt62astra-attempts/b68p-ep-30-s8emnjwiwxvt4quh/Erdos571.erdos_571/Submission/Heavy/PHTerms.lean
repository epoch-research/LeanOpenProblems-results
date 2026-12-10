import Submission.Construction.PBase

namespace PP.PH
open Finset

/-- Dependency terms for elementary instructions.  The labels name the positions
    supplied by an instruction (unused outputs may have arbitrary labels). -/
inductive Job where
  | seed
  | star (p : Job) (mid dst root : Pos)
  | fork (p : Job) (hub root : Pos)
  | bud (p : Job) (dst : Pos)
  deriving DecidableEq

@[simp] def Job.B : Job → Prop
  | .fork .. => False
  | _ => True
@[simp] def Job.Valid : Job → Prop
  | .seed => True
  | .star p .. | .fork p .. => p.Valid ∧ p.B
  | .bud p _ => p.Valid ∧ ¬p.B

inductive Slot | main | via | leaf deriving DecidableEq
abbrev Node := Job × Slot

@[simp] def Job.M (j : Job) : Node := (j,.main)
@[simp] def Job.I (j : Job) : Node := (j,.via)
@[simp] def Job.R (j : Job) : Node := (j,.leaf)

def arcs : Job → List (Node × Node)
  | .seed => [(Job.seed.M,Job.seed.R)]
  | j@(.star p ..) => [(p.M,j.I),(j.I,j.M),(j.M,j.R)]
  | j@(.fork p ..) => [(p.M,j.M),(j.M,j.R)]
  | j@(.bud p _) => [(p.M,j.M)]

/-- The graph of symbolic instructions; every arc has an owning valid job. -/
def Edge (x y : Node) : Prop := ∃ j : Job, j.Valid ∧ (x,y) ∈ arcs j

/-- A left inverse on actually used locations, not a requirement of uniqueness on dummies. -/
def name (lo : ℕ) : Node → Pos
  | (.seed,.main) => .hub lo
  | (.seed,.leaf) => .direct lo
  | (.star _ _ b _,.main) | (.bud _ b,.main) => b
  | (.star _ m _ _,.via) => m
  | (.star _ _ _ r,.leaf) | (.fork _ _ r,.leaf) => r
  | (.fork _ h _,.main) => h
  | _ => .hub lo

/-- A quantitative interface to the refined neighbourhood.  `r` is a lane loss
    factor independent of the reservation budget `N`. -/
structure Arena {V : Type} [Fintype V] (G : SimpleGraph V) (r N : ℕ) where
  W : Finset V
  z : V
  start : ∀ u ∈ W, G.Adj u z
  large : N ≤ W.card
  rich : V → Prop
  grow : ∀ {c}, rich c → ∃ U : Finset V, N ≤ U.card ∧ ∀ x ∈ U, x ∈ W ∧ G.Adj c x
  pair : V → V → Prop
  lift : ∀ {x y}, pair x y → ∃ U : Finset V, N ≤ U.card ∧
    ∀ c ∈ U, G.Adj x c ∧ G.Adj c y ∧ rich c
  route : ∀ (s : ℕ), 0 < s → ∀ (u : Fin (r*s) → V), (∀ i, u i ∈ W) →
    ∀ F : Finset V, F.card < N → ∃ c ∉ F, ∃ Y : Finset V, N ≤ Y.card ∧
      ∀ y ∈ Y, y ∈ W ∧ y ∉ F ∧ G.Adj y c ∧
        ∃ S : Finset (Fin (r*s)), s ≤ S.card ∧ ∀ i ∈ S, pair (u i) y

end PP.PH
