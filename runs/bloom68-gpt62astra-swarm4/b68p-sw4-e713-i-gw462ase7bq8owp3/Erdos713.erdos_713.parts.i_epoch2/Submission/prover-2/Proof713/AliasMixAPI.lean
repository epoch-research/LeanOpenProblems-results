import Submission.Proof713.Seq713

/-! The proof-independent API for the small-`B₂` placement. Importing this file
is sufficient for developing socket completion; it requires no mixing lemmas.
`Role.near` is the actual labeled six-row tree, plus the isolated anchor `a 5`.
`AliasMixMacro` checks the lists against `Alias.anchor`, `Alias.parent`, `Alias.child`. -/
open SimpleGraph Finset Function
namespace Erdos713.AliasLow
open Erdos713.Seq Alias

section
variable {R V : Type*}
/-- `adj v` lists the roles constrained to be neighbors of role `v`. -/
def Fits (adj : R → Finset R) (G : SimpleGraph V) (f : R → V) : Prop :=
  ∀ v p, p ∈ adj v → G.Adj (f p) (f v)

end

inductive Role
  | x : I → Role | a : I → Role | m : Fin 6 → Role
  deriving Fintype, DecidableEq, Repr

namespace Role
def near : Role → Finset Role
  | .x 0 => {.m 0, .m 1}
  | .x 1 => {.m 0, .m 3}
  | .x 2 => {.m 5}
  | .x 3 => {.m 1, .m 5}
  | .x 4 => {.m 4}
  | .x 5 => {.m 2, .m 3}
  | .x 6 => {.m 2, .m 4}
  | .a 0 => {.m 2}
  | .a 1 => {.m 4}
  | .a 2 => {.m 0}
  | .a 3 => {.m 3}
  | .a 4 => {.m 1}
  | .a 5 => ∅
  | .a 6 => {.m 5}
  | .m 0 => {.x 0, .x 1, .a 2}
  | .m 1 => {.x 3, .x 0, .a 4}
  | .m 2 => {.x 5, .x 6, .a 0}
  | .m 3 => {.x 1, .x 5, .a 3}
  | .m 4 => {.x 6, .x 4, .a 1}
  | .m 5 => {.x 2, .x 3, .a 6}
/-- A triple of distinct point roles not contained in a macro star. -/
def point : Role → Bool | .m _ => false | _ => true

def free3 (i j k : Role) : Prop := point i ∧ point j ∧ point k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  ∀ v : Fin 6, ¬ (i ∈ near (.m v) ∧ j ∈ near (.m v) ∧ k ∈ near (.m v))
instance (i j k : Role) : Decidable (free3 i j k) := by unfold free3; infer_instance

end Role

open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
abbrev nv (V : Type*) [Fintype V] := Fintype.card V

def bad (G : SimpleGraph V) (a b : V) : Prop := a = b ∨ cd G a b ≠ 2

def rowBad (G : SimpleGraph V) (a : V) : Finset V := univ.filter (bad G a)

def typical (G : SimpleGraph V) (a : V) : Prop := 10 * (rowBad G a).card ≤ nv V

abbrev rowNo (j : Fin 6) : Fin 8 := j.castSucc.castSucc

abbrev GroupId := I ⊕ Fin 8

def leftPt : GroupId → Role | .inl i => .a i | .inr j => .a (anchor j)
def rightPt : GroupId → Role | .inl i => .x i | .inr j => .x (parent j)

def joins (G : SimpleGraph V) (f : Role → V) (g : GroupId) := common G (f (leftPt g)) (f (rightPt g))

def choicesY (G : SimpleGraph V) (a w s : V) :=
  (nbr G w \ nbr G s).filter fun y => ¬bad G a y ∧ typical G y

/-- A simultaneous, label-respecting assignment for the point set `P₀` and
all 30 old lines; `pin (inl i,0)` and `pin (inl i,1)` are `wᵢ,sᵢ`.
Indices of `Role.m` use the original `Alias.row` order (not walk order).
`room` may be chosen arbitrarily large along the near-extremal sequence. -/
structure Placement (G : SimpleGraph V) (δ : ℝ) (room : ℕ) where
  f : Role → V
  pin : GroupId × Fin 2 → V
  path : Fits Role.near G f
  pair : ∀ p q, p.point → q.point → p ≠ q → f p ≠ f q ∧ ¬G.Adj (f p) (f q) ∧ cd G (f p) (f q) = 2
  typ : ∀ p, p.point → typical G (f p)
  noStar : ∀ p q r, Role.free3 p q r → ∀ W ∈ common G (f p) (f q), ¬G.Adj (f r) W
  apart : ∀ g h, g ≠ h → Disjoint (joins G f g) (joins G f h)
  pins : ∀ g, joins G f g = {pin (g,0),pin (g,1)}
  pinInj : Injective pin
  newPin : ∀ p, p.point → ∀ u, f p ≠ pin u
  mainRow : ∀ j : Fin 6, pin (.inr (rowNo j),0) = f (.m j)
  gap : ∀ i, δ*Real.sqrt (nv V) < ((nbr G (pin (.inl i,0)) \ nbr G (pin (.inl i,1))).card : ℝ)
  roomY : ∀ i, room < (choicesY G (f (.a i)) (pin (.inl i,0)) (pin (.inl i,1))).card
  alt : ∀ i p, p.point → p ≠ .a i → p ≠ .x i → ∀ W ∈ joins G f (.inl i),
    ¬bad G W (f p) ∧ ∀ K ∈ common G (f (.a i)) (f p), ¬bad G W K

end
end Erdos713.AliasLow
