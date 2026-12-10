import Submission.EG.Toolbox
import Submission.EG.Selector

/-! Intermediate certificates for the decomposition argument. -/
namespace EG
noncomputable section
open Finset

structure PeelLayout (V : Vs) (E : Ed) where
  B : Vs
  C : Vs
  Bsub : B ⊆ V
  Csub : C ⊆ V
  disj : Disjoint B C
  saved : 100*(B ∪ C).card ≤ 99*V.card
  r : ℕ
  LB : ℕ → Vs
  LC : ℕ → Vs
  spokes : Selector.ReservedSpokes V B C (nbr E V) 2 r LB LC
  routeB : Routable B (inside E B) r
  routeC : Routable C (inside E C) r

def CleanAt (n s : ℕ) : Prop := ∀ {V : Vs} {E : Ed}, V.card ≤ n → On V E →
  ∃ R ⊆ E, Covers (E \ R) (10000*V.card) ∧ R.card ≤ 10000*s*lg n*V.card

structure Buffered (V : Vs) (E : Ed) (n : ℕ) where
  Q : Vs
  sub : Q ⊆ V
  qpos : 2 ≤ Q.card
  scale : ℕ
  large : initialWidth n ≤ scale
  R : Ed
  remain : R ⊆ E
  covered : Covers (E \ R) ((2^2000)*Q.card)
  robust : Robust Q (inside R Q) (betaDen n) (scale^8)
  thin : (cross R Q (V \ Q)).card ≤ Q.card * scale * (lg n)^8

/-- Stars transferred to the internal problem, with an edge pool kept for later routing. -/
structure Screened (V Q : Vs) (H K : Ed) (n d : ℕ) where
  Y : Vs
  marks : Vs
  Ys : Y ⊆ V \ Q
  ms : marks ⊆ Q
  YsSmall : 10000 * Y.card ≤ Q.card
  marksSmall : 1000000 * (1 + 3 * betaDen n) * marks.card ≤ Q.card
  single : Ed
  taken : Ed
  apart : Disjoint single taken
  singleSub : single ⊆ H
  takenSub : taken ⊆ H
  singleCost : single.card ≤ Q.card
  takenOn : On (Q ∪ Y) taken
  core : Robust (Q ∪ Y) (K ∪ taken) (8 * betaDen n) (cleanWidth n)
  row : ∀ x ∈ Q \ marks, (nbr (H \ (single ∪ taken)) (V \ Q) x).card ≤ d
  col : ∀ y ∈ V \ Q, (nbr (H \ (single ∪ taken)) (Q \ marks) y).card ≤ d

/-- Branch sets with one retained boundary edge at most to each fixed outsider. -/
structure Branches (V Q : Vs) (H J : Ed) (d : ℕ) where
  groups : Finset Vs
  sub : ∀ g ∈ groups, g ⊆ Q
  disj : (groups : Set Vs).PairwiseDisjoint id
  small : 1000*((Q \ groups.biUnion id).card + groups.card) ≤ Q.card
  keep : Ed
  keepSub : keep ⊆ H
  cost : (H \ keep).card ≤ Q.card
  row : ∀ g ∈ groups, ∀ x ∈ g, (nbr keep (V \ Q) x).card ≤ d
  col : ∀ g ∈ groups, ∀ y ∈ V \ Q, (nbr keep g y).card ≤ 1
  route : ∀ g ∈ groups, Routable g (inside J g) d

/-- Covers measured at a possibly nonintegral budget. -/
def RB (E : Ed) (z : ℝ) : Prop := ∃ k : ℕ, Covers E k ∧ (k : ℝ) ≤ z

/-- A dense induction node can pay its costs at any sufficiently large unit price. -/
def DenseStepAt (n c : ℕ) : Prop := ∀ {V : Vs} {E : Ed}, V.card = n → On V E →
  n^2 ≤ E.card * (lg n)^4 → ∀ z : ℝ, (c : ℝ) ≤ z →
  (∀ {W : Vs} {F : Ed}, W.card < n → On W F → RB F (z * W.card)) → RB E (z * n)

end
end EG
