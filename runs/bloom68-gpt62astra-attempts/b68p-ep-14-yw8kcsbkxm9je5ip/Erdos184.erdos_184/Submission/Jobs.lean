import Submission.LocalDefs

/-! # Patch requests for the cycle partition -/
namespace EG184.Local

inductive Job where
  | one (p : Word)
  | two (p q : Word)
  deriving DecidableEq

def Job.words : Job → List Word
  | .one p => [p]
  | .two p q => [p,q]

abbrev jobWords (J : List Job) := J.flatMap Job.words
abbrev jobList (J : List Job) := (jobWords J).flatMap wordEdges
abbrev jobEdges (J : List Job) := (jobList J).toFinset
abbrev jobLoad (J : List Job) (v : ℕ) := ((jobWords J).flatMap Lovasz.endpoints).count v

structure GoodPath (V T : Finset ℕ) (w : Word) : Prop where
  path : Lovasz.IsPathWord V w
  source : w.headD 0 ∈ T
  target : w.getLastD 0 ∈ T

/-- For two paths either orientation of the pairing is allowed. -/
def Job.Good (V T : Finset ℕ) (tag : ℕ → ℕ) : Job → Prop
  | .one p => GoodPath V T p ∧ tag (p.headD 0) = tag (p.getLastD 0)
  | .two p q => GoodPath V T p ∧ GoodPath V T q ∧ Disjoint p.toFinset q.toFinset ∧
      ((tag (p.headD 0) = tag (q.headD 0) ∧ tag (p.getLastD 0) = tag (q.getLastD 0)) ∨
       (tag (p.headD 0) = tag (q.getLastD 0) ∧ tag (p.getLastD 0) = tag (q.headD 0)))

/-- Costs of the part of the body not placed into requests are already paid. -/
structure Prepared (V T : Finset ℕ) (tag : ℕ → ℕ) (E : Edges) (J : List Job)
    (countBound loadBound wasteBound : ℕ) : Prop where
  good : ∀ j ∈ J, j.Good V T tag
  nodup : (jobList J).Nodup
  sub : jobEdges J ⊆ E
  count : (jobWords J).length ≤ countBound
  load : ∀ v, jobLoad J v ≤ loadBound
  waste : cost (E \ jobEdges J) ≤ wasteBound

end EG184.Local
