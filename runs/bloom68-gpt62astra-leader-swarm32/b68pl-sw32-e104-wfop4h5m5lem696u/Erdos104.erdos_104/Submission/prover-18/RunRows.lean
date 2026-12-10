import Submission.RunCriterion

/-! Real marked subsets supporting terminal, shared-label, or parabolic score splits.
Every role may have its own type; only the `image` of participating labels is counted. -/
noncomputable section
open scoped Classical
namespace Erdos104.RunSidon
open Finset RunExits

structure Row (E A B C : Type*) where
  root : Finset E
  a : E → A
  b : E → B
  c : E → C
  cut : Finset E → Finset E → Prop

namespace Row
variable {E A B C F : Type*}
def prof (R : Row E A B C) (M : Finset E) : Profile := actual M R.a R.b R.c
abbrev width (R : Row E A B C) (M : Finset E) : ℕ := (R.prof M).size

def Caps (R : Row E A B C) (d : ℕ) : Prop := PairCap R.root R.a R.b d ∧ PairCap R.root R.b R.c d ∧ PairCap R.root R.c R.a d

def Strict (R : Row E A B C) : Prop := ∀ ⦃M T⦄, M ⊆ R.root → R.cut M T → T ⊂ M

def reaches (R : Row E A B C) := Relation.ReflTransGen R.cut

def exceptional (R : Row E A B C) (M T : Finset E) := RunExits.exceptional M T R.a R.b R.c

/-- `Choice` is geometric information at a single node of width `n`; it has
no attainment/envelope or extremal hypotheses. The discarded nontangent mass
is charged at this split only (never added along a run). -/
def Choice (R : Row E A B C) (F : Type*) [Field F] [CharZero F] (M : Finset E) (h : ℕ) : Prop :=
  M.card ≤ R.width M ∨
  (∃ (s : Setoid E) (f : E → Quotient s),
     (∀ i ∈ M, ∀ j ∈ M, R.b i = R.b j → f i = f j) ∧
     (∀ i ∈ M, ∀ j ∈ M, R.c i = R.c j → f i = f j) ∧
     ∀ i ∈ M, R.cut M (M.filter fun e => f e = f i)) ∨
   ∃ S : ParabolicCells.Scores F A B C E, S.M = M ∧ S.a = R.a ∧ S.b = R.b ∧ S.c = R.c ∧
     h * (M.filter (fun e => ¬ S.Tangent e)).card ≤ (R.width M)^2 ∧
     ∀ i ∈ M, S.Tangent i → R.cut M (S.cell i)
end Row
end Erdos104.RunSidon
