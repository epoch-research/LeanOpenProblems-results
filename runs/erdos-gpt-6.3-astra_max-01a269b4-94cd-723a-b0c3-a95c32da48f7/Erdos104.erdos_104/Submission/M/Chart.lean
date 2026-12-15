import Submission.M.Cone
import Submission.M.Rough
import Submission.M.Shrink

noncomputable section
namespace Erdos104.M
open Erdos104 D A Cu

/-- The third direction can escape the rescaled chart. -/
inductive Face where | top | bot | steep deriving DecidableEq
instance : Fintype Face := ⟨{.top,.bot,.steep}, by intro i; cases i <;> simp⟩
open Face

/-- Location of the centers relevant to one mode of the chart. -/
def placeOK (K q ε : ℝ) (p a : Pt) (s : Face) : Prop :=
  match s with
  | top => len (a-(0,1)) ≤ K*q
  | bot => len ((0,1)+a-2•p) ≤ K*q
  | steep => q ≤ ε * |w a p|

abbrev Regime := Option (R → Face)

def Mixed (t : R → Face) : Prop := ∃ i, t i = bot

/-- Rescaling data at the actual unit incidences. -/
structure Arc (K ε q : ℝ) (d : Draw) (E : System) (T : Regime) : Prop where
  base : Rough K q d E
  tiny : ∀ e ∈ E, ‖z q (d.p e)‖ ≤ ε
  kind : match T with
    | none => 1 ≤ K*q
    | some t => q ≤ ε ∧ t 0 = top ∧ t 1 ≠ steep ∧
      (Mixed t → ∀ e ∈ E, |(d.p e).1| ≤ ε*q) ∧
      ∀ e ∈ E, ∀ i, placeOK K q ε (d.p e) (u d e i) (t i)

def shear (s : ℝ) (p : Pt) : Pt := (p.1+s*p.2, p.2)
def pos (q s : ℝ) (d : Draw) (e : Edge) := shear s (z q (d.p e))

def Slope (q s : ℝ) (a p : Pt) : ℝ := w a p / (q*(a.2-p.2)+s*w a p)

structure Stage (K s : ℝ) (T : Regime) where
  E : System
  d : Draw
  q : ℝ
  m : V → ℝ
  ε : ℝ
  hε : 0 < ε
  good : Good d E
  arc : Arc K ε q d E T
  bd : ∀ l ∈ verts E, |m l| ≤ K
  sep : ∀ l ∈ verts E, ∀ r ∈ verts E, l.1 ≠ r.1 → 1 ≤ K * |m l-m r|
  incl : ∀ e ∈ E, ∀ i : R, |Slope q s (u d e i) (d.p e) - m (v e i)| ≤ ε ∧
    max q |w (u d e i) (d.p e)| ≤ K * |q*((u d e i).2-(d.p e).2)+s*w (u d e i) (d.p e)|
  chord : ∀ i : R, ∀ e ∈ E, ∀ f ∈ E, v e i = v f i →
    |(pos q s d e).2 - (pos q s d f).2 - m (v e i) * ((pos q s d e).1 - (pos q s d f).1)| ≤
      ε * |(pos q s d e).1 - (pos q s d f).1|
  sign : ∀ e ∈ E, ∀ f ∈ E, ∀ i, 0 <
    (q*((u d e i).2-(d.p e).2)+s*w (u d e i) (d.p e))*
    (q*((u d f i).2-(d.p f).2)+s*w (u d f i) (d.p f))

end Erdos104.M
