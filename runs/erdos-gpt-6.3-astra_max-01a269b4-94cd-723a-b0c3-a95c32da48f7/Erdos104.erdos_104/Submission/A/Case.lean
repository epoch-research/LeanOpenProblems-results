import Submission.A.Api
import Submission.A.Vector

noncomputable section
namespace Erdos104.A
open Erdos104 D Cu

abbrev Draw.anti (d : Draw) (e : Edge) := len (d.x e + d.y e - 2 • d.p e)

def Cluster (r : ℝ) (d : Draw) (E : System) := ∀ e ∈ E, ∀ f ∈ E,
    len (d.p e-d.p f) ≤ r ∧ len (d.x e-d.x f) ≤ r ∧
    len (d.y e-d.y f) ≤ r ∧ len (d.z e-d.z f) ≤ r

def Same (K : ℝ) (d : Draw) (E : System) := ∀ e ∈ E, len (d.x e - d.y e) ≤ K * d.g e

def Opp (d : Draw) (E : System) := ∀ e ∈ E, d.anti e ≤ 2 * d.g e ∧
    1000 * d.g e ≤ ang (d.p e) (d.x e) (d.z e) ∧
    1000 * d.g e ≤ ang (d.p e) (d.y e) (d.z e)

def Tight (d : Draw) (E : System) := ∀ e ∈ E, ∀ f ∈ E, d.g f ≤ d.g e →
    len (d.p f - d.p e) ≤ 1000 * d.g e ∧
    len (d.x f - d.x e) ≤ 1000 * d.g e ∧ len (d.y f - d.y e) ≤ 1000 * d.g e

def Anchor (K : ℝ) (d : Draw) (E : System) :=
    ∃ o : Pt, ∀ e ∈ E, len (d.x e-o) ≤ K*d.g e ∧ len (d.y e-o) ≤ K*d.g e

def Rect (d : Draw) (E : System) := ∃ a b : Pt, ∀ e ∈ E,
    len (a-d.x e) ≤ 1/100 ∧ len (b-d.y e) ≤ 1/100 ∧
    0 ≤ 4-len (a-d.y e)^2 ∧ 4-len (a-d.y e)^2 ≤ 4*d.g e^2 ∧
    0 ≤ 4-len (d.x e-b)^2 ∧ 4-len (d.x e-b)^2 ≤ 4*d.g e^2 ∧
    0 ≤ 4-len (a-b)^2 ∧ 4-len (a-b)^2 ≤ 4*d.g e^2

end Erdos104.A
