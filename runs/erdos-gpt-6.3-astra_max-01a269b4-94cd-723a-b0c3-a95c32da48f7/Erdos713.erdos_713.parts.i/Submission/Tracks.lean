import Submission.RouteOps
import Submission.RouteCut

/-!
# Wide steps and generic paths

The parameters of a step include the ranks of the two positions (p,q),
the box or transversal (m) and the label (z), and the widths a,b,h of
the two positions and label over the box.  Conditional on the box the
three vertices are independent.  The two further entries are used for
tracking any correlation of the label with a position.
-/
namespace EP713
open Finset
open scoped Classical
noncomputable section

structure Profile where
  p : ℝ
  q : ℝ
  m : ℝ
  z : ℝ
  a : ℝ
  b : ℝ
  h : ℝ
  l : ℝ
  r : ℝ

namespace Profile
variable (P : Profile)

def flip : Profile := ⟨P.q,P.p,P.m,P.z,P.b,P.a,P.h,P.r,P.l⟩
def turn (i : ℕ) := carrier P P.flip i
def gain := P.m + P.a + P.b + P.h - (P.p + P.q)/2

structure Wide : Prop where
  ha : 0 < P.a
  hb : 0 < P.b
  hh : 0 < P.h
  tx : 0 < P.m + P.a - P.p
  ty : 0 < P.m + P.b - P.q

@[simp] lemma flip_flip : P.flip.flip = P := rfl
@[simp] lemma turn_zero : P.turn 0 = P := rfl
@[simp] lemma turn_one : P.turn 1 = P.flip := rfl
@[simp] lemma turn_succ (i : ℕ) : P.turn (i+1) = (P.turn i).flip := by
  unfold turn carrier
  split_ifs <;> first | rfl | omega
@[simp] lemma turn_turn (i j : ℕ) : (P.turn i).turn j = P.turn (i+j) := by
  unfold turn carrier
  split_ifs <;> first | rfl | omega

lemma flip_turn (i : ℕ) : P.flip.turn i = P.turn (i+1) := by
  rw [← turn_one P,turn_turn,Nat.add_comm]

@[simp] lemma flip_gain : P.flip.gain = P.gain := by simp only [gain,flip]; ring
@[simp] lemma turn_gain (i : ℕ) : (P.turn i).gain = P.gain := by
  unfold turn carrier
  split <;> simp

lemma turn_alt (i : ℕ) : P.turn i = P ∨ P.turn i = P.flip := by
  unfold turn carrier
  split <;> simp

variable {P}
lemma Wide.flipped (h : P.Wide) : P.flip.Wide := ⟨h.hb,h.ha,h.hh,h.ty,h.tx⟩
lemma Wide.turned (h : P.Wide) (i : ℕ) : (P.turn i).Wide := by
  rcases P.turn_alt i with e|e <;> rw [e]
  · exact h
  · exact h.flipped
end Profile

variable {V : Type} {G : SimpleGraph V} {d : Finset V → ℝ} {L M : V}
    {P : Profile} {x y t c : V} {k : ℕ} {r : Route V}

/-- One projection, x on L and y on M. -/
structure CellStep (G : SimpleGraph V) (d : Finset V → ℝ) (L M : V)
    (P : Profile) (x y t c : V) : Prop where
  onL : G.Adj L x
  onM : G.Adj M y
  tx : G.Adj t x
  ty : G.Adj t y
  tc : G.Adj t c
  dx : d {x} = P.p
  dy : d {y} = P.q
  dt : d {t} = P.m
  dc : d {c} = P.z
  dtx : d {x,t} = P.m + P.a
  dty : d {y,t} = P.m + P.b
  dtc : d {c,t} = P.m + P.h
  dxc : d {x,c} = P.l
  dyc : d {y,c} = P.r
  rank : d {x,y,t,c} = P.m + P.a + P.b + P.h

lemma CellStep.flip (H : CellStep G d L M P x y t c) : CellStep G d M L P.flip y x t c := by
  refine ⟨H.onM,H.onL,H.ty,H.tx,H.tc,H.dy,H.dx,H.dt,H.dc,H.dty,H.dtx,H.dtc,H.dyc,H.dxc,?_⟩
  simp only [Profile.flip]
  dcalc [H.rank]

lemma CellStep.map (H : CellStep G d L M P x y t c) {f : V → V} (hf : Replica G d f)
    (hl : f L = L) (hm : f M = M) : CellStep G d L M P (f x) (f y) (f t) (f c) := by
  refine ⟨hl ▸ hf.adj H.onL,hm ▸ hf.adj H.onM,hf.adj H.tx,hf.adj H.ty,hf.adj H.tc,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dcalc [hf.dim {x},H.dx]
  · dcalc [hf.dim {y},H.dy]
  · dcalc [hf.dim {t},H.dt]
  · dcalc [hf.dim {c},H.dc]
  · dcalc [hf.dim {x,t},H.dtx]
  · dcalc [hf.dim {y,t},H.dty]
  · dcalc [hf.dim {c,t},H.dtc]
  · dcalc [hf.dim {x,c},H.dxc]
  · dcalc [hf.dim {y,c},H.dyc]
  · dcalc [hf.dim {x,y,t,c},H.rank]

/-- A path of copies of a step with full Markov rank. -/
structure Track (G : SimpleGraph V) (d : Finset V → ℝ) (L M : V)
    (P : Profile) (r : Route V) (k : ℕ) : Prop where
  neat : r.Neat G L M k
  start : d {r.p 0} = P.p
  finish : d {r.p k} = (P.turn k).p
  step : ∀ i, i < k → CellStep G d (carrier L M i) (carrier M L i) (P.turn i)
    (r.p i) (r.p (i+1)) (r.t i) (r.c i)
  rank : d (r.support k) = (d {r.p 0} + d {r.p k})/2 + k*P.gain

namespace Route
variable (r : Route V)
/-- Fiber over the boundary. -/
def latent (d : Finset V → ℝ) (k : ℕ) := relD d (r.boundary k) (r.support k)

def front (k : ℕ) := insert (r.p 0) (r.colors k)
def back (k : ℕ) := insert (r.p k) (r.colors k)

/-- A pivot is an internal position or a box forced by the boundary. -/
def Pivot (d : Finset V → ℝ) (k : ℕ) : Prop :=
    (∃ i, 0 < i ∧ i < k ∧ relD d (r.boundary k) {r.p i} = 0) ∨
    (∃ i, i < k ∧ relD d (r.boundary k) {r.t i} = 0)

lemma latent_eq (d : Finset V → ℝ) (k : ℕ) :
    r.latent d k = d (r.support k) - d (r.boundary k) := by
  simp only [latent,relD,union_eq_left.mpr (r.boundary_sub k)]

end Route
end
end EP713
