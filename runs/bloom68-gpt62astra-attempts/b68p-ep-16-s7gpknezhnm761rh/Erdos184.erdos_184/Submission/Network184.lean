import Submission.Ribbon184

/-! Projected simple paths and their physical links. Each regular link is a
two-edge walk through a center. Singleton nodes represent one actual hub. -/
namespace EG184
set_option linter.style.openClassical false
open scoped Classical
universe u
variable {V : Type u} {t : ℕ}
structure Hop (V : Type u) where
  key : Key V
  back : Bool
  deriving DecidableEq

def Hop.src (h : Hop V) : Node V := if h.back then h.key.2 else .inl h.key.1
def Hop.dst (h : Hop V) : Node V := if h.back then .inl h.key.1 else h.key.2

def Thread (u v : Node V) : List (Hop V) → Prop
  | [] => u = v
  | h::s => u = h.src ∧ Thread h.dst v s
abbrev Positions {n : ℕ} (routes : Fin n → List (Hop V)) := Σ i : Fin n, Fin (routes i).length
def hopAt {n : ℕ} (routes : Fin n → List (Hop V)) (j : Positions routes) := (routes j.1).get j.2

structure Sketch {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P} (D : Ready F) where
  routes : Fin D.rs.length → List (Hop V)
  chain : ∀ i, Thread (.inl (J.cell (D.rs.get i).start)) (.inl (J.cell (D.rs.get i).stop)) (routes i)
  known : ∀ j, (hopAt routes j).key ∈ J.keys B.H
  localOnly : ∀ i, (D.rs.get i).flag = none → routes i = []
  short : ∀ i, (routes i).length ≤ t^5
  demand : ∀ k ∈ J.keys B.H, (10^8 : ℝ) * ((Finset.univ.filter (fun j : Positions routes => (hopAt routes j).key = k)).card : ℝ) ≤ J.W B.Z B.H k
  incidents : ∀ c ∈ J.cl, (Finset.univ.filter (fun j : Positions routes => (hopAt routes j).key.1 = c ∨ (hopAt routes j).key.2 = .inl c)).card ≤ 200*J.U.card

noncomputable def linkEdges (a : Tri V) : Finset (Sym2 V) := {s(a.1,a.2.1),s(a.2.1,a.2.2)}
structure Links {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P} {D : Ready F} (R : Sketch D) where
  link : Positions R.routes → Tri V
  ok : ∀ j, link j ∈ offers J B.Z B.H P.col (hopAt R.routes j).key (D.rs.get j.1).side
  disj : Pairwise fun j j' => Disjoint (linkEdges (link j)) (linkEdges (link j'))
  load : ∀ x, (Finset.univ.filter (fun j : Positions R.routes => (link j).1 = x ∨
    (ordinary (hopAt R.routes j).key.2 ∧ (link j).2.2 = x))).card ≤ t^930

end EG184
