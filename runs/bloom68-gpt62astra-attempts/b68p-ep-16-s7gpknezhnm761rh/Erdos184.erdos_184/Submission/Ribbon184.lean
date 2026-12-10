import Submission.Scene184

/-! Excursion paths, their conceptual node itineraries, and return paths. -/
namespace EG184
set_option linter.style.openClassical false
open scoped Classical
set_option exponentiation.threshold 4096
universe u
variable {V : Type u} {t : ℕ}

/-- A path with designated anchors at positions 0,2,4,... . A regular ribbon
has a return side; `none` is for a single-cluster exceptional-neighbor path. -/
structure Ribbon (V : Type u) where
  flag : Option Bool
  start : V
  run : List (V × V)
  deriving DecidableEq

namespace Ribbon
def side (p : Ribbon V) := p.flag.getD false
def word (p : Ribbon V) := p.start :: p.run.flatMap fun a => [a.1,a.2]
def anchors (p : Ribbon V) := p.start :: p.run.map Prod.snd
def stop (p : Ribbon V) := (p.run.map Prod.snd).getLastD p.start
def tripSeq (x : V) : List (V × V) → List (Tri V)
  | [] => []
  | (l,z)::s => (x,l,z) :: tripSeq z s
def trips (p : Ribbon V) := tripSeq p.start p.run
noncomputable def edges (p : Ribbon V) := edgeListSet p.word
end Ribbon

noncomputable def mainEdges {J : Scene V t} {B : Smooth J} {P : Painted J B} (F : Fans J B P) :=
  (J.E \ reserve F).filter fun e => ∃ x ∈ active J B.Z P.col, x ∈ e

structure RibbonOK {J : Scene V t} {B : Smooth J} {P : Painted J B} (F : Fans J B P) (p : Ribbon V) : Prop where
  nonempty : p.run ≠ []
  simple : p.word.Nodup
  activeAnc : ∀ x ∈ p.anchors, x ∈ active J B.Z P.col
  sub : p.edges ⊆ mainEdges F
  reg : ∀ g, p.flag = some g → ∀ v ∈ p.word, v ∉ B.Z ∧ P.col v ≠ Mcol g ∧ P.col v ≠ Ycol g
  exc : p.flag = none → (∀ a ∈ p.run, a.1 ∈ B.Z) ∧ ∀ x ∈ p.anchors, J.cell x = J.cell p.start

structure Rough {J : Scene V t} {B : Smooth J} {P : Painted J B} (F : Fans J B P) where
  rs : List (Ribbon V)
  singles : Finset (Sym2 V)
  good : ∀ p ∈ rs, RibbonOK F p
  disj : (rs.map Ribbon.edges).Pairwise Disjoint
  spare : Disjoint singles (used (rs.map Ribbon.edges))
  allEdges : singles ∪ used (rs.map Ribbon.edges) = mainEdges F
  npath : rs.length ≤ 20*J.U.card
  nsing : singles.card ≤ 100*J.U.card

noncomputable def regularTrips (rs : List (Ribbon V)) : Finset (Tri V) :=
  ((rs.filter (fun p => p.flag.isSome)).flatMap Ribbon.trips).toFinset

noncomputable def hopKeys (J : Scene V t) (H : Finset V) (a : Tri V) (y : V) : Finset (Key V) :=
  ({(J.cell a.1,J.node H y), (J.cell a.2.2,J.node H y)} : Finset (Key V)).filter (fun k => k.2 ≠ .inl k.1)

structure Hubs {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P} (D : Rough F) where
  via : Tri V → V
  bad : Finset (Tri V)
  few : bad.card ≤ t^500
  valid : ∀ a ∈ regularTrips D.rs, via a ∈ nb J.E J.core a.2.1
  demand : ∀ k ∈ J.keys B.H, (10^8 : ℝ) * (((regularTrips D.rs \ bad).filter
    (fun a => k ∈ hopKeys J B.H a (via a))).card : ℝ) ≤ J.W B.Z B.H k

/-- An undirected edge of the node network has a key, used in either direction. -/
def Touch (k : Key V) (a b : Node V) : Prop :=
  (a = .inl k.1 ∧ b = k.2) ∨ (b = .inl k.1 ∧ a = k.2)
def keyGraph (f : Finset (Key V)) : SimpleGraph (Node V) where
  Adj a b := a ≠ b ∧ ∃ k ∈ f, Touch k a b
  symm := ⟨fun _ _ ⟨h,k,hk,h'⟩ => ⟨h.symm,k,hk,h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

structure Ready {J : Scene V t} {B : Smooth J} {P : Painted J B} (F : Fans J B P) where
  rs : List (Ribbon V)
  singles : Finset (Sym2 V)
  keep : Finset V
  good : ∀ p ∈ rs, RibbonOK F p
  disj : (rs.map Ribbon.edges).Pairwise Disjoint
  spare : Disjoint singles (used (rs.map Ribbon.edges))
  sub : singles ⊆ mainEdges F
  safe : keep ⊆ J.S ∩ active J B.Z P.col
  rich : J.U.card ≤ 10^15 * keep.card
  cov : ∀ x ∈ keep, ∀ y, s(x,y) ∈ mainEdges F → s(x,y) ∈ singles ∪ used (rs.map Ribbon.edges)
  npath : rs.length ≤ 100*J.U.card
  nsing : singles.card ≤ 1000*J.U.card
  ends : ∀ x, ((rs.map Ribbon.start ++ rs.map Ribbon.stop).count x) ≤ cap184
  mentions : Ribbon V → Finset (Key V)
  known : ∀ p ∈ rs, mentions p ⊆ J.keys B.H
  localOnly : ∀ p ∈ rs, p.flag = none → mentions p = ∅
  conn : ∀ p ∈ rs, (keyGraph (mentions p)).Reachable (.inl (J.cell p.start)) (.inl (J.cell p.stop))
  load : ∀ k ∈ J.keys B.H, (10^8 : ℝ)*((rs.filter (fun p => k ∈ mentions p)).length : ℝ) ≤ J.W B.Z B.H k

structure Returns {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P} (D : Ready F) where
  path : Fin D.rs.length → List V
  src : ∀ i, (path i).head? = some (D.rs.get i).start
  dst : ∀ i, (path i).getLast? = some (D.rs.get i).stop
  simple : ∀ i, (path i).Nodup
  inter : ∀ i, ∀ x ∈ path i, x ∈ (D.rs.get i).word → x = (D.rs.get i).start ∨ x = (D.rs.get i).stop
  sub : ∀ i, edgeListSet (path i) ⊆ J.E
  skip : ∀ i, Disjoint (edgeListSet (path i)) (mainEdges F)
  disj : Pairwise fun i j => Disjoint (edgeListSet (path i)) (edgeListSet (path j))
end EG184
