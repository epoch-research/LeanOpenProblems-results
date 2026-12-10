import Submission.E713.FrameCode
/-! Reconstruction programs for the three kinds of exceptional pairs. Each
certificate below checks the incidence, the available distinctness tests,
the recovery of all four base labels and the numbers of charged operations. -/
namespace E713.Frame
open SimpleGraph
namespace Program
private def bases : List R := [0,1,2,3]
private def sides : List R := [7,8,9,10,11,12]
private def nb : R → List R := ![[7,9,11],[7,10,12],[8,9,12],[8,10,11],
  [7,8],[9,10],[11,12],[0,1,4],[2,3,4],[0,2,5],[1,3,5],[0,3,6],[1,2,6],[],[],[]]
def edge9 (i j : R) := (nb i).contains j
def edge6 (i j : R) := edge9 i j && (i.val < 4 || j.val < 4)
def sep (i j : R) : Bool := i != j && (i.val < 7 && j.val < 7 || 7 ≤ i.val && i.val < 13 && 7 ≤ j.val && j.val < 13)
def noEdge (_ _ : R) := false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem link6 : ∀ i j, edge6 i j → Link 6 i j := by decide
theorem link9 : ∀ i j, edge9 i j → Link 9 i j := by decide

theorem distinct {V : Type*} {G : SimpleGraph V} {b : Base V} (lin : Linear G) (H : Ready G b)
    {i j} (hs : sep i j) : label G b i ≠ label G b j := by
  have tab : ∀ i j : R, sep i j → (∃ a c, a ≠ c ∧ i = pt a ∧ j = pt c) ∨
    (∃ l k, l ≠ k ∧ l.val < 6 ∧ k.val < 6 ∧ i = ln l ∧ j = ln k) := by decide
  rcases tab i j hs with ⟨a,c,ne,rfl,rfl⟩|⟨l,k,ne,hl,hk,rfl,rfl⟩
  exacts [(H.point_inj lin).ne ne,H.2 _ _ hl hk ne]

/-- Prescribing two base labels leaves two free choices. -/
def miss (t : Fin 12) : List Move := ((bases.erase (lhs t)).erase (rhs t)).map .any

theorem miss_ok : ∀ t : Fin 12, t.val < 6 →
    Move.check noEdge noEdge [lhs t,rhs t] (miss t) ∧ Move.nf (miss t) = 2 ∧ Move.nn (miss t) = 0 := by decide

/-- Two coincident side labels carry at least three of the four base labels. -/
def dup (i j : Fin 9) : List Move :=
  let three := (bases.filter (fun b => edge6 (ln i) b || edge6 (ln j) b)).take 3
  bases.map fun b => if three.contains b then .near b (if edge6 (ln i) b then ln i else ln j) else .any b

theorem dup_ok : ∀ i j : Fin 9, i.val < 6 → j.val < 6 → i ≠ j →
    Move.check edge6 noEdge [ln i,ln j] (dup i j) ∧ Move.nf (dup i j) = 1 ∧ Move.nn (dup i j) = 3 := by decide

/-- Two opposite sides carry all four base labels. -/
def opposite (t : Fin 12) : List Move := bases.map fun b => .near b (if edge6 (lhs t) b then lhs t else rhs t)

theorem opposite_ok : ∀ t : Fin 12, 6 ≤ t.val → t.val < 9 →
    Move.check edge6 noEdge [lhs t,rhs t] (opposite t) ∧ Move.nf (opposite t) = 0 ∧ Move.nn (opposite t) = 4 := by decide

private def through (x : R) := sides.filter (edge9 x)
private def pick (s : List R) (f : R → Bool) := (s.find? f).getD 0
private def mixed (a x : R) : List Move :=
  let l := pick (through x) (edge9 a)
  let k := pick (through x) (fun r => r != l)
  let b := pick bases (fun b => b != a && edge6 l b)
  let c := pick bases (edge6 k)
  let d := pick bases (fun d => d != c && edge6 k d)
  [.cross l a x, .near b l, .any c, .cross k c x, .near d k]

/-- For two diagonal labels the four lines of the two pencils recover every
corner by intersection. For a base/diagonal pair, use one free corner. -/
def points (i j : Fin 7) : List Move :=
  let x := pt i; let y := pt j
  if i.val < 4 then
    if j.val < 4 then ((bases.erase x).erase y).map .any else mixed x y
  else if j.val < 4 then mixed y x else
    ((through x).map fun l => .near l x) ++ ((through y).map fun l => .near l y) ++
      (bases.map fun a => .cross a (pick (through x) (edge6 a)) (pick (through y) (edge6 a)))

theorem points_ok : ∀ i j : Fin 7, i ≠ j → let s := points i j
    Move.check edge9 sep [pt i,pt j] s ∧ ((Move.nf s = 2 ∧ Move.nn s = 0) ∨
      (Move.nf s = 1 ∧ Move.nn s = 2) ∨ (Move.nf s = 0 ∧ Move.nn s = 4)) := by decide
end Program
end E713.Frame
