import Submission.EG.Basic

/-! # Track and cut certificates on a binary coordinate grid -/
namespace EG184
open SimpleGraph
open scoped Classical
variable {V : Type*}

/-- The tail list can be empty (a placeholder at `src`). -/
structure Track (V : Type*) where
  src : V
  rest : List V
  deriving DecidableEq

def Track.vs (t : Track V) := t.src :: t.rest
def Track.dst (t : Track V) := t.rest.getLastD t.src
def Track.arcs (t : Track V) : List (V × V) := t.vs.zip t.rest

def Track.Nice (x : V → ℕ) (t : Track V) : Prop :=
  t.vs.Nodup ∧ ∃ c : V → Fin 4, ∀ i, ((t.vs.filter (fun v => c v == i)).map x).Pairwise (· < ·)

noncomputable def arcsOf (F : Multiset (Track V)) : Multiset (V × V) :=
  F.bind fun t => (t.arcs : Multiset (V × V))

def cell (x : V → ℕ) (l : ℕ) (v : V) := x v / 2^l

def leftAt (x : V → ℕ) (l : ℕ) (v : V) : Prop := cell x l v % 2 = 0

def Across (x : V → ℕ) (l : ℕ) (v w : V) : Prop :=
  cell x (l+1) v = cell x (l+1) w ∧ cell x l v ≠ cell x l w

/-- Positive forward length in the local circle between distinct grid points. -/
def circ (x : V → ℕ) (l : ℕ) (v w : V) : ℕ :=
  (x w % 2^l + 2^l - x v % 2^l) % 2^l

/-- s is deficient if fewer than four comparison points have been encountered
    in the first s forward (or backward) grid slots. -/
noncomputable def radius [Fintype V] (x : V → ℕ) (l : ℕ) (v : V) (cmp : Finset V) (back : Bool) : ℕ :=
  ((Finset.range (2^l)).filter (fun s =>
    (cmp.filter fun w => cell x l w = cell x l v ∧
      (if back then circ x l w v else circ x l v w) ≤ s).card < 4)).card

noncomputable def bill [Fintype V] (G : SimpleGraph V) (x : V → ℕ) (l : ℕ) (v : V) : ℝ :=
  ∑ u : V, if G.Adj u v ∧ Across x l u v then
      (max (radius x l v ((G.neighborFinset u).erase v) false)
        (radius x l v ((G.neighborFinset u).erase v) true) : ℝ) / (2:ℝ)^l else 0

/-- The local output consists of single bridges and nice paths in the other direction. -/
structure CutOutput (V : Type*) where
  bridges : Multiset (V × V)
  runs : Multiset (Track V)

def startN [DecidableEq V] (F : Multiset (Track V)) (v : V) := (F.map Track.src).count v
def endN [DecidableEq V] (F : Multiset (Track V)) (v : V) := (F.map Track.dst).count v

def bStart [DecidableEq V] (C : CutOutput V) (v : V) := (C.bridges.map Prod.fst).count v
def bEnd [DecidableEq V] (C : CutOutput V) (v : V) := (C.bridges.map Prod.snd).count v

def CutOutput.Valid (x : V → ℕ) (l a : ℕ) (C : CutOutput V) : Prop :=
  (∀ e ∈ C.bridges, cell x l e.1 = 2*a ∧ cell x l e.2 = 2*a+1) ∧
  (∀ t ∈ C.runs, t.Nice x ∧ cell x l t.src = 2*a+1 ∧ cell x l t.dst = 2*a ∧
      ∀ v ∈ t.vs, cell x (l+1) v = a)

noncomputable def asset (C : CutOutput V) : Multiset (V × V) := C.bridges + arcsOf C.runs

/-- Cut outputs at each height and block index; only blocks on the finite grid are needed. -/
structure Routing (G : SimpleGraph V) [Fintype V] (K : ℕ) (x : V → ℕ) where
  C : ℕ → ℕ → CutOutput V
  valid : ∀ l < K, ∀ a, (C l a).Valid x l a
  coverage : (((Finset.range K).val.bind fun l =>
    ((Finset.range (2^(K-(l+1)))).val.bind fun a => asset (C l a))).map (fun e => s(e.1,e.2))) = G.edgeFinset.val
  -- The change in end/start stock at each vertex, summed from the leaves.
  endStock : ∀ v j, j ≤ K →
    |∑ l ∈ Finset.range j, ((endN (C l (cell x (l+1) v)).runs v : ℤ) - bStart (C l (cell x (l+1) v)) v)| ≤ 1
  startStock : ∀ v j, j ≤ K →
    |∑ l ∈ Finset.range j, ((startN (C l (cell x (l+1) v)).runs v : ℤ) - bEnd (C l (cell x (l+1) v)) v)| ≤ 1
  balanced : ∀ v, (∑ l ∈ Finset.range K, ((endN (C l (cell x (l+1) v)).runs v : ℤ) - bStart (C l (cell x (l+1) v)) v)) =
    ∑ l ∈ Finset.range K, ((startN (C l (cell x (l+1) v)).runs v : ℤ) - bEnd (C l (cell x (l+1) v)) v)

end EG184
