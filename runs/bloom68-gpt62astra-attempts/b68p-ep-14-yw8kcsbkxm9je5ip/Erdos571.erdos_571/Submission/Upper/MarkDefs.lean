import Submission.Upper.Interval

/-! # Marking all the free hubs of one cut simultaneously

The ledger can be flattened: its certificate includes every unmarked hub as a
named (possibly isolated) boundary position. In a through-flower take *all*
nonconstant hubs of the current gap. The remaining original hub names are
then pinned, either outside the gap by its bin, or inside by this choice.
This makes a single old certificate at each petal sufficient for the join.
-/

namespace Erdos571.Hub.Mark
open Finset SimpleGraph Batch Alg

variable {h k : ℕ} {a : Hubs h → ℕ}

/-- A link is needed as soon as either incident hub has been marked. -/
def hot (M : Finset (Hubs h)) : Link a → Prop
  | .inl e => e.castSucc ∈ M ∨ e.succ ∈ M
  | .inr t => t.1 ∈ M

def home : Root a → Hubs h := Sum.elim id Sigma.fst

/-- The named positions: roots of marked hubs, and *all* still unmarked hubs. -/
def Anchor (M : Finset (Hubs h)) : Role a k → Prop
  | .inl r => home r ∈ M
  | .inr (.inl i) => i ∉ M
  | .inr (.inr _) => False

/-- Positions private to a sheet in the current certificate. -/
def Priv (M : Finset (Hubs h)) : Role a k → Prop
  | .inl _ => False
  | .inr (.inl i) => i ∈ M
  | .inr (.inr (l,_)) => hot M l

def Used (M : Finset (Hubs h)) (v : Role a k) := Anchor M v ∨ Priv M v

/-- Slots that have to be realized directly on petal rows (not by an old private block). -/
def Base (M C : Finset (Hubs h)) (v : Role a k) := Anchor (M ∪ C) v ∨ (Priv (M ∪ C) v ∧ ¬Priv M v)

/-- Edges required so far, in just the forward orientation. -/
def Need (M : Finset (Hubs h)) (x y : Role a k) : Prop :=
  (∃ i ∈ M, x = hub i ∧ y = Hub.short i) ∨
  (∃ l : Link a, hot M l ∧ ∃ j : Fin k, x = atPos l j ∧ y = atPos l (j.val+1))

/-- Original coordinate used for the named slot. Hubs always keep their name. -/
def name (lab : Root a → Role a k) : Role a k → Role a k := Sum.elim lab Sum.inr

/-- Switched names can come only from a link whose endpoints have both
already been marked. A switched terminal always borrows from the right. -/
structure Legal (M : Finset (Hubs h)) (lab : Root a → Role a k) : Prop where
  inj : Function.Injective lab
  shorts : ∀ i, lab (.inl i) = Hub.short i ∨ ∃ (e : Fin h) (j : Fin (k-1)),
    (i = e.castSucc ∨ i = e.succ) ∧ e.castSucc ∈ M ∧ e.succ ∈ M ∧ lab (.inl i) = mid (.inl e) j
  terms : ∀ t : Term a, lab (.inr t) = terminal t ∨ ∃ e : Fin h,
    t.1 = e.castSucc ∧ t.2.val = 0 ∧ e.castSucc ∈ M ∧ e.succ ∈ M ∧ lab (.inr t) = hub e.succ

/-- Clean partial power with the prescribed names. Inactive slots of `draw`
are immaterial. This formulation doesn't change types when new hubs are added. -/
def Cert {V : Type} (G : SimpleGraph V) (M : Finset (Hubs h)) (lab : Root a → Role a k)
    (f : Role a k → V) (t : ℕ) : Prop :=
  ∃ draw : Fin t → Role a k → V,
    (∀ z r, Anchor M r → draw z r = f (name lab r)) ∧
    (∀ z w x y, Used M x → Used M y → draw z x = draw w y → x = y ∧ (Anchor M x ∨ z = w)) ∧
    (∀ z x y, Need M x y → G.Adj (draw z x) (draw z y))

/-- Entire nonconstant hub set of a sunflower through this original drawing. -/
def Petals {V : Type} {G : SimpleGraph V} (B : Interval h) (hk : 2 ≤ k) (C : Finset (Hubs h))
    (O : Finset (Interval.Row a k G)) (f : Interval.Row a k G) (P : ℕ) : Prop :=
  ∃ S ⊆ binAt O (B.rowKey hk) (B.rowKey hk f), f ∈ S ∧ P ≤ S.card ∧
    Sunflower (support (B.roles hk) (fun g : Interval.Row a k G ↦ ⇑g)) S ∧
    (∀ i ∈ B.inside, i ∉ C → Pinned S (fun g ↦ ⇑g) (hub i)) ∧
    ∀ r, (B.shape hk).Private (C.image hub) r → ¬Pinned S (fun g ↦ ⇑g) r

/-- Purely geometric interface of the join. Neither host-graph packings nor
any extremal/count estimates occur in these fields. -/
structure Move (M C : Finset (Hubs h)) (B : Interval h) (hk : 2 ≤ k) (lab : Root a → Role a k) where
  newLab : Root a → Role a k
  legal : Legal (M ∪ C) newLab
  coord : Role a k → Role a k
  inj : Set.InjOn coord {r | Base M C r}
  anchor : ∀ r, Anchor (M ∪ C) r → coord r = name newLab r
  old : ∀ r, Anchor M r → coord r = name lab r
  freeze : ∀ r, Anchor (M ∪ C) r → coord r ∈ B.frozen hk ∨ ∃ i ∈ B.inside, i ∉ C ∧ coord r = hub i
  free : ∀ r, Priv (M ∪ C) r → ¬Priv M r → (B.shape hk).Private (C.image hub) (coord r)
  edges : ∀ x y, Need (M ∪ C) x y → Need M x y ∨
    (Base M C x ∧ Base M C y ∧ (B.graph hk).Adj (coord x) (coord y))

/-- Legal geometric moves for an entire maximal gap in each nonterminal state. -/
def HasMoves (a : Hubs h → ℕ) (hk : 2 ≤ k) : Prop :=
  ∀ (M : Finset (Hubs h)) (lab : Root a → Role a k), Legal M lab → M ≠ univ →
    ∃ B : Interval h, Disjoint M B.inside ∧ ∀ C ⊆ B.inside, C.Nonempty → Nonempty (Move M C B hk lab)

/-- Realization of one move on a flower. Old certificates are required only
individually at the original rows. -/
def Joins (a : Hubs h → ℕ) (hk : 2 ≤ k) : Prop :=
  ∀ (M C : Finset (Hubs h)) (B : Interval h) (lab : Root a → Role a k) (mv : Move M C B hk lab)
    (n : ℕ) (G : SimpleGraph (Fin n)) (O : Finset (Interval.Row a k G)) (f : Interval.Row a k G)
    (P t old : ℕ), TypedOn O (fun g ↦ ⇑g) → Petals B hk C O f P → t ≤ P →
    (2*t+1)*Fintype.card (Role a k) < old → (∀ g ∈ O, Cert G M lab g old) →
    Cert G (M ∪ C) mv.newLab f t

/-- End finite theorem for large families of typed light originals. All
host dependence of a cut is in the one displayed budget. -/
def Wins (a : Hubs h → ℕ) (k t : ℕ) : Prop :=
  ∀ s : ℕ, ∃ c : ℕ, ∀ (n D L : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (O : Finset (Interval.Row a k G)), TypedOn O (fun g ↦ ⇑g) → (∀ g ∈ O, Light (template a k) G k s g) →
    (∀ v, G.degree v ≤ D) → (∀ B : Interval h, n^(1+B.Y a)*D^(Interval.b a k-(k*B.Y a+B.u)) ≤ L) →
    c*L < O.card → cleanPower (template a k) t ⊑ G

end Erdos571.Hub.Mark
