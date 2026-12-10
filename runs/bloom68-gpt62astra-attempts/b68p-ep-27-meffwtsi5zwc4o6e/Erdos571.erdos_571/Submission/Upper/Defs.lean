import FormalConjecturesUtil
namespace TuranLift
open SimpleGraph Finset Fintype Function

structure Pattern (W E : Type) where
  lo : E → W
  hi : E → W
  side : W → Bool

def Pattern.graph {W E : Type} (P : Pattern W E) : SimpleGraph W :=
  fromEdgeSet (Set.range fun e => s(P.lo e,P.hi e))

def Pattern.Simple {W E : Type} (P : Pattern W E) := Injective fun e => s(P.lo e,P.hi e)
def Pattern.Proper {W E : Type} (P : Pattern W E) := ∀ e, P.side (P.lo e) ≠ P.side (P.hi e)
def Pattern.Rigid {W E : Type} (P : Pattern W E) := ∀ c : W → Bool,
  (∀ e, c (P.lo e) ≠ c (P.hi e)) → ∃ f : Bool ≃ Bool, ∀ w, c w = f (P.side w)

abbrev EV (W E : Type) (h : ℕ) := Bool ⊕ W ⊕ (E × Fin h)
def chain {V : Type} {h : ℕ} (x z : V) (y : Fin h → V) : Fin (h+2) → V := Fin.cons x (Fin.snoc y z)
def Pattern.strand {W E : Type} (P : Pattern W E) (h : ℕ) (e : E) : Fin (h+2) → EV W E h :=
  chain (.inr (.inl (P.lo e))) (.inr (.inl (P.hi e))) (fun i => .inr (.inr (e,i)))
/-- `h` interior vertices, so each old edge has length `k=h+1`. -/
def Pattern.expanded {W E : Type} (P : Pattern W E) (h : ℕ) : SimpleGraph (EV W E h) :=
  fromEdgeSet (Set.range (fun w : W => s(Sum.inl (P.side w), Sum.inr (.inl w))) ∪
    Set.range fun p : E × Fin (h+1) => s(P.strand h p.1 p.2.castSucc,P.strand h p.1 p.2.succ))

def Upper {W : Type} (H : SimpleGraph W) (β : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], H.Free G →
    (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ)^(1+β)

def RegUpper {W : Type} (H : SimpleGraph W) (γ : ℝ) : Prop := ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    0 < d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → H.Free G → (d:ℝ) ≤ C * (Fintype.card V : ℝ)^γ

def WalkOK {V : Type} (G : SimpleGraph V) {k : ℕ} (p : Fin (k+1) → V) :=
  ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)
noncomputable def walks {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (x y : V) : Finset (Fin (k+1) → V) := by
  classical exact univ.filter (fun p => WalkOK G p ∧ p 0=x ∧ p (Fin.last k)=y)
noncomputable def mom {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  ∑ x : V, ∑ y : V, (walks G k x y).card^2

def Clean {V : Type} {k : ℕ} (p q : Fin (k+1) → V) :=
  Injective p ∧ Injective q ∧ ∀ i j, p i = q j → i=j ∧ (i=0 ∨ i=Fin.last k)
noncomputable def bad {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical exact ∑ x : V, ∑ y : V, (((walks G k x y) ×ˢ (walks G k x y)).filter (fun pq => ¬Clean pq.1 pq.2)).card

def SmallMom {V : Type} [Fintype V] (G : SimpleGraph V) (k B D : ℕ) :=
  ∀ j ≤ k, mom G j ≤ B * Fintype.card V * D^j

/-- Good long paths: simple and with every short window bounded (even allowing walks). -/
def GoodPath {V : Type} [Fintype V] (G : SimpleGraph V) (k M : ℕ) (p : Fin (k+3) → V) : Prop :=
  WalkOK G p ∧ Injective p ∧ ∀ i j : Fin (k+3), i ≤ j → j.val-i.val ≤ k →
    (walks G (j.val-i.val) (p i) (p j)).card ≤ M
noncomputable def goodPaths {V : Type} [Fintype V] (G : SimpleGraph V) (k M : ℕ) : Finset (Fin (k+3) → V) := by
  classical exact univ.filter (GoodPath G k M)

end TuranLift
