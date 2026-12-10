import Mathlib

/-! Edge-indexed bipartite patterns and the two-pole path replacement. -/

open SimpleGraph Function
namespace Erdos571.TwoPin

structure Pattern (U E : Type*) where
  left : E → U
  right : E → U
  side : U → Fin 2
  side_left : ∀ e, side (left e) = 0
  side_right : ∀ e, side (right e) = 1
  edge_inj : Function.Injective (fun e => (left e, right e))

variable {U E V : Type*}

def Pattern.graph (p : Pattern U E) : SimpleGraph U :=
  SimpleGraph.fromRel fun a b => ∃ e, a = p.left e ∧ b = p.right e

lemma Pattern.distinct (p : Pattern U E) (e : E) : p.left e ≠ p.right e := by
  intro h
  have := congrArg p.side h
  simp [p.side_left, p.side_right] at this

@[simp] lemma Pattern.graph_adj (p : Pattern U E) (a b : U) :
    p.graph.Adj a b ↔ (∃ e, a = p.left e ∧ b = p.right e) ∨
      (∃ e, b = p.left e ∧ a = p.right e) := by
  rw [graph, fromRel_adj]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    rcases h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    exacts [p.distinct e, (p.distinct e).symm]

abbrev Node (U E : Type*) (s : ℕ) := Fin 2 ⊕ (U ⊕ (E × Fin s))
abbrev pinNode {s : ℕ} (i : Fin 2) : Node U E s := Sum.inl i
abbrev oldNode {s : ℕ} (u : U) : Node U E s := Sum.inr (.inl u)
abbrev midNode {s : ℕ} (e : E) (i : Fin s) : Node U E s := Sum.inr (.inr (e, i))

def Pattern.point (p : Pattern U E) (s : ℕ) (e : E) : Fin (s+2) → Node U E s :=
  Fin.cons (oldNode (p.left e)) (Fin.snoc (midNode e) (oldNode (p.right e)))

@[simp] lemma Pattern.point_zero (p : Pattern U E) (s : ℕ) (e : E) :
    p.point s e 0 = oldNode (p.left e) := by simp [point]
@[simp] lemma Pattern.point_last (p : Pattern U E) (s : ℕ) (e : E) :
    p.point s e (Fin.last (s+1)) = oldNode (p.right e) := by simp [point]
@[simp] lemma Pattern.point_mid (p : Pattern U E) {s : ℕ} (e : E) (i : Fin s) :
    p.point s e i.castSucc.succ = midNode e i := by simp [point]

/-- The length `s+1` path substitution, with one new pole per old side. -/
def Pattern.pinned (p : Pattern U E) (s : ℕ) : SimpleGraph (Node U E s) :=
  SimpleGraph.fromRel fun a b =>
    (∃ x, a = pinNode (p.side x) ∧ b = oldNode x) ∨
      ∃ e, ∃ i : Fin (s+1), a = p.point s e i.castSucc ∧ b = p.point s e i.succ

/-- To exhibit a pinned copy, assign distinct labels and check its generating edges. -/
lemma Pattern.pinned_contained (p : Pattern U E) {s : ℕ} {G : SimpleGraph V}
    (f : Node U E s → V) (hinj : Injective f)
    (hpin : ∀ x, G.Adj (f (pinNode (p.side x))) (f (oldNode x)))
    (hlink : ∀ e, ∀ i : Fin (s+1), G.Adj (f (p.point s e i.castSucc)) (f (p.point s e i.succ))) :
    p.pinned s ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  rintro a b hab
  rw [pinned, fromRel_adj] at hab
  rcases hab.2 with (⟨x,rfl,rfl⟩ | ⟨e,i,rfl,rfl⟩) | (⟨x,rfl,rfl⟩ | ⟨e,i,rfl,rfl⟩)
  exacts [hpin x, hlink e i, (hpin x).symm, (hlink e i).symm]

def biclique (h : ℕ) : Pattern (Fin h ⊕ Fin h) (Fin h × Fin h) where
  left e := .inl e.1
  right e := .inr e.2
  side := Sum.elim (fun _ => 0) (fun _ => 1)
  side_left _ := rfl
  side_right _ := rfl
  edge_inj := by intro e f h; simpa [Prod.ext_iff] using h

end Erdos571.TwoPin
