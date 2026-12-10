import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic

/-! # Edge subdivision with two apices

Subdivide every row-column edge into a path with `k` interior vertices, and
connect each old vertex to the apex indexed by its original side of the bipartition.
-/

namespace Erdos571.Step

open SimpleGraph Function

variable {X Y : Type*} {R : X → Y → Prop} {k : ℕ}

abbrev Edge {X Y : Type*} (R : X → Y → Prop) := {p : X × Y // R p.1 p.2}

abbrev Vertex {X Y : Type*} (R : X → Y → Prop) (k : ℕ) := (X ⊕ Y) ⊕ (Bool ⊕ (Edge R × Fin k))

abbrev old (v : X ⊕ Y) : Vertex R k := .inl v
abbrev apex (b : Bool) : Vertex R k := .inr (.inl b)
abbrev middle (e : Edge R) (i : Fin k) : Vertex R k := .inr (.inr (e, i))

def node (e : Edge R) : Fin (k+2) → Vertex R k :=
  Fin.cases (old (.inl e.val.1)) (Fin.lastCases (old (.inr e.val.2)) (middle e))

@[simp] lemma node_zero (e : Edge R) : node e 0 = (old (.inl e.val.1) : Vertex R k) := rfl

@[simp] lemma node_mid (e : Edge R) (i : Fin k) : node e i.castSucc.succ = middle e i := by
  simp [node]

@[simp] lemma node_last (e : Edge R) : node e (Fin.last (k+1)) = (old (.inr e.val.2) : Vertex R k) := by
  rw [← Fin.succ_last, node, Fin.cases_succ, Fin.lastCases_last]

lemma node_injective (e : Edge R) : Injective (@node _ _ R k e) := by
  intro i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp
    | succ j => cases j using Fin.lastCases <;> simp [old, middle]
  | succ i =>
    cases i using Fin.lastCases <;>
      cases j using Fin.cases with
      | zero => simp [old, middle]
      | succ j => cases j using Fin.lastCases <;> simp [old, middle]

/-- The graph whose edges are the consecutive positions in each subdivided path and
one old-side-appropriate apex edge per old vertex. -/
def graph (R : X → Y → Prop) (k : ℕ) : SimpleGraph (Vertex R k) :=
  SimpleGraph.fromRel fun v w ↦
    (∃ (e : Edge R) (i : Fin (k+1)), v = node e i.castSucc ∧ w = node e i.succ) ∨
    (∃ x : X ⊕ Y, v = old x ∧ w = apex x.isLeft)

lemma adj_node (e : Edge R) (i : Fin (k+1)) : (graph R k).Adj (node e i.castSucc) (node e i.succ) := by
  apply And.intro _ (Or.inl (Or.inl ⟨e, i, rfl, rfl⟩))
  exact (node_injective e).ne (Fin.castSucc_lt_succ.ne)

lemma adj_old_apex (v : X ⊕ Y) : (graph R k).Adj (old v) (apex v.isLeft) := by
  exact ⟨by simp [old, apex], Or.inl (Or.inr ⟨v,rfl,rfl⟩)⟩

lemma adj_apex_old (v : X ⊕ Y) : (graph R k).Adj (apex v.isLeft) (old v) :=
  (adj_old_apex v).symm

variable {V : Type*}

/-- Same subtype as `Erdos571.Apex.Path` with the import kept independent. -/
abbrev Track (G : SimpleGraph V) (s : ℕ) (a b : V) := {p : Fin (s+1) → V //
  p 0 = a ∧ p (Fin.last s) = b ∧ ∀ i : Fin s, G.Adj (p i.castSucc) (p i.succ)}

/-- A system of paths with globally fresh, distinct interior slots embeds the graph. -/
theorem contained_of_routes {G : SimpleGraph V} (t : ((X ⊕ Y) ⊕ Bool) ↪ V)
    (p : ∀ e : Edge R, Track G (k+1) (t (.inl (.inl e.val.1))) (t (.inl (.inr e.val.2))))
    (hA : ∀ w : X ⊕ Y, G.Adj (t (.inr w.isLeft)) (t (.inl w)))
    (hI : Injective (fun a : Edge R × Fin k ↦ (p a.1).1 a.2.castSucc.succ))
    (hF : ∀ e (i : Fin k) w, (p e).1 i.castSucc.succ ≠ t w) : graph R k ⊑ G := by
  let f : Vertex R k → V := Sum.elim (fun w ↦ t (.inl w))
    (Sum.elim (fun b ↦ t (.inr b)) (fun q ↦ (p q.1).1 q.2.castSucc.succ))
  have hfi : Injective f := by
    intro v w
    rcases v with v | b | ⟨e,i⟩ <;> rcases w with w | c | ⟨e',i'⟩
    · intro h; exact congrArg Sum.inl (Sum.inl.inj (t.injective h))
    · intro h; have := t.injective h; cases this
    · intro h; exact (hF e' i' (.inl v) h.symm).elim
    · intro h; have := t.injective h; cases this
    · intro h; exact congrArg (fun b ↦ apex (R:=R) (k:=k) b) (Sum.inr.inj (t.injective h))
    · intro h; exact (hF e' i' (.inr b) h.symm).elim
    · intro h; exact (hF e i (.inl w) h).elim
    · intro h; exact (hF e i (.inr c) h).elim
    · intro h; exact congrArg (fun q : Edge R × Fin k ↦ middle q.1 q.2) (hI h)
  have hn (e : Edge R) (i : Fin (k+2)) : f (node e i) = (p e).1 i := by
    cases i using Fin.cases with
    | zero => exact (p e).2.1.symm
    | succ i =>
      cases i using Fin.lastCases with
      | last => simpa only [Fin.succ_last, node_last, f, old, Sum.elim_inl] using (p e).2.2.1.symm
      | cast i => simp [f]
  refine ⟨⟨⟨f, ?_⟩, hfi⟩⟩
  rintro u v huv
  rcases huv.2 with ((⟨e,i,rfl,rfl⟩ | ⟨w,rfl,rfl⟩) | (⟨e,i,rfl,rfl⟩ | ⟨w,rfl,rfl⟩))
  · simpa only [hn] using! (p e).2.2.2 i
  · exact (hA w).symm
  · simpa only [hn] using! ((p e).2.2.2 i).symm
  · exact hA w

end Erdos571.Step
