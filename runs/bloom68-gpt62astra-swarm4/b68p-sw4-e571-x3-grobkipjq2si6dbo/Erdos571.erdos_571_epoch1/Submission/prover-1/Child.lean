import Submission.Templates

/-!
# The child of a bipartite graph presentation

Each old edge becomes a path of length `h+1`, with additional short edges from the two hubs
according to the old vertex class. `rawL`, `rawR` follow these paths in their natural order;
`child` reorders the endpoints when necessary to put the false class first.
-/

namespace Erdos571.Template.Model
open SimpleGraph Function

variable {V E : Type} (F : Model V E)

/-- First endpoint in the natural (hub-to-branch, or old left-to-right) order. -/
def rawL (h : ℕ) : ChildE V E h → ChildV V E h
  | .inl v => .inl (F.side v)
  | .inr (e, i) => F.point h e i.castSucc

/-- Second endpoint in the natural order. -/
def rawR (h : ℕ) : ChildE V E h → ChildV V E h
  | .inl v => .inr (.inl v)
  | .inr (e, i) => F.point h e i.succ

/-- Height is the path coordinate on each old edge; each hub lies one level above its class. -/
private def height (h : ℕ) : ChildV V E h → ℕ
  | .inl b => (if b then h + 1 else 0) + 1
  | .inr (.inl v) => if F.side v then h + 1 else 0
  | .inr (.inr (_, i)) => i.val + 1

private theorem height_point (h : ℕ) (e : E) (i : Fin (h+2)) :
    F.height h (F.point h e i) = i.val := by
  unfold point
  split_ifs with h₀ hₖ
  · simp [height, F.side_left, h₀]
  · simp [height, F.side_right, hₖ]
  · change i.val - 1 + 1 = i.val
    omega

private theorem point_ne_hub (h : ℕ) (e : E) (i : Fin (h+2)) (b : Bool) :
    F.point h e i ≠ .inl b := by
  unfold point
  split_ifs <;> simp

private theorem edge_of_internal {h : ℕ} {e f : E} (i : Fin (h+2))
    (h₀ : i.val ≠ 0) (hₖ : i.val ≠ h+1) (he : F.point h e i = F.point h f i) : e = f := by
  simpa [point, h₀, hₖ] using he

/-- A segment with known index recovers its edge, from an internal vertex label if available,
otherwise from the two branch vertices using simplicity of the original presentation. -/
private theorem edge_of_segment {h : ℕ} {e f : E} (i : Fin (h+1))
    (hl : F.point h e i.castSucc = F.point h f i.castSucc)
    (hr : F.point h e i.succ = F.point h f i.succ) : e = f := by
  by_cases h₀ : i.val = 0
  · by_cases hₖ : i.succ.val = h+1
    · apply F.simple
      apply Prod.ext
      · simpa [point, h₀] using hl
      · have hi : i.val = h := by simpa using hₖ
        simpa [point, hi] using hr
    · exact F.edge_of_internal i.succ (Nat.succ_ne_zero _) hₖ hr
  · exact F.edge_of_internal i.castSucc h₀ (Nat.ne_of_lt i.isLt) hl

private theorem raw_inj (h : ℕ) {z w : ChildE V E h}
    (hl : F.rawL h z = F.rawL h w) (hr : F.rawR h z = F.rawR h w) : z = w := by
  rcases z with v | ⟨e,i⟩ <;> rcases w with u | ⟨f,j⟩
  · simpa [rawR] using hr
  · exact ((F.point_ne_hub h f j.castSucc _) hl.symm).elim
  · exact ((F.point_ne_hub h e i.castSucc _) hl).elim
  · have hij := congrArg (F.height h) hl
    simp only [rawL, height_point, Fin.val_castSucc] at hij
    obtain rfl := Fin.ext hij
    obtain rfl := F.edge_of_segment i hl hr
    rfl

private theorem raw_no_flip (h : ℕ) {z w : ChildE V E h}
    (hl : F.rawL h z = F.rawR h w) (hr : F.rawR h z = F.rawL h w) : False := by
  rcases z with v | ⟨e,i⟩ <;> rcases w with u | ⟨f,j⟩
  · cases hl
  · exact (F.point_ne_hub h f j.succ _) hl.symm
  · exact (F.point_ne_hub h e i.succ _) hr
  · have hi := congrArg (F.height h) hl
    have hj := congrArg (F.height h) hr
    simp only [rawL, rawR, height_point, Fin.val_castSucc, Fin.val_succ] at hi hj
    omega

private def alternate : ℕ → Bool
  | 0 => false
  | n+1 => !(alternate n)

private def color (h : ℕ) (u : ChildV V E h) : Bool := alternate (F.height h u)

private theorem color_rawR (h : ℕ) (z : ChildE V E h) :
    F.color h (F.rawR h z) = !(F.color h (F.rawL h z)) := by
  rcases z with v | ⟨e,i⟩
  · simp [rawL, rawR, color, height, alternate]
  · simp only [rawL, rawR, color, height_point, Fin.val_succ, Fin.val_castSucc, alternate]

private def ordered (h : ℕ) (z : ChildE V E h) : ChildV V E h × ChildV V E h :=
  if F.color h (F.rawL h z) then (F.rawR h z, F.rawL h z) else (F.rawL h z, F.rawR h z)

private theorem ordered_inj (h : ℕ) : Injective (F.ordered h) := by
  intro z w heq
  cases hz : F.color h (F.rawL h z) <;> cases hw : F.color h (F.rawL h w) <;>
    simp [ordered, hz, hw] at heq
  · exact F.raw_inj h heq.1 heq.2
  · exact (F.raw_no_flip h heq.1 heq.2).elim
  · exact (F.raw_no_flip h heq.2 heq.1).elim
  · exact F.raw_inj h heq.2 heq.1

/-- Replace every old edge by a path of length `h+1` and attach the two hubs. -/
def child (h : ℕ) : Model (ChildV V E h) (ChildE V E h) where
  left z := (F.ordered h z).1
  right z := (F.ordered h z).2
  side := F.color h
  side_left z := by
    cases hz : F.color h (F.rawL h z) <;> simp [ordered, hz, color_rawR]
  side_right z := by
    cases hz : F.color h (F.rawL h z) <;> simp [ordered, hz, color_rawR]
  simple := F.ordered_inj h

/-- Ordering the endpoints for the coloring does not change the underlying edge. -/
theorem child_lr (h : ℕ) (z : ChildE V E h) :
    ((F.child h).left z = F.rawL h z ∧ (F.child h).right z = F.rawR h z) ∨
    ((F.child h).left z = F.rawR h z ∧ (F.child h).right z = F.rawL h z) := by
  cases hz : F.color h (F.rawL h z) <;> simp [child, ordered, hz]

/-- An invariant along raw edges propagates from the false hub across its branches, along any
old path to the true hub, and thence to *all* branches and path interiors. Only a single old
edge is needed: the original model can have arbitrary isolated vertices. -/
private theorem propagate [Nonempty E] (h : ℕ) (P : ChildV V E h → Prop)
    (edge : ∀ z, P (F.rawL h z) ↔ P (F.rawR h z)) (u : ChildV V E h) :
    P (.inl false) ↔ P u := by
  have short (v : V) : P (.inl (F.side v)) ↔ P (.inr (.inl v)) := edge (.inl v)
  have path (e : E) (i : Fin (h+2)) : P (.inr (.inl (F.left e))) ↔ P (F.point h e i) := by
    induction i using Fin.induction with
    | zero => simp [point]
    | succ j ih => exact ih.trans (edge (.inr (e, j)))
  have hubs (b : Bool) : P (.inl false) ↔ P (.inl b) := by
    cases b with
    | false => rfl
    | true =>
      obtain ⟨e⟩ := ‹Nonempty E›
      have l := short (F.left e)
      have r := short (F.right e)
      rw [F.side_left] at l
      rw [F.side_right] at r
      refine (l.trans ?_).trans r.symm
      simpa [point] using path e (Fin.last (h+1))
  have branch (v : V) := (hubs (F.side v)).trans (short v)
  rcases u with b | (v | ⟨e,j⟩)
  · exact hubs b
  · exact branch v
  · have hj : j.val ≠ h := Nat.ne_of_lt j.isLt
    simpa [point, hj] using (branch (F.left e)).trans (path e ⟨j.val+1, by omega⟩)

/-- Regardless of connectivity of the original graph, the child's coloring is unique up to a
swap whenever at least one old path links the two branch classes. -/
theorem child_rigid [Nonempty E] (h : ℕ) : (F.child h).Rigid := by
  intro c hc
  let P (u : ChildV V E h) : Prop := c u = (F.child h).side u
  have lr (z : ChildE V E h) : P ((F.child h).left z) ↔ P ((F.child h).right z) := by
    dsimp only [P]
    rw [(F.child h).side_left, (F.child h).side_right, Bool.eq_not_of_ne (hc z)]
    simp
  have edge (z : ChildE V E h) : P (F.rawL h z) ↔ P (F.rawR h z) := by
    rcases F.child_lr h z with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simpa only [hl, hr] using lr z
    · simpa only [hl, hr] using (lr z).symm
  by_cases hub : P (.inl false)
  · exact Or.inl fun u => (F.propagate h P edge u).mp hub
  · exact Or.inr fun u => Bool.eq_not_of_ne fun hu => hub ((F.propagate h P edge u).mpr hu)

variable {F}

/-- The injective vertex map in a bundle realizes a (not necessarily induced) copy of the child. -/
theorem Bundle.contained {W : Type} {G : SimpleGraph W} {h : ℕ} (B : F.Bundle G h) :
    (F.child h).graph ⊑ G := by
  have raw (z : ChildE V E h) : G.Adj (B.vertex (F.rawL h z)) (B.vertex (F.rawR h z)) := by
    rcases z with v | ⟨e,i⟩
    · exact B.short v
    · exact B.long e i
  have adj (z : ChildE V E h) :
      G.Adj (B.vertex ((F.child h).left z)) (B.vertex ((F.child h).right z)) := by
    rcases F.child_lr h z with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr]
    · exact raw z
    · exact (raw z).symm
  refine ⟨⟨⟨B.vertex, ?_⟩, B.vertex.injective⟩⟩
  intro u v huv
  rcases huv.2 with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
  · exact adj z
  · exact (adj z).symm

end Erdos571.Template.Model
