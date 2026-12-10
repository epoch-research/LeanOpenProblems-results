import Submission.FrameCopyLift

/-! # Extremal consequences of lifting a branch copy

For a preconnected net, any copy in a frame's branch graph respects colors
up to a single global swap. For a full frame we can instead put each color
on its prescribed side, so no connectedness hypothesis is needed.
-/
namespace E571.Net
open SimpleGraph FrameCopy

private theorem mismatch_step : ∀ {a b c d : Bool},
    a ≠ b → c ≠ d → (a != c) = (b != d) := by decide

/-- Both colorings alternate on every edge, so their disagreement is constant
along walks. In the empty net either choice of orientation works. -/
private theorem exists_switch {V E X D : Type} {N : Net V E} {M : Net X D}
    (hconn : N.graph.Preconnected) (f : Copy N.graph M.graph) :
    ∃ sw, ∀ v, M.col (f v) = switch sw (N.col v) := by
  let flag (v : V) := N.col v != M.col (f v)
  have same_adj {x y : V} (h : N.graph.Adj x y) : flag x = flag y :=
    mismatch_step (N.different h) (M.different (f.toHom.map_adj h))
  have same_walk {x y : V} (p : N.graph.Walk x y) : flag x = flag y := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (same_adj h).trans ih
  by_cases hn : Nonempty V
  · obtain ⟨v⟩ := hn
    refine ⟨flag v, fun x => ?_⟩
    obtain ⟨p⟩ := hconn v x
    rw [same_walk p]
    dsimp only [flag]
    cases N.col x <;> cases M.col (f x) <;> rfl
  · exact ⟨false, fun x => (hn ⟨x⟩).elim⟩

theorem frame_le {V E W : Type} [Fintype V] (N : Net V E) (hconn : N.graph.Preconnected)
    {G : SimpleGraph W} {l : ℕ} (F : Frame G (l+1)) (hf : (N.span l).Free G) :
    F.edges.card ≤ extremalNumber (F.left.card + F.right.card) N.graph := by
  classical
  have hfree : N.graph.Free (branchNet F).graph := by
    rintro ⟨f⟩
    obtain ⟨sw, hs⟩ := exists_switch hconn f
    exact hf (liftCopy f sw hs).isContained
  simpa only [edge_count, Branch, Fintype.card_sum, Fintype.card_coe] using
    card_edgeFinset_le_extremalNumber hfree

theorem not_full {V E W : Type} [Fintype V] (N : Net V E) {G : SimpleGraph W} {l : ℕ}
    (hf : (N.span l).Free G) : ¬Full G (l+1) (Fintype.card V + 1) := by
  classical
  rintro ⟨F, hL, hR, hedges⟩
  have pick (s : Finset W) (hs : Fintype.card V + 1 ≤ s.card) : Nonempty (V ↪ ↥s) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe]; omega)
  obtain ⟨fl⟩ := pick F.left hL
  obtain ⟨fr⟩ := pick F.right hR
  -- Restrict the two injections to their respective color classes.
  let place (v : V) : Branch F := if N.col v then .inr (fr v) else .inl (fl v)
  have hinj : Function.Injective place := by
    intro u v h
    cases hu : N.col u <;> cases hv : N.col v <;> simp [place, hu, hv] at h <;> exact h
  have hcol (v : V) : (branchNet F).col (place v) = switch false (N.col v) := by
    cases hv : N.col v <;> simp [place, branchNet, switch, hv]
  have onEdge (e : E) : (branchNet F).graph.Adj (place (N.src e)) (place (N.dst e)) := by
    let d : ↥F.edges := ⟨((fl (N.src e)).val, (fr (N.dst e)).val), by
      rw [hedges, Finset.mem_product]
      exact ⟨(fl _).property, (fr _).property⟩⟩
    refine ⟨d, ?_⟩
    simp only [place, N.color_src, N.color_dst, Bool.false_eq_true, ↓reduceIte]
    rfl
  let f : Copy N.graph (branchNet F).graph := ⟨⟨place, by
    intro x y h
    obtain ⟨e, he⟩ := h
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact onEdge e
    · exact (onEdge e).symm⟩, hinj⟩
  exact hf (liftCopy f false hcol).isContained

end E571.Net
