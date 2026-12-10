import Submission.Templates

/-!
# Lifting bundles along graph copies

A copy preserves the two sides of a rigid presentation up to a single global swap. The
same swap on the two hubs, and reversal of every route in the swapped case, lift the copy
to the bundle indices.
-/

namespace Erdos571.Template.Model
open SimpleGraph Function

variable {V E A I W : Type} {G : SimpleGraph W} {h : ℕ}

/-- Coordinate of an interior vertex in the full route, counting its first endpoint as zero. -/
private def interior {h : ℕ} (j : Fin h) : Fin (h+2) := ⟨j.val + 1, by omega⟩

private theorem coord_cases (i : Fin (h+2)) :
    i = 0 ∨ i = Fin.last (h+1) ∨ ∃ j : Fin h, i = interior j := by
  by_cases h₀ : i.val = 0
  · exact Or.inl (Fin.ext h₀)
  by_cases hₖ : i.val = h+1
  · exact Or.inr (Or.inl (Fin.ext hₖ))
  refine Or.inr (Or.inr ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩)
  change i.val = i.val - 1 + 1
  omega

private theorem interior_rev (j : Fin h) : (interior j).rev = interior j.rev := by
  apply Fin.ext
  simp only [interior, Fin.val_rev]
  omega

private theorem point_zero (F : Model V E) (e : E) :
    F.point h e 0 = .inr (.inl (F.left e)) := by simp [point]

private theorem point_last (F : Model V E) (e : E) :
    F.point h e (Fin.last (h+1)) = .inr (.inl (F.right e)) := by simp [point]

private theorem point_interior (F : Model V E) (e : E) (j : Fin h) :
    F.point h e (interior j) = .inr (.inr (e,j)) := by
  simp [point, interior, Nat.ne_of_lt j.isLt]

private def hubMap : Bool → (Bool ↪ Bool)
  | false => .refl _
  | true => Equiv.boolNot.toEmbedding

private def coordMap (n : ℕ) : Bool → (Fin n ↪ Fin n)
  | false => .refl _
  | true => Fin.revPerm.toEmbedding

private def childEmbedding (swap : Bool) (f : V ↪ A) (g : E ↪ I) (h : ℕ) :
    ChildV V E h ↪ ChildV A I h :=
  (hubMap swap).sumMap (f.sumMap (g.prodMap (coordMap h swap)))

private theorem map_point {F : Model V E} {P : Model A I} (swap : Bool)
    (f : V ↪ A) (g : E ↪ I)
    (hl : ∀ e, f (F.left e) = (if swap then P.right else P.left) (g e))
    (hr : ∀ e, f (F.right e) = (if swap then P.left else P.right) (g e))
    (e : E) (i : Fin (h+2)) :
    childEmbedding swap f g h (F.point h e i) = P.point h (g e) (coordMap _ swap i) := by
  rcases coord_cases i with rfl | rfl | ⟨j, rfl⟩ <;> cases swap <;>
    simp [childEmbedding, coordMap, point_zero, point_last, point_interior, interior_rev, hl, hr]

private theorem follows_coordMap {n : ℕ} {p : Heavy.Seq W n} (swap : Bool)
    (hp : Heavy.Follows G p) : Heavy.Follows G (fun i => p (coordMap _ swap i)) := by
  cases swap with
  | false => exact hp
  | true =>
    intro i
    change G.Adj (p i.castSucc.rev) (p i.succ.rev)
    rw [Fin.rev_castSucc, Fin.rev_succ]
    exact (hp i.rev).symm

private theorem oriented_edge {P : Model A I} {v w : A} (hw : P.graph.Adj v w)
    (hv : P.side v = false) : ∃ j, v = P.left j ∧ w = P.right j := by
  rcases hw.2 with good | ⟨j, rfl, rfl⟩
  · exact good
  · simp [P.side_right] at hv

/-- Restrict a bundle to a copy of any rigid presentation in its index graph. -/
theorem bundleOfContained (F : Model V E) {P : Model A I} (hF : F.Rigid)
    (c : F.graph ⊑ P.graph) (B : P.Bundle G h) : Nonempty (F.Bundle G h) := by
  classical
  obtain ⟨c⟩ := c
  let f := c.toEmbedding
  have adj (e : E) : P.graph.Adj (f (F.left e)) (f (F.right e)) :=
    c.toHom.map_adj (F.adj_lr e)
  obtain ⟨swap, side⟩ : ∃ swap : Bool, ∀ v, P.side (f v) = hubMap swap (F.side v) := by
    rcases hF (fun v => P.side (f v)) (fun e => P.side_adj (adj e)) with hf | hf
    · exact ⟨false, hf⟩
    · exact ⟨true, hf⟩
  have edge (e : E) : ∃ j,
      f (F.left e) = (if swap then P.right else P.left) j ∧
      f (F.right e) = (if swap then P.left else P.right) j := by
    cases swap with
    | false =>
      apply oriented_edge (adj e)
      rw [side, F.side_left]; rfl
    | true =>
      have ht : P.side (f (F.right e)) = false := by rw [side, F.side_right]; rfl
      obtain ⟨j, hr, hl⟩ := oriented_edge (adj e).symm ht
      exact ⟨j, hl, hr⟩
  choose g hl hr using edge
  have hg : Injective g := by
    intro e e' he
    apply F.simple (Prod.ext (f.injective ?_) (f.injective ?_))
    · rw [hl, hl, he]
    · rw [hr, hr, he]
  let g' : E ↪ I := ⟨g, hg⟩
  let m := childEmbedding swap f g' h
  have pt (e : E) (i : Fin (h+2)) : m (F.point h e i) = P.point h (g' e) (coordMap _ swap i) :=
    map_point swap f g' hl hr e i
  refine ⟨⟨m.trans B.vertex, ?_, ?_⟩⟩
  · intro v
    change G.Adj (B.vertex (.inl (hubMap swap (F.side v)))) (B.vertex (.inr (.inl (f v))))
    rw [← side]
    exact B.short (f v)
  · intro e
    change Heavy.Follows G (fun i => B.vertex (m (F.point h e i)))
    simp_rw [pt]
    exact follows_coordMap swap (B.long (g' e))

/-- Enumerating the vertices of a presentation selects branches in a double hub. Simplicity
makes the corresponding ordered pairs of route indices distinct for distinct edges. -/
noncomputable def bundleOfDoubleHub (F : Model V E) [Fintype V]
    (H : Heavy.DoubleHub G (h+1) (Fintype.card V)) : F.Bundle G h := by
  let s := Fintype.card V
  let idx : V ≃ Fin s := Fintype.equivFin V
  let branch : V ↪ Bool × Fin s :=
    ⟨fun v => (F.side v, idx v), fun _ _ he => idx.injective (congrArg Prod.snd he)⟩
  let edge : E ↪ Fin s × Fin s :=
    ⟨fun e => (idx (F.left e), idx (F.right e)), fun _ _ he =>
      F.simple (Prod.ext (idx.injective (congrArg Prod.fst he)) (idx.injective (congrArg Prod.snd he)))⟩
  let keys := (Function.Embedding.refl Bool).sumMap (branch.sumMap (edge.prodMap (.refl (Fin h))))
  let host : (Bool ⊕ (Bool × Fin s) ⊕ ((Fin s × Fin s) × Fin h)) ↪ W := ⟨_, H.inj⟩
  let vertex := keys.trans host
  have pt (e : E) (i : Fin (h+2)) :
      vertex (F.point h e i) = H.route (idx (F.left e)) (idx (F.right e)) i := by
    rcases coord_cases i with rfl | rfl | ⟨j, rfl⟩
    · rw [point_zero, H.start]
      change H.branch (F.side (F.left e), idx (F.left e)) = _
      rw [F.side_left]
    · rw [point_last, H.finish]
      change H.branch (F.side (F.right e), idx (F.right e)) = _
      rw [F.side_right]
    · rw [point_interior]
      rfl
  refine ⟨vertex, ?_, ?_⟩
  · exact fun v => H.adj_hub (F.side v) (idx v)
  · intro e
    change Heavy.Follows G (fun i => vertex (F.point h e i))
    simp_rw [pt]
    exact H.follows _ _

/-- The edge enumeration of a simple presentation counts each undirected edge exactly once. -/
theorem card_edges (F : Model V E) [Fintype V] [Fintype E] [DecidableRel F.graph.Adj] :
    F.graph.edgeFinset.card = Fintype.card E := by
  let edge : E → F.graph.edgeSet := fun e => ⟨s(F.left e, F.right e), F.adj_lr e⟩
  have hinj : Injective edge := by
    intro e f he
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨hl, hr⟩ | ⟨hl, _⟩
    · exact F.simple (Prod.ext hl hr)
    · have bad := congrArg F.side hl
      simp [F.side_left, F.side_right] at bad
  have hsurj : Surjective edge := by
    rintro ⟨q, hq⟩
    induction q using Sym2.inductionOn with
    | _ u v =>
      rcases (show F.graph.Adj u v from hq).2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · exact ⟨e, rfl⟩
      · exact ⟨e, Subtype.ext Sym2.eq_swap⟩
  rw [edgeFinset_card]
  exact (Fintype.card_of_bijective (f := edge) ⟨hinj, hsurj⟩).symm

end Erdos571.Template.Model
