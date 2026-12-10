import Submission.Upper.Anchored.Coloring

/-! # Ordinary copies and the global bipartition swap -/

open SimpleGraph Finset
open Classical
set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Anchored
open Paths

section Connected
variable {V : Type*} {J : SimpleGraph V}

/-- Two proper two-colourings of a connected graph differ by one global
permutation. No prescribed-orientation extremal theorem is needed. -/
theorem connected_colorings (hJ : J.Connected) (c d : J.Coloring (Fin 2)) :
    ∃ σ : Equiv.Perm (Fin 2), ∀ v, d v = σ (c v) := by
  obtain ⟨v₀⟩ := hJ.nonempty
  let σ := Equiv.swap (c v₀) (d v₀)
  refine ⟨σ, ?_⟩
  have hstep {u v : V} (huv : J.Adj u v) (hu : d u = σ (c u)) : d v = σ (c v) := by
    have hd := d.valid huv
    have hc : σ (c u) ≠ σ (c v) := fun h => c.valid huv (σ.injective h)
    rw [← hu] at hc
    have huval := (d u).isLt
    have hvval := (d v).isLt
    have hcval := (σ (c v)).isLt
    apply Fin.ext
    have hd' : (d u).val ≠ (d v).val := fun h => hd (Fin.ext h)
    have hc' : (d u).val ≠ (σ (c v)).val := fun h => hc (Fin.ext h)
    omega
  intro v
  have hr := (SimpleGraph.reachable_iff_reflTransGen v₀ v).mp (hJ.preconnected v₀ v)
  induction hr with
  | refl => simp [σ]
  | tail _ hadj ih => exact hstep hadj ih

end Connected

section Pullback
variable {V U W : Type*} [Fintype V] {J : SimpleGraph V} {c : J.Coloring (Fin 2)}
    {H : SimpleGraph U} {d : H.Coloring (Fin 2)} {G : SimpleGraph W} {m : ℕ}

/-- Pull back an anchored path model along an old copy and a global colour
permutation, reversing every old-edge path in the swapped case. -/
theorem model_pullback (D : Model H d G m) (f : SimpleGraph.Copy J H)
    (σ : Equiv.Perm (Fin 2)) (hc : ∀ v, d (f v) = σ (c v)) :
    Nonempty (Model J c G m) := by
  have hσ : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
    have hn : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h0 := (σ 0).isLt
    have h1 := (σ 1).isLt
    have hn' : (σ 0).val ≠ (σ 1).val := fun h => hn (Fin.ext h)
    rcases (show (σ 0).val = 0 ∧ (σ 1).val = 1 ∨ (σ 0).val = 1 ∧ (σ 1).val = 0 by omega) with h | h
    · exact Or.inl ⟨Fin.ext h.1, Fin.ext h.2⟩
    · exact Or.inr ⟨Fin.ext h.1, Fin.ext h.2⟩
  rcases hσ with hσ | hσ
  · let e : OrientedEdge J c → OrientedEdge H d := fun e =>
      ⟨(f e.val.1, f e.val.2), f.toHom.map_adj e.property.1,
        by rw [hc, e.property.2.1, hσ.1], by rw [hc, e.property.2.2, hσ.2]⟩
    have hei : Function.Injective e := by
      intro a b hab
      apply Subtype.ext
      exact Prod.ext (f.injective (congrArg (fun q : OrientedEdge H d => q.val.1) hab))
        (f.injective (congrArg (fun q : OrientedEdge H d => q.val.2) hab))
    refine ⟨{
      branch := D.branch ∘ f
      branch_injective := D.branch_injective.comp f.injective
      anchor := D.anchor ∘ σ
      anchor_injective := D.anchor_injective.comp σ.injective
      branch_ne_anchor := fun v a => D.branch_ne_anchor (f v) (σ a)
      path := fun a => D.path (e a)
      start_eq := fun a => D.start_eq (e a)
      finish_eq := fun a => D.finish_eq (e a)
      internal_not_branch := fun a v => D.internal_not_branch (e a) (f v)
      internal_not_anchor := fun a v => D.internal_not_anchor (e a) (σ v)
      internal_disjoint := fun a b hab => D.internal_disjoint (e a) (e b) (hei.ne hab)
      spoke := ?_ }⟩
    intro v
    simpa only [Function.comp_apply, hc] using D.spoke (f v)
  · let e : OrientedEdge J c → OrientedEdge H d := fun e =>
      ⟨(f e.val.2, f e.val.1), f.toHom.map_adj e.property.1.symm,
        by rw [hc, e.property.2.2, hσ.2], by rw [hc, e.property.2.1, hσ.1]⟩
    have hei : Function.Injective e := by
      intro a b hab
      apply Subtype.ext
      exact Prod.ext (f.injective (congrArg (fun q : OrientedEdge H d => q.val.2) hab))
        (f.injective (congrArg (fun q : OrientedEdge H d => q.val.1) hab))
    refine ⟨{
      branch := D.branch ∘ f
      branch_injective := D.branch_injective.comp f.injective
      anchor := D.anchor ∘ σ
      anchor_injective := D.anchor_injective.comp σ.injective
      branch_ne_anchor := fun v a => D.branch_ne_anchor (f v) (σ a)
      path := fun a => (D.path (e a)).reverse
      start_eq := fun a => by simpa only [Path.start_reverse, e, Function.comp_apply] using D.finish_eq (e a)
      finish_eq := fun a => by simpa only [Path.finish_reverse, e, Function.comp_apply] using D.start_eq (e a)
      internal_not_branch := fun a v => by simpa only [Path.internal_reverse, Function.comp_apply] using D.internal_not_branch (e a) (f v)
      internal_not_anchor := fun a v => by simpa only [Path.internal_reverse, Function.comp_apply] using D.internal_not_anchor (e a) (σ v)
      internal_disjoint := fun a b hab => by simpa only [Path.internal_reverse] using D.internal_disjoint (e a) (e b) (hei.ne hab)
      spoke := ?_ }⟩
    intro v
    simpa only [Function.comp_apply, hc] using D.spoke (f v)

/-- A connected old graph contained in the auxiliary graph lifts to `Bm`. -/
theorem Model.contains_of_copy (D : Model H d G m) (hJ : J.Connected)
    (f : SimpleGraph.Copy J H) : Bm J c m ⊑ G := by
  let d' : J.Coloring (Fin 2) := d.comp f.toHom
  obtain ⟨σ, hσ⟩ := connected_colorings hJ c d'
  obtain ⟨D'⟩ := model_pullback D f σ hσ
  exact D'.isContained

end Pullback

section Presentation
variable {A B E W : Type*} {G : SimpleGraph W} {m : ℕ}
    (l : E → A) (r : E → B)

/-- The bipartite auxiliary graph presented by selected labelled paths. -/
def auxiliary : SimpleGraph (A ⊕ B) := presentedGraph (Sum.inl ∘ l) (Sum.inr ∘ r)

def auxiliaryColoring : (auxiliary l r).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (Sum.elim (fun _ => 0) (fun _ => 1)) (by
    intro u v huv
    obtain ⟨e, h | h⟩ := (presentedGraph_adj_iff _ _ (fun _ => Sum.inl_ne_inr) u v).mp huv
    · rcases h with ⟨rfl, rfl⟩; simp
    · rcases h with ⟨rfl, rfl⟩; simp)

/-- Each oriented auxiliary edge comes from a selected path in its forward
orientation. The selected-path index is injective as a function of edges. -/
theorem auxiliary_edge_choice (e : OrientedEdge (auxiliary l r) (auxiliaryColoring l r)) :
    ∃ i : E, Sum.inl (l i) = e.val.1 ∧ Sum.inr (r i) = e.val.2 := by
  obtain ⟨i, h | h⟩ := (presentedGraph_adj_iff _ _ (fun _ => Sum.inl_ne_inr) _ _).mp e.property.1
  · exact ⟨i, h⟩
  · have hc := e.property.2.1
    rw [← h.2] at hc
    simp [auxiliaryColoring, SimpleGraph.Coloring.mk] at hc

/-- A disjoint path presentation, with distinct physical vertices and the two
anchor spokes, supplies a model of its auxiliary graph. -/
theorem auxiliary_model (ι : A ⊕ B → W) (hι : Function.Injective ι)
    (anchor : Fin 2 → W) (ha : Function.Injective anchor)
    (hsep : ∀ u i, ι u ≠ anchor i) (p : E → Path G ((m - 1) + 1))
    (hstart : ∀ e, (p e).start = ι (.inl (l e)))
    (hfinish : ∀ e, (p e).finish = ι (.inr (r e)))
    (hbranch : ∀ e u, ι u ∉ (p e).internal)
    (hanchor : ∀ e i, anchor i ∉ (p e).internal)
    (hp : ∀ e e', e ≠ e' → Disjoint (p e).internal (p e').internal)
    (hspoke : ∀ u, G.Adj (ι u) (anchor (Sum.elim (fun _ => 0) (fun _ => 1) u))) :
    Nonempty (Model (auxiliary l r) (auxiliaryColoring l r) G m) := by
  choose idx hidx₀ hidx₁ using auxiliary_edge_choice l r
  have hi : Function.Injective idx := by
    intro e e' hee
    apply Subtype.ext
    apply Prod.ext
    · exact (hidx₀ e).symm.trans ((congrArg (Sum.inl ∘ l) hee).trans (hidx₀ e'))
    · exact (hidx₁ e).symm.trans ((congrArg (Sum.inr ∘ r) hee).trans (hidx₁ e'))
  refine ⟨{
    branch := ι
    branch_injective := hι
    anchor := anchor
    anchor_injective := ha
    branch_ne_anchor := hsep
    path := fun e => p (idx e)
    start_eq := fun e => (hstart (idx e)).trans (congrArg ι (hidx₀ e))
    finish_eq := fun e => (hfinish (idx e)).trans (congrArg ι (hidx₁ e))
    internal_not_branch := fun e u => hbranch (idx e) u
    internal_not_anchor := fun e i => hanchor (idx e) i
    internal_disjoint := fun e e' hee => hp (idx e) (idx e') (hi.ne hee)
    spoke := hspoke }⟩

end Presentation
end Erdos571Proof.Anchored
