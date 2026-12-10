import Submission.LightLinkCounting

/-! Turn the packed path records into a bipartite link on the two terminal
pools. The entire cable of this link embeds in the original host at once. -/

namespace E571.LightLink.Packed
open Finset Function SimpleGraph
noncomputable section

variable {V : Type} {G : SimpleGraph V} {k : ℕ} (W : Packed G k)

private def lefts : Finset V := by classical exact W.rows.image fun p ↦ p (leftIdx k)
private def rights : Finset V := by classical exact W.rows.image fun p ↦ p (rightIdx k)

def link : Pattern := by
  classical
  exact {
    V := W.lefts ⊕ W.rights
    E := W.rows
    l := fun e ↦ .inl ⟨e.val (leftIdx k), mem_image_of_mem _ e.property⟩
    r := fun e ↦ .inr ⟨e.val (rightIdx k), mem_image_of_mem _ e.property⟩
    col := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
    cl := fun _ ↦ rfl, cr := fun _ ↦ rfl }

private lemma left_adj {x : V} (hx : x ∈ W.lefts) : G.Adj W.hooks.1 x := by
  classical
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  have h : p 0 = W.hooks.1 := congrArg Prod.fst (W.ends p hp)
  rw [← h]
  exact (W.path p hp).2 0

private lemma right_adj {x : V} (hx : x ∈ W.rights) : G.Adj W.hooks.2 x := by
  classical
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  have h : p (Fin.last (k+3)) = W.hooks.2 := congrArg Prod.snd (W.ends p hp)
  rw [← h]
  exact ((W.path p hp).2 (Fin.last (k+2))).symm

/-- Each terminal pool is contained in the neighborhood of its hook. -/
theorem vertices_le [Fintype V] [DecidableRel G.Adj] (D : ℕ) (hd : ∀ v, G.degree v ≤ D) :
    Fintype.card W.link.V ≤ 2 * D := by
  classical
  have hleft : W.lefts.card ≤ D := calc
    _ ≤ (G.neighborFinset W.hooks.1).card := card_le_card fun _ hx ↦ (G.mem_neighborFinset ..).mpr (W.left_adj hx)
    _ = _ := G.card_neighborFinset_eq_degree _
    _ ≤ D := hd _
  have hright : W.rights.card ≤ D := calc
    _ ≤ (G.neighborFinset W.hooks.2).card := card_le_card fun _ hx ↦ (G.mem_neighborFinset ..).mpr (W.right_adj hx)
    _ = _ := G.card_neighborFinset_eq_degree _
    _ ≤ D := hd _
  change Fintype.card (W.lefts ⊕ W.rights) ≤ _
  simp only [Fintype.card_sum, Fintype.card_coe]
  omega

/-- An ordinary unordered edge for every packed record. -/
theorem edges_ge [DecidableRel W.link.graph.Adj] : W.rows.card ≤ W.link.graph.edgeFinset.card := by
  classical
  let Q := W.link
  have h : (univ : Finset Q.E).card ≤ Q.graph.edgeFinset.card := by
    apply card_le_card_of_injOn (fun e : Q.E ↦ s(Q.l e, Q.r e))
    · intro e _
      apply Q.graph.mem_edgeFinset.mpr
      change Q.l e ≠ Q.r e ∧ _
      constructor
      · intro he
        cases he
      · exact Or.inl ⟨e,rfl,rfl⟩
    · intro e _ f _ h
      rcases Sym2.eq_iff.mp h with ⟨hl,hr⟩ | ⟨hl,_⟩
      · apply Subtype.ext
        apply W.pair_unique _ e.property _ f.property
        exact Prod.ext (congrArg Subtype.val (Sum.inl.inj hl)) (congrArg Subtype.val (Sum.inr.inj hr))
      · cases hl
  rw [card_univ] at h
  change Fintype.card W.rows ≤ W.link.graph.edgeFinset.card at h
  simpa only [Fintype.card_coe] using h

private def draw : CV W.link k → V
  | .inl false => W.hooks.1
  | .inl true => W.hooks.2
  | .inr (.inl (.inl x)) => x.val
  | .inr (.inl (.inr y)) => y.val
  | .inr (.inr (e,i)) => e.val (innerIdx i)

private def height : CV W.link k → ℕ
  | .inl false => 0
  | .inl true => k+3
  | .inr (.inl (.inl _)) => 1
  | .inr (.inl (.inr _)) => k+2
  | .inr (.inr (_,i)) => i.val+2

private lemma draw_color (hn : W.rows.Nonempty) (v : CV W.link k) :
    (W.color (W.draw v)).val = W.height v := by
  classical
  obtain ⟨p,hp⟩ := hn
  rcases v with (_|_) | ((x|y)|⟨e,i⟩)
  · have h : p 0 = W.hooks.1 := congrArg Prod.fst (W.ends p hp)
    exact congrArg Fin.val (h ▸ W.role p hp 0 : W.color W.hooks.1 = 0)
  · have h : p (Fin.last (k+3)) = W.hooks.2 := congrArg Prod.snd (W.ends p hp)
    exact congrArg Fin.val (h ▸ W.role p hp (Fin.last (k+3)) : W.color W.hooks.2 = Fin.last (k+3))
  · obtain ⟨q,hq,he⟩ := mem_image.mp x.property
    exact congrArg Fin.val (he ▸ W.role q hq (leftIdx k) : W.color x.val = leftIdx k)
  · obtain ⟨q,hq,he⟩ := mem_image.mp y.property
    exact congrArg Fin.val (he ▸ W.role q hq (rightIdx k) : W.color y.val = rightIdx k)
  · exact congrArg Fin.val (W.role e.val e.property (innerIdx i))

private lemma draw_inj (hn : W.rows.Nonempty) : Injective W.draw := by
  intro a b h
  have hr : W.height a = W.height b := by rw [← W.draw_color hn, ← W.draw_color hn, h]
  rcases a with (_|_) | ((x|y)|⟨e,i⟩) <;> rcases b with (_|_) | ((x'|y')|⟨f,j⟩) <;>
    dsimp only [height] at hr
  all_goals try rfl
  all_goals try omega
  · exact congrArg (fun a : W.lefts ↦ (Sum.inr (Sum.inl (Sum.inl a)) : CV W.link k)) (Subtype.ext h)
  · exact congrArg (fun a : W.rights ↦ (Sum.inr (Sum.inl (Sum.inr a)) : CV W.link k)) (Subtype.ext h)
  · have hij : i = j := Fin.ext (by omega)
    subst j
    have hef : e = f := Subtype.ext (W.pin_unique _ e.property _ f.property i h)
    rw [hef]

private def midIdx (i : Fin (k+2)) : Idx k := ⟨i.val+1, by have := i.isLt; omega⟩

private lemma draw_pos (e : W.link.E) (i : Fin (k+2)) :
    W.draw (cpos W.link k e i) = e.val (midIdx i) := by
  refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun j ↦ ?_) j) i
  · simp [cpos,draw,link,midIdx,leftIdx]
  · simp [cpos,draw,link,midIdx,rightIdx]
  · simp [cpos,draw,midIdx,innerIdx,Nat.ne_of_lt j.isLt]

/-- Replacing *all* the ordinary link edges by their assigned connectors
is injective; no further avoidance choices are needed after forcing the copy. -/
theorem cable (hn : W.rows.Nonempty) : Cabled W.link k G := by
  let f : CV W.link k ↪ V := ⟨W.draw,W.draw_inj hn⟩
  refine ⟨f, ?_, ?_⟩
  · rintro (x|y)
    · exact W.left_adj x.property
    · exact W.right_adj y.property
  · intro e i
    change G.Adj (W.draw _) (W.draw _)
    rw [draw_pos, draw_pos]
    exact (W.path e.val e.property).2 ⟨i.val+1, by have := i.isLt; omega⟩

end
end E571.LightLink.Packed
