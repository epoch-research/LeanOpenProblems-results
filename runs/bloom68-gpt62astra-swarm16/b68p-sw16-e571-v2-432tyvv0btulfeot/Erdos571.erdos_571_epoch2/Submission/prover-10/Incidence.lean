import FormalConjecturesUtil

/-! # Bipartite graphs of a relation -/

namespace Erdos571
open SimpleGraph Finset
variable {X Y U V : Type*}

/-- The ordinary undirected bipartite graph of a relation. -/
def incidenceGraph (r : X → Y → Prop) : SimpleGraph (X ⊕ Y) where
  Adj
    | .inl x, .inr y | .inr y, .inl x => r x y
    | _, _ => False
  symm := ⟨by rintro (x|x) (y|y) h <;> exact h⟩
  loopless := ⟨by rintro (x|x) h <;> exact h⟩

namespace incidenceGraph

@[simp] lemma inl_inr {r : X → Y → Prop} {x : X} {y : Y} : (incidenceGraph r).Adj (.inl x) (.inr y) ↔ r x y := Iff.rfl
@[simp] lemma inr_inl {r : X → Y → Prop} {x : X} {y : Y} : (incidenceGraph r).Adj (.inr y) (.inl x) ↔ r x y := Iff.rfl
@[simp] lemma not_inl_inl {r : X → Y → Prop} {x x' : X} : ¬ (incidenceGraph r).Adj (.inl x) (.inl x') := not_false
@[simp] lemma not_inr_inr {r : X → Y → Prop} {y y' : Y} : ¬ (incidenceGraph r).Adj (.inr y) (.inr y') := not_false

instance (r : X → Y → Prop) [∀ x y, Decidable (r x y)] : DecidableRel (incidenceGraph r).Adj
  | .inl _, .inr _ | .inr _, .inl _ => inferInstanceAs (Decidable (r _ _))
  | .inl _, .inl _ | .inr _, .inr _ => .isFalse id

lemma bipartite (r : X → Y → Prop) : (incidenceGraph r).IsBipartite := by
  refine ⟨Coloring.mk (Sum.elim (fun _ => (0:Fin 2)) (fun _ => 1)) ?_⟩
  rintro (x|x) (y|y) h <;> first | exact h.elim | simp

/-- Edge correspondence, keeping track of left-to-right orientation. -/
noncomputable def edgesEquiv (r : X → Y → Prop) : {p : X × Y // r p.1 p.2} ≃ (incidenceGraph r).edgeSet :=
  Equiv.ofBijective (fun p ↦ ⟨s(.inl p.val.1,.inr p.val.2),p.prop⟩) (by
    constructor
    · rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ he
      have hh := Subtype.mk.inj he
      simp at hh
      simp [hh]
    · rintro ⟨e,he⟩
      obtain ⟨⟨x,y⟩,rfl⟩ := Quot.exists_rep e
      cases x with
      | inl x => cases y with
                 | inl y => exact he.elim
                 | inr y => exact ⟨⟨(x,y),he⟩,rfl⟩
      | inr x => cases y with
                 | inr y => exact he.elim
                 | inl y => exact ⟨⟨(y,x),he⟩, Subtype.ext (Sym2.eq_swap)⟩)

lemma card_edges [Fintype X] [Fintype Y] (r : X → Y → Prop) [∀ x y, Decidable (r x y)] :
    #(incidenceGraph r).edgeFinset = Fintype.card {p : X × Y // r p.1 p.2} := by
  rw [← card_edgeSet, Fintype.card_congr (edgesEquiv r)]

/-- Swap the two designated parts. -/
def commIso (r : X → Y → Prop) : incidenceGraph r ≃g incidenceGraph (Function.swap r) :=
  ⟨Equiv.sumComm _ _, by rintro (x|x) (y|y) <;> rfl⟩

/-- A copy that respects designated left and right parts. -/
def HasOrderedCopy (r : X → Y → Prop) (s : U → V → Prop) :=
  ∃ f : X ↪ U, ∃ g : Y ↪ V, ∀ {x y}, r x y → s (f x) (g y)

lemma HasOrderedCopy.contained {r : X → Y → Prop} {s : U → V → Prop} (h : HasOrderedCopy r s) :
    incidenceGraph r ⊑ incidenceGraph s := by
  obtain ⟨f,g,h⟩ := h
  refine ⟨⟨⟨Sum.map f g,?_⟩,?_⟩⟩
  · rintro (x|x) (y|y) hr <;> first | exact hr.elim | exact h hr
  · exact Sum.map_injective.mpr ⟨f.injective,g.injective⟩

private lemma orientation {r : X → Y → Prop} {s : U → V → Prop}
    (f : incidenceGraph r →g incidenceGraph s) (h : (incidenceGraph r).Connected) :
    (∀ i, (f i).isLeft = i.isLeft) ∨ (∀ i, (f i).isLeft = !i.isLeft) := by
  let agree (x : X ⊕ Y) := ((f x).isLeft == x.isLeft)
  have h1 {i j : X ⊕ Y} (hh : (incidenceGraph r).Adj i j) : agree i = agree j := by
    have h' := f.map_rel' hh
    cases i with | inl i => cases j with | inl j => exact hh.elim | inr j =>
                             cases hf : f (.inl i) <;> cases hg : f (.inr j) <;> simp_all [agree]
                 | inr i => cases j with | inr j => exact hh.elim | inl j =>
                             cases hf : f (.inr i) <;> cases hg : f (.inl j) <;> simp_all [agree]
  have hw {i j : X ⊕ Y} (w : (incidenceGraph r).Walk i j) : agree i = agree j := by
    induction w with
    | nil => rfl
    | cons haa w ih => exact (h1 haa).trans ih
  obtain ⟨i⟩ := h.nonempty
  have hall (j) := hw (Classical.choice (h.preconnected i j))
  cases he : agree i
  · right; intro j; have hz := he.symm.trans (hall j);
    change false = ((f j).isLeft == j.isLeft) at hz
    exact (show ∀ a b : Bool, false = (a == b) → a = !b by decide) _ _ hz
  · left; intro j; have := he.symm.trans (hall j); simpa [agree] using this

private lemma ordered {r : X → Y → Prop} {s : U → V → Prop}
    (f : (incidenceGraph r).Copy (incidenceGraph s)) (h : ∀ i, (f i).isLeft = i.isLeft) :
    HasOrderedCopy r s := by
  have h₁ (x : X) : (f (.inl x)).isLeft := h (.inl x)
  have h₂ (y : Y) : (f (.inr y)).isRight := by simpa using h (.inr y)
  let g (x : X) := (f (.inl x)).getLeft (h₁ x)
  let k (y : Y) := (f (.inr y)).getRight (h₂ y)
  have hg (x : X) : Sum.inl (g x) = f (.inl x) := Sum.inl_getLeft _ _
  have hk (y : Y) : Sum.inr (k y) = f (.inr y) := Sum.inr_getRight _ _
  refine ⟨⟨g,?_⟩,⟨k,?_⟩,?_⟩
  · intro x x' hx
    have := f.injective (show f (.inl x) = f (.inl x') by rw [← hg, ← hg, hx]); simpa using this
  · intro y y' hy
    have := f.injective (show f (.inr y) = f (.inr y') by rw [← hk, ← hk, hy]); simpa using this
  · intro x y hr
    change (incidenceGraph s).Adj (.inl (g x)) (.inr (k y))
    rw [hg,hk]; exact f.toHom.map_rel' hr

lemma isContained_iff {r : X → Y → Prop} {s : U → V → Prop} (h : (incidenceGraph r).Connected) :
    incidenceGraph r ⊑ incidenceGraph s ↔ HasOrderedCopy r s ∨ HasOrderedCopy r (Function.swap s) := by
  constructor
  · rintro ⟨f⟩
    rcases orientation f.toHom h with hf|hf
    · exact .inl (ordered f hf)
    · right
      refine ordered ((commIso s).toCopy.comp f) ?_
      intro i
      change (f i).swap.isLeft = i.isLeft
      have := hf i; cases hz : f i <;> cases i <;> simp_all
  · rintro (h|h)
    · exact h.contained
    · exact h.contained.trans ⟨(commIso s).symm.toCopy⟩

end incidenceGraph

/-- A bipartite graph whose edges are labelled by values of a finite function. -/
abbrev evaluationGraph (f : X → U → V) : SimpleGraph (X ⊕ (U × V)) :=
  incidenceGraph fun x (p : U × V) => p.2 = f x p.1

lemma evaluationGraph_card [Fintype X] [Fintype U] [Fintype V] [DecidableEq V] (f : X → U → V) :
    #(evaluationGraph f).edgeFinset = Fintype.card X * Fintype.card U := by
  unfold evaluationGraph
  rw [incidenceGraph.card_edges, ← Fintype.card_prod]
  apply Fintype.card_congr
  exact ⟨fun p => (p.val.1,p.val.2.1), fun p => ⟨(p.1,p.2,f p.1 p.2),rfl⟩,
    fun ⟨⟨x,u,v⟩,h⟩ => by dsimp at h; subst v; rfl, fun _ => rfl⟩

end Erdos571
