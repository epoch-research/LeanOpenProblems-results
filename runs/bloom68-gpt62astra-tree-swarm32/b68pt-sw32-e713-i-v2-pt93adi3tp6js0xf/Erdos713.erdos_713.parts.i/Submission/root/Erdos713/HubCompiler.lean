import Submission.Erdos713.HubTemplate

/-! Assembling an injective core map and pairwise fresh internal book vertices. -/

namespace E713.Pattern

inductive CoreArc (F : Pattern) (k : ℕ) : Core F k → Core F k → Prop where
  | book (b : Book F k) : CoreArc F k b.left b.right
  | oldWing (e : F.IEdge) (j : Fin k) (s : Bool) : CoreArc F k (.prev e j) (.atCell e j (.wing s))
  | newWing (e : F.IEdge) (j : Fin k) (s : Bool) : CoreArc F k (.atCell e j .value) (.atCell e j (.wing s))
  | cross (e : F.IEdge) : CoreArc F k (.last k e) (.role (.inl (F.left e)))

def bareGraph (F : Pattern) (k : ℕ) : SimpleGraph (Core F k) :=
  SimpleGraph.fromRel (CoreArc F k)

abbrev EarLabel (F : Pattern) (k t : ℕ) := Σ (b : Book F k), Fin (b.length t) × Bool

variable {F : Pattern} {k t : ℕ} {V : Type*} {G : SimpleGraph V}

theorem CoreArc.toArc {a b : Core F k} (h : CoreArc F k a b) :
    Arc F k t (.core a) (.core b) := by
  cases h with
  | book b => exact .book b
  | oldWing e j s => exact .oldWing e j s
  | newWing e j s => exact .newWing e j s
  | cross e => exact .cross e

theorem CoreArc.adj {a b : Core F k} (h : CoreArc F k a b) : (F.bareGraph k).Adj a b := by
  rw [bareGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun he => (h.toArc (t:=0)).adj.ne (congrArg Vertex.core he), .inl h⟩

def bareCopy (g : Core F k → V) (hg : Function.Injective g)
    (hA : ∀ ⦃a b⦄, CoreArc F k a b → G.Adj (g a) (g b)) : SimpleGraph.Copy (F.bareGraph k) G :=
  ⟨⟨g, fun {_ _} h => (show _ ∧ (_ ∨ _) from h).2.elim (fun hh => hA hh) (fun h' => (hA h').symm)⟩, hg⟩

@[simp] theorem bareCopy_apply {g : Core F k → V} (hg : Function.Injective g)
    (h : ∀ ⦃a b⦄, CoreArc F k a b → G.Adj (g a) (g b)) (a : Core F k) :
    bareCopy g hg h a = g a := rfl

/-- The vertex labels formed by freely joining the disjoint families of core and book labels. -/
def coreEarEquiv : Vertex F k t ≃ Core F k ⊕ EarLabel F k t where
  toFun
    | .core c => .inl c
    | .ear b i s => .inr ⟨b,i,s⟩
  invFun
    | .inl c => .core c
    | .inr ⟨b,i,s⟩ => .ear b i s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with c|⟨b,i,s⟩ <;> rfl

/-- Private ears on all required book anchors extend a bare copy to a copy of the whole graph. -/
def fullCopy (g : SimpleGraph.Copy (F.bareGraph k) G) (w : EarLabel F k t → V)
    (hw : Function.Injective w) (hfresh : ∀ c i, g c ≠ w i)
    (hL : ∀ (b : Book F k) (i : Fin (b.length t)), G.Adj (g b.left) (w ⟨b,i,false⟩))
    (hM : ∀ (b : Book F k) (i : Fin (b.length t)), G.Adj (w ⟨b,i,false⟩) (w ⟨b,i,true⟩))
    (hR : ∀ (b : Book F k) (i : Fin (b.length t)), G.Adj (w ⟨b,i,true⟩) (g b.right)) :
    SimpleGraph.Copy (F.graph k t) G := by
  let f := Sum.elim (fun c => g c) w ∘ coreEarEquiv.toFun
  have hi : Function.Injective f := by
    apply Function.Injective.comp (g := Sum.elim (fun c => g c) w) _ coreEarEquiv.injective
    rintro (a|a) (b|b) hh
    · exact congrArg Sum.inl (g.injective hh)
    · exact (hfresh a b hh).elim
    · exact (hfresh b a hh.symm).elim
    · exact congrArg Sum.inr (hw hh)
  have ha : ∀ ⦃a b : Vertex F k t⦄, Arc F k t a b → G.Adj (f a) (f b) := by
    intro a b h
    cases h with
    | book b => exact g.toHom.map_rel' (CoreArc.book b).adj
    | earL b i => exact hL b i
    | earM b i => exact hM b i
    | earR b i => exact hR b i
    | oldWing e j s => exact g.toHom.map_rel' (CoreArc.oldWing e j s).adj
    | newWing e j s => exact g.toHom.map_rel' (CoreArc.newWing e j s).adj
    | cross e => exact g.toHom.map_rel' (CoreArc.cross e).adj
  exact ⟨⟨f, fun {_ _} h => (show _ ∧ (_ ∨ _) from h).2.elim (fun hh => ha hh) (fun h' => (ha h').symm)⟩, hi⟩

end E713.Pattern
