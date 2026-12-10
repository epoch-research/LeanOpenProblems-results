import Submission.Comb31
/-! # Geometry of tagged two-level branch graphs -/
namespace Erdos595.Branching
open Set SimpleGraph

lemma split_unique {A K : Type} [LinearOrder A] [Preorder K] {a b : A} {x y : A → K}
    (h : Split x y a) (h' : Split x y b) : a = b := by
  rcases lt_trichotomy a b with hab|he|hba
  · exact (h.lt.ne (h'.prior _ hab)).elim
  · exact he
  · exact (h'.lt.ne (h.prior _ hba)).elim

private lemma split_comp {A K : Type} [LinearOrder A] [Preorder K] {a b : A} {x y z : A → K}
    (h : Split x y a) (h' : Split y z b) : Split x z (min a b) := by
  refine ⟨fun i hi ↦ (h.prior _ (lt_min_iff.mp hi).1).trans (h'.prior _ (lt_min_iff.mp hi).2), ?_⟩
  rcases lt_trichotomy a b with hab|rfl|hba
  · rw [min_eq_left hab.le, ← h'.prior _ hab]; exact h.lt
  · simpa using h.lt.trans h'.lt
  · rw [min_eq_right hba.le, h.prior _ hba]; exact h'.lt

structure Diagram (Q I F : Type) where
  tag : F → F → I → Prop
  irr : ∀ f i, ¬tag f f i
  det : ∀ f g i j, tag f g i → tag f g j → i = j
  src : Q → I
  dst : Q → I
  diff : ∀ q, src q ≠ dst q
  s : Q → F
  tails : Q → Set F
  valid : ∀ q f, f ∈ tails q → ∀ g, g ∈ tails q → f ≠ g → tag f g (dst q)

abbrev Vertex (Q K F : Type) := Lex (Q → K) ×ₗ F
private abbrev leaf {Q K F : Type} (x : Vertex Q K F) : Q → K := ofLex ((ofLex x).1)
private abbrev slot {Q K F : Type} (x : Vertex Q K F) := (ofLex x).2
abbrev point {Q K F : Type} (x : Q → K) (f : F) : Vertex Q K F := toLex (toLex x, f)

section
variable {Q I F K : Type} [LinearOrder Q] [WellFoundedLT Q] [LinearOrder K] (D : Diagram Q I F)
structure ArcAt (q : Q) (x y : Vertex Q K F) : Prop where
  sp : Split (leaf x) (leaf y) q
  source : slot x = D.s q
  target : slot y ∈ D.tails q
  checkTag : D.tag (slot x) (slot y) (D.src q)

private lemma ArcAt.slots_ne {q : Q} {x y : Vertex Q K F} (h : ArcAt D q x y) : slot x ≠ slot y := by
  intro he
  exact D.irr _ _ (he ▸ h.checkTag : D.tag (slot y) (slot y) (D.src q))

private lemma compatible {q r p : Q} {x y z : Vertex Q K F}
    (hxy : ArcAt D q x y) (hyz : ArcAt D r y z) (hxz : ArcAt D p x z) :
    p = q ∧ D.src r = D.dst q := by
  have h := split_unique hxz.sp (split_comp hxy.sp hyz.sp)
  rcases le_or_gt r q with hrq | hqr
  · rw [min_eq_right hrq] at h; subst p
    exact (hxy.slots_ne D (hxz.source.trans hyz.source.symm)).elim
  · rw [min_eq_left hqr.le] at h; subst p
    exact ⟨rfl, D.det _ _ _ _ hyz.checkTag (D.valid _ _ hxy.target _ hxz.target (hyz.slots_ne D))⟩

def drawing : SimpleGraph (Vertex Q K F) where
  Adj x y := (∃ q, ArcAt D q x y) ∨ (∃ q, ArcAt D q y x)
  symm := ⟨fun _ _ ↦ Or.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨q,hq⟩ | ⟨q,hq⟩ <;> exact hq.sp.lt.false⟩

variable [LinearOrder F]
private lemma ArcAt.before {q : Q} {x y : Vertex Q K F} (h : ArcAt D q x y) : x < y :=
  Prod.Lex.lt_iff.mpr <| Or.inl ⟨q, h.sp.prior, h.sp.lt⟩

private lemma forward {x y : Vertex Q K F} (h : (drawing D).Adj x y) (hord : x < y) : ∃ q, ArcAt D q x y := by
  rcases h with h | ⟨q,hq⟩
  · exact h
  · exact False.elim ((hq.before D).not_gt hord)

theorem cliqueFree : (drawing D (K := K)).CliqueFree 4 := by
  classical
  intro s hs
  let e := s.orderEmbOfFin hs.card_eq
  have he {i j : Fin 4} (h : i < j) : ∃ q, ArcAt D q (e i) (e j) :=
    forward D (hs.isClique (s.orderEmbOfFin_mem _ _) (s.orderEmbOfFin_mem _ _) (e.injective.ne h.ne)) (e.strictMono h)
  obtain ⟨a, a01⟩ := he (i:=0) (j:=1) (by decide)
  obtain ⟨b, a02⟩ := he (i:=0) (j:=2) (by decide)
  obtain ⟨c, a03⟩ := he (i:=0) (j:=3) (by decide)
  obtain ⟨d, a12⟩ := he (i:=1) (j:=2) (by decide)
  obtain ⟨f, a13⟩ := he (i:=1) (j:=3) (by decide)
  obtain ⟨g, a23⟩ := he (i:=2) (j:=3) (by decide)
  obtain ⟨rfl, h₁⟩ := compatible D a01 a12 a02
  have h₂ := (compatible D a02 a23 a03).2
  have h₃ := (compatible D a12 a23 a13).2
  exact D.diff d (h₁.trans (h₂.symm.trans h₃))
end
end Erdos595.Branching
