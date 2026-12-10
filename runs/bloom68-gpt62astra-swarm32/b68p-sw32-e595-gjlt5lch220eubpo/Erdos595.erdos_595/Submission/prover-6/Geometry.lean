import Submission.Comb
/-! # Four-clique obstruction on a branched graph with tagged levels -/
namespace Erdos595.Construction
open Erdos595.Comb Function Set SimpleGraph
universe u
abbrev Split {Q K : Type u} [LinearOrder Q] [LinearOrder K] (x y : Q → K) (q : Q) :=
  SplitAt (fun _ : Q ↦ ((· < ·) : K → K → Prop)) x y q

theorem unique_diff {Q K : Type u} [LinearOrder Q] {x y : Q → K} {a b : Q}
    (h₁ : ∀ i < a, x i = y i) (h₂ : x a ≠ y a)
    (h₃ : ∀ i < b, x i = y i) (h₄ : x b ≠ y b) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (h₂ (h₃ a h))
  · exact h
  · exact False.elim (h₄ (h₁ b h))

private theorem split_unique {Q K : Type u} [LinearOrder Q] [LinearOrder K] {x y : Q → K} {a b : Q}
    (h : Split x y a) (k : Split x y b) : a=b := unique_diff h.eq_prior h.arc.ne k.eq_prior k.arc.ne

private theorem split_min {Q K : Type u} [LinearOrder Q] [LinearOrder K] {x y z : Q → K} {a b : Q}
    (h : Split x y a) (k : Split y z b) : Split x z (min a b) := by
  refine ⟨fun i hi ↦ (h.eq_prior i (lt_of_lt_of_le hi (min_le_left _ _))).trans
    (k.eq_prior i (lt_of_lt_of_le hi (min_le_right _ _))), ?_⟩
  rcases lt_trichotomy a b with hab|rfl|hba
  · rw [min_eq_left hab.le, ← k.eq_prior a hab]; exact h.arc
  · rw [min_self]; exact h.arc.trans k.arc
  · rw [min_eq_right hba.le, h.eq_prior b hba]; exact k.arc

variable {Q F I K : Type u} [LinearOrder Q] [WellFoundedLT Q] [LinearOrder K]
  [LinearOrder F]
abbrev Vertex (Q K F : Type u) := Lex (Q → K) ×ₗ F

def IsArc (src : Q→I) (tag : F→F→I→Prop) (s : Q→F) (T : Q→Set F)
    (v w : Vertex Q K F) (q : Q) : Prop :=
  Split (ofLex v).1 (ofLex w).1 q ∧ (ofLex v).2 = s q ∧ (ofLex w).2 ∈ T q ∧
  tag (ofLex v).2 (ofLex w).2 (src q)

variable (src dst : Q→I) (tag : F→F→I→Prop) (s : Q→F) (T : Q→Set F)
variable (irr : ∀ f i, ¬tag f f i)
  (uniq : ∀ f g i j, tag f g i → tag f g j → i=j)
  (hT : ∀ q f, f∈T q → ∀ g, g∈T q → f≠g → tag f g (dst q))
private theorem arc_lt {v w : Vertex Q K F} {q : Q} (h : IsArc src tag s T v w q) : v < w :=
  Prod.Lex.lt_iff.mpr <| Or.inl ⟨q,h.1.eq_prior,h.1.arc⟩

include irr uniq hT in
theorem typed_triangle {v w z : Vertex Q K F} {a b d : Q}
    (h₁ : IsArc src tag s T v w a) (h₂ : IsArc src tag s T w z b)
    (h₃ : IsArc src tag s T v z d) : a=d ∧ dst a = src b := by
  have hd : min a b = d := split_unique (split_min h₁.1 h₂.1) h₃.1
  have hlt : a<b := by
    by_contra! h
    rw [min_eq_right h] at hd
    subst d
    have heq : (ofLex v).2 = (ofLex w).2 := h₃.2.1.trans h₂.2.1.symm
    exact irr _ _ (heq ▸ h₁.2.2.2 : tag (ofLex w).2 (ofLex w).2 (src a))
  rw [min_eq_left hlt.le] at hd
  subst d
  have hn : (ofLex w).2 ≠ (ofLex z).2 := fun e ↦ irr _ _ (e ▸ h₂.2.2.2 : tag (ofLex z).2 (ofLex z).2 (src b))
  exact ⟨rfl, uniq _ _ _ _ (hT a _ h₁.2.2.1 _ h₃.2.2.1 hn) h₂.2.2.2⟩

def branchGraph : SimpleGraph (Vertex Q K F) where
  Adj v w := (∃ q, IsArc src tag s T v w q) ∨ (∃ q, IsArc src tag s T w v q)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨i,hi⟩|⟨i,hi⟩ <;> exact (lt_irrefl x) (arc_lt src tag s T hi)⟩

private theorem orderedArc {v w : Vertex Q K F} (hv : v<w) (e : (branchGraph src tag s T).Adj v w) : ∃ q, IsArc src tag s T v w q := by
  rcases e with h|⟨q,h⟩
  · exact h
  · exact False.elim ((arc_lt src tag s T h).not_gt hv)

include irr uniq hT in
theorem branch_fourFree (ne : ∀ q, src q ≠ dst q) : (branchGraph (K:=K) src tag s T).CliqueFree 4 := by
  intro p hp
  let e := p.orderEmbOfFin hp.card_eq
  have he {i j : Fin 4} (hlt : i<j) : ∃ q, IsArc src tag s T (e i) (e j) q := by
    apply orderedArc _ _ _ _ (e.strictMono hlt)
    exact hp.isClique (p.orderEmbOfFin_mem _ _) (p.orderEmbOfFin_mem _ _) (e.injective.ne hlt.ne)
  obtain ⟨a,ha⟩ := he (show (0:Fin 4)<1 by decide)
  obtain ⟨b,hb⟩ := he (show (0:Fin 4)<2 by decide)
  obtain ⟨d,hd⟩ := he (show (0:Fin 4)<3 by decide)
  obtain ⟨r,hr⟩ := he (show (1:Fin 4)<2 by decide)
  obtain ⟨s',hs'⟩ := he (show (1:Fin 4)<3 by decide)
  obtain ⟨t,ht⟩ := he (show (2:Fin 4)<3 by decide)
  have ⟨hab,har⟩ := typed_triangle src dst tag s T irr uniq hT ha hr hb
  have ⟨_,hbt⟩ := typed_triangle src dst tag s T irr uniq hT hb ht hd
  have ⟨_,hrt⟩ := typed_triangle src dst tag s T irr uniq hT hr ht hs'
  exact ne r (har.symm.trans ((congrArg dst hab).trans (hbt.trans hrt.symm)))
end Erdos595.Construction
