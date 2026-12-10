import Submission.Combo

/-! # A clique bound for a tagged two-level branch graph -/
namespace Erdos595.Flag
open SimpleGraph

abbrev Sp {Q W : Type} [LinearOrder Q] [LinearOrder W] (x y : Q → W) (q : Q) :=
  Comb.SplitAt (K := fun _ : Q ↦ W) (fun _ ↦ (· < ·)) x y q

private lemma sp_uniq {Q W : Type} [LinearOrder Q] [LinearOrder W] {x y : Q → W} {a b : Q}
    (h : Sp x y a) (h' : Sp x y b) : a=b := by
  rcases lt_trichotomy a b with hab | he | hba
  · exact (h.arc.ne (h'.eq_prior _ hab)).elim
  · exact he
  · exact (h'.arc.ne (h.eq_prior _ hba)).elim

private lemma sp_comp {Q W : Type} [LinearOrder Q] [LinearOrder W] {x y z : Q → W} {a b : Q}
    (h : Sp x y a) (h' : Sp y z b) : Sp x z (min a b) := by
  refine ⟨fun j hj ↦ (h.eq_prior j (lt_min_iff.mp hj).1).trans (h'.eq_prior j (lt_min_iff.mp hj).2), ?_⟩
  rcases lt_trichotomy a b with hl | he | hg
  · rw [min_eq_left hl.le, ← h'.eq_prior a hl]; exact h.arc
  · subst b; simpa using h.arc.trans h'.arc
  · rw [min_eq_right hg.le, h.eq_prior b hg]; exact h'.arc

private lemma sp_asymm {Q W : Type} [LinearOrder Q] [LinearOrder W] {x y : Q → W} {a b : Q}
    (h : Sp x y a) (h' : Sp y x b) : False := (lt_irrefl _ (sp_comp h h').arc)

structure Labels (Q I F : Type*) [LinearOrder I] where
  src : Q → I
  dst : Q → I
  root : Q → F
  cap : Q → Set F
  tag : F → F → I → Prop
  tag_unique : ∀ {x y i j}, tag x y i → tag x y j → i=j
  tag_ne : ∀ {x y i}, tag x y i → x ≠ y

namespace Labels
variable {Q I F W : Type} [LinearOrder I] [LinearOrder Q] [LinearOrder W] (D : Labels Q I F)

abbrev V (Q F W : Type) := (Q → W) × F

structure At (x y : V Q F W) (q : Q) : Prop where
  split : Sp x.1 y.1 q
  lt : D.src q < D.dst q
  valid : ∀ f ∈ D.cap q, ∀ g ∈ D.cap q, f ≠ g → D.tag f g (D.dst q)
  initial : x.2 = D.root q
  terminal : y.2 ∈ D.cap q
  label : D.tag x.2 y.2 (D.src q)

abbrev Arc (x y : V Q F W) := ∃ q, D.At x y q

def graph : SimpleGraph (V Q F W) where
  Adj x y := D.Arc x y ∨ D.Arc y x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨i,h⟩|⟨i,h⟩ <;> exact lt_irrefl _ h.split.arc⟩

private theorem tri {x y z : V Q F W} {a b d : Q}
    (xy : D.At x y a) (yz : D.At y z b) (xz : D.At x z d) : d=a ∧ D.src b=D.dst a := by
  have hd := sp_uniq xz.split (sp_comp xy.split yz.split)
  have hab : a < b := by
    by_contra! h
    rw [min_eq_right h] at hd
    subst d
    exact D.tag_ne xy.label (xz.initial.trans yz.initial.symm)
  rw [min_eq_left hab.le] at hd
  subst d
  exact ⟨rfl, D.tag_unique yz.label
    (xy.valid _ xy.terminal _ xz.terminal (D.tag_ne yz.label))⟩

private theorem trans_four {x y z w : V Q F W} (xy : D.Arc x y) (xz : D.Arc x z)
    (xw : D.Arc x w) (yz : D.Arc y z) (yw : D.Arc y w) (zw : D.Arc z w) : False := by
  obtain ⟨a,xy⟩ := xy
  obtain ⟨b,xz⟩ := xz
  obtain ⟨d,xw⟩ := xw
  obtain ⟨c,yz⟩ := yz
  obtain ⟨e,yw⟩ := yw
  obtain ⟨f,zw⟩ := zw
  obtain ⟨rfl,h₁⟩ := D.tri xy yz xz
  have h₂ := (D.tri xz zw xw).2
  have h₃ := (D.tri yz zw yw).2
  exact (lt_irrefl _ (h₃ ▸ h₂ ▸ h₁ ▸ yz.lt))

private lemma no_cycle {x y z : V Q F W} (xy : D.Arc x y) (yz : D.Arc y z) (zx : D.Arc z x) : False := by
  obtain ⟨_,h₁⟩ := xy
  obtain ⟨_,h₂⟩ := yz
  obtain ⟨_,h₃⟩ := zx
  exact sp_asymm (sp_comp h₁.split h₂.split) h₃.split

private lemma clique4 {P : Type*} {R : P → P → Prop}
    (tri : ∀ {x y z}, R x y → R y z → R z x → False)
    (quad : ∀ {x y z w}, R x y → R x z → R x w → R y z → R y w → R z w → False)
    {x y z w : P} (a : R x y ∨ R y x) (b : R x z ∨ R z x) (c : R x w ∨ R w x)
    (d : R y z ∨ R z y) (e : R y w ∨ R w y) (f : R z w ∨ R w z) : False := by
  grind

theorem no_four {x y z w : V Q F W} (xy : D.graph.Adj x y) (xz : D.graph.Adj x z)
    (xw : D.graph.Adj x w) (yz : D.graph.Adj y z) (yw : D.graph.Adj y w)
    (zw : D.graph.Adj z w) : False :=
  @clique4 (V Q F W) D.Arc (fun h g a ↦ D.no_cycle h g a)
    (fun a b c d e f ↦ D.trans_four a b c d e f) x y z w xy xz xw yz yw zw
end Labels
end Erdos595.Flag
