import Submission.TemplateModel

/-! # Template drawings, bipartite upper bounds, and anchored subdivisions -/

noncomputable section
namespace Erdos571.Template
open Branch SimpleGraph

/-- The graph of a relation, on disjoint copies of its domain and codomain. -/
private def pairGraph {X Y : Type} (A : Finset (X × Y)) : SimpleGraph (X ⊕ Y) where
  Adj
    | .inl x, .inr y | .inr y, .inl x => (x, y) ∈ A
    | _, _ => False
  symm.symm u v := by cases u <;> cases v <;> exact id
  loopless.irrefl u := by cases u <;> exact id

open scoped Classical in
private theorem pairGraph_card {X Y : Type} [Fintype X] [Fintype Y] (A : Finset (X × Y)) :
    (pairGraph A).edgeFinset.card = A.card := by
  symm
  apply Finset.card_bij (fun p _ => s(.inl p.1, .inr p.2))
  · intro p hp
    exact mem_edgeFinset.mpr hp
  · intro p _ q _ he
    simpa [Sym2.eq_iff, Prod.ext_iff] using he
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      match u, v with
      | .inl x, .inr y => exact ⟨(x, y), he, rfl⟩
      | .inr y, .inl x => exact ⟨(x, y), he, Sym2.eq_swap⟩
      | .inl _, .inl _ | .inr _, .inr _ => exact False.elim he

/-- Factor an embedding whose image lies in the range of `i`. -/
private theorem factorEmbedding {D U V : Type} (f : D ↪ V) (i : U → V)
    (h : ∀ d, ∃ u, f d = i u) : ∃ g : D ↪ U, ∀ d, f d = i (g d) := by
  choose g hg using h
  refine ⟨⟨g, ?_⟩, hg⟩
  intro a b hab
  exact f.injective (by rw [hg a, hg b, hab])

/-- On a bipartite host the forcing bound gives a copy respecting the two parts,
possibly in reverse order, with the same constant. -/
theorem pattern_biUpper (T : Pattern) {t : ℕ} {z : ℝ}
    (hf : Forces (@T.L t) (@T.H t) (@T.sideT t) z) : Branch.BiUpper (@T.le t) (@T.re t) z := by
  classical
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, ?_⟩
  intro X Y _ _ A hA
  obtain ⟨f, hedge, hcolor⟩ := hC (pairGraph A) (by
    simpa only [pairGraph_card, Fintype.card_sum, Nat.cast_add] using hA)
  let L : T.LP t ↪ X ⊕ Y := (Function.Embedding.subtype _).trans f
  let R : T.RP t ↪ X ⊕ Y := (Function.Embedding.subtype _).trans f
  have hadj (e : T.Ed t) : (pairGraph A).Adj (L (T.le e)) (R (T.re e)) := hedge e
  have proper : ∀ u v, (pairGraph A).Adj u v → u.isRight ≠ v.isRight := by
    rintro (x | y) (x' | y') <;> simp [pairGraph]
  rcases hcolor Sum.isRight proper with hc | hc
  · obtain ⟨u, hu⟩ := factorEmbedding L Sum.inl (fun p =>
      Sum.isLeft_iff.mp (Sum.isRight_eq_false.mp ((hc p.val).trans p.property)))
    obtain ⟨v, hv⟩ := factorEmbedding R Sum.inr (fun q =>
      Sum.isRight_iff.mp ((hc q.val).trans q.property))
    refine Or.inl ⟨u, v, fun e => ?_⟩
    have he := hadj e
    rw [hu, hv] at he
    exact he
  · obtain ⟨u, hu⟩ := factorEmbedding L Sum.inr (fun p =>
      Sum.isRight_iff.mp ((hc p.val).trans (congrArg Bool.not p.property)))
    obtain ⟨v, hv⟩ := factorEmbedding R Sum.inl (fun q => Sum.isLeft_iff.mp
      (Sum.isRight_eq_false.mp ((hc q.val).trans (congrArg Bool.not q.property))))
    refine Or.inr ⟨u, v, fun e => ?_⟩
    have he := hadj e
    rw [hu, hv] at he
    exact he

/-- Forgetting the strand identifies the edge label; a nonroot endpoint
then identifies the strand. -/
theorem pattern_simple (T : Pattern) (t : ℕ) :
    Function.Injective (fun e : T.Ed t => (T.le e, T.re e)) := by
  rintro ⟨i, e⟩ ⟨j, d⟩ h
  have hl : T.liftV i (T.l e) = T.liftV j (T.l d) :=
    congrArg (fun p : T.LP t × T.RP t => p.1.val) h
  have hr : T.liftV i (T.r e) = T.liftV j (T.r d) :=
    congrArg (fun p : T.LP t × T.RP t => p.2.val) h
  have hed : e = d := T.simple (Prod.ext
    (by simpa only [Pattern.forget_lift] using congrArg (@T.forget t) hl)
    (by simpa only [Pattern.forget_lift] using congrArg (@T.forget t) hr))
  subst d
  suffices i = j by cases this; rfl
  rcases T.indep e with ⟨u, hu⟩ | ⟨u, hu⟩
  · simpa [Pattern.liftV, hu] using hl
  · simpa [Pattern.liftV, hu] using hr

/-- A proper coloring normalized to `true` at `.a` is the canonical coloring
on the whole book, including branch vertices not incident to an edge. -/
private theorem color_of_a {P Q E : Type} [Nonempty E] {l : E → P} {r : E → Q} {h : ℕ}
    {d : BV P Q E h → Bool} (hd : ∀ {x y}, BAdj l r h x y → d x ≠ d y)
    (ha : d .a = true) (x : BV P Q E h) : d x = bSide x := by
  have hleft (p : P) : d (.left p) = false := by
    simpa only [ha, Bool.not_true] using Bool.eq_not_of_ne (hd (BAdj.left p)).symm
  have hroute (e : E) (i : Fin (h+2)) : d (route l r e i) = decide (i.val % 2 = 1) := by
    induction i using Fin.induction with
    | zero => simpa [route] using hleft (l e)
    | succ i ih =>
      rw [Bool.eq_not_of_ne (hd (BAdj.step e i)).symm, ih]
      simp only [Fin.val_castSucc, Fin.val_succ, ← decide_not, decide_eq_decide]
      omega
  -- One route pins the color of `.b`, hence that of every right branch.
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hlast : d (.right (r e₀)) = decide ((h+1) % 2 = 1) := by
    simpa [route] using hroute e₀ (Fin.last (h+1))
  have hb : d .b = !decide ((h+1) % 2 = 1) := by
    rw [← hlast]
    exact Bool.eq_not_of_ne (hd (BAdj.right (r e₀)))
  cases x with
  | a => exact ha
  | b => exact hb
  | left p => exact hleft p
  | right q =>
    simpa only [hb, Bool.not_not, bSide] using Bool.eq_not_of_ne (hd (BAdj.right q)).symm
  | mid e i => simpa [route, bSide] using hroute e i.castSucc.succ

/-- Restrict an anchored embedding to a book subdivision, preserving its
adjacencies and its global alignment with every proper host coloring. -/
theorem bookSub_draw {P Q E S F V : Type} [Nonempty E] (G : SimpleGraph V)
    (l : E → P) (r : E → Q) (h : ℕ) (l' r' : F → S) (side : S → Bool)
    (sub : BookSub l r h l' r' side) (anc : Branch.Anchored G l r h) : Draw G l' r' side := by
  obtain ⟨u, hu, hside⟩ := sub
  obtain ⟨f, hl, hr, hs⟩ := anc
  have hadj {x y} (hxy : BAdj l r h x y) : G.Adj (f x) (f y) := by
    induction hxy with
    | left p => exact hl p
    | right q => exact hr q
    | step e i => exact hs e i
    | symm _ ih => exact ih.symm
  refine ⟨u.trans f, fun e => hadj (hu e), ?_⟩
  intro c hc
  let d (x : BV P Q E h) := c (f x)
  have hd {x y} (hxy : BAdj l r h x y) : d x ≠ d y := hc _ _ (hadj hxy)
  cases ha : d .a with
  | true => exact Or.inl fun v => (color_of_a hd ha (u v)).trans (hside v)
  | false =>
    have hd' {x y} (hxy : BAdj l r h x y) : (!d x) ≠ (!d y) :=
      fun he => hd hxy (Bool.not_inj he)
    have ha' : (!d .a) = true := by simp only [ha, Bool.not_false]
    right
    intro v
    change d (u v) = !(side v)
    have hv := (color_of_a (d := fun x => !(d x)) hd' ha' (u v)).trans (hside v)
    simpa only [Bool.not_not] using congrArg Bool.not hv

end Erdos571.Template
