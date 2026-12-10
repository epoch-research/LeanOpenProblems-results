import Submission.Realization
import Submission.Reservoir

noncomputable section
open scoped Classical
namespace Erdos571
namespace WireRouter

variable {V : Type} {G : SimpleGraph V} {k : ℕ} (R : Router G k)

private abbrev Point := ↥R.X ⊕ ↥R.Y

/-- The tagged graph of links; the order in a router link is always left-to-right. -/
private def host : SimpleGraph (Point R) where
  Adj
    | .inl x, .inr y | .inr y, .inl x => (x.val, y.val) ∈ R.links
    | _, _ => False
  symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
  loopless := ⟨by rintro (x | y) <;> exact id⟩

/-- Tagging the ends of a link gives a bijection with the undirected host edges. -/
private theorem card_edges : (host R).edgeFinset.card = R.links.card := by
  classical
  symm
  let edge (p : V × V) (hp : p ∈ R.links) : Sym2 (Point R) :=
    s(.inl ⟨p.1, (R.ends p hp).1⟩, .inr ⟨p.2, (R.ends p hp).2⟩)
  apply Finset.card_bij edge
  · intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr ((host R).mem_edgeSet.mpr hp)
  · rintro ⟨x,y⟩ hp ⟨x',y'⟩ hp' hh
    simpa [edge, Sym2.eq_iff] using hh
  · intro e
    induction e using Sym2.ind with
    | _ v w =>
      intro he
      have ha := ((host R).mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases v with x | y <;> rcases w with x' | y'
      · exact False.elim ha
      · exact ⟨(x.val, y'.val), ha, rfl⟩
      · exact ⟨(x'.val, y.val), ha, Sym2.eq_swap⟩
      · exact False.elim ha

/-- Forgetting the tag still gives an embedding in the original graph. -/
private def vertex : Point R ↪ V where
  toFun := Sum.elim Subtype.val Subtype.val
  inj' := by
    have cross (x : ↥R.X) (y : ↥R.Y) (h : x.val = y.val) : False :=
      Finset.disjoint_left.mp R.sep (h ▸ x.property) y.property
    rintro (x | y) (x' | y') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (cross x y' h).elim
    · exact (cross x' y h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext h)

private theorem vertex_mem (z : Point R) : vertex R z ∈ R.X ∪ R.Y := by
  cases z with
  | inl x => exact Finset.mem_union_left _ x.property
  | inr y => exact Finset.mem_union_right _ y.property

private def anchor : Bool ↪ V where
  toFun b := if b then R.b else R.a
  inj' := by
    rintro (_ | _) (_ | _) h
    · rfl
    · exact (R.hAB h).elim
    · exact (R.hAB h.symm).elim
    · rfl

private theorem anchor_out (b : Bool) : anchor R b ∉ R.X ∪ R.Y := by
  cases b
  · exact R.outA
  · exact R.outB

private theorem anchor_mid (b : Bool) (p : ↥R.links) (j : Fin k) : anchor R b ≠ R.mid p j := by
  cases b
  · exact (R.outMid p j).1.symm
  · exact (R.outMid p j).2.1.symm

private theorem anchor_adj (z : Point R) : G.Adj (anchor R z.isRight) (vertex R z) := by
  cases z with
  | inl x => exact R.onX x.val x.property
  | inr y => exact R.onY y.val y.property

private theorem reverseChain {x y : V} {f : Fin k → V}
    (hf : (x :: (List.ofFn f ++ [y])).IsChain G.Adj) :
    (y :: (List.ofFn (fun j => f j.rev) ++ [x])).IsChain G.Adj := by
  have hlist : (List.ofFn f).reverse = List.ofFn (fun j => f j.rev) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_reverse, List.getElem_ofFn]
      congr 1
      apply Fin.ext
      simp [Nat.sub_sub, Nat.add_comm]
  have h := (List.isChain_reverse (R := G.Adj)).mpr (hf.imp (fun _ _ h => h.symm))
  simpa [List.reverse_cons, List.reverse_append, hlist] using h

/-- Read one router path from the requested source, reversing its slots if needed. -/
private theorem pathOfAdj (z w : Point R) (h : (host R).Adj z w) :
    ∃ (p : ↥R.links) (σ : Equiv.Perm (Fin k)),
      s(vertex R z, vertex R w) = s(p.val.1, p.val.2) ∧
      (vertex R z :: (List.ofFn (fun j => R.mid p (σ j)) ++ [vertex R w])).IsChain G.Adj := by
  rcases z with x | y <;> rcases w with x' | y'
  · exact False.elim h
  · let p : ↥R.links := ⟨(x.val, y'.val), h⟩
    exact ⟨p, Equiv.refl _, rfl, R.chain p⟩
  · let p : ↥R.links := ⟨(x'.val, y.val), h⟩
    exact ⟨p, Fin.revPerm, Sym2.eq_swap, reverseChain (R.chain p)⟩
  · exact False.elim h

private abbrev src (P : Template) {t : ℕ} (q : Fin t × P.E) := P.lift q.1 (P.src q.2)
private abbrev dst (P : Template) {t : ℕ} (q : Fin t × P.E) := P.lift q.1 (P.dst q.2)

/-- Forgetting the indices determines the template edge. A nonroot end of that
edge then determines its copy index. -/
private theorem cleanEdge_injective (P : Template) (t : ℕ) :
    Function.Injective (fun q : Fin t × P.E => s(src P q, dst P q)) := by
  rintro ⟨i,e⟩ ⟨i',e'⟩ h
  change s(P.lift i (P.src e), P.lift i (P.dst e)) = s(P.lift i' (P.src e'), P.lift i' (P.dst e')) at h
  have he : e = e' := P.uniq (by
    simpa only [Sym2.map_mk, Template.forget_lift] using congrArg (Sym2.map P.forget) h)
  subst e'
  rcases Sym2.eq_iff.mp h with hab | hab
  · suffices i = i' from Prod.ext this rfl
    have recover {v : P.R ⊕ P.U} (hv : ∃ u, v = Sum.inr u) (hij : P.lift i v = P.lift i' v) : i = i' := by
      obtain ⟨u,rfl⟩ := hv
      exact (Prod.mk_inj.mp (Sum.inr.inj hij)).1
    exact (P.independent e).elim (fun h => recover h hab.1) (fun h => recover h hab.2)
  · have hsd : P.src e = P.dst e := by simpa only [Template.forget_lift] using congrArg P.forget hab.1
    exact (P.proper e (congrArg P.col hsd)).elim

/-- A placement in the link graph with a global alignment of sides gives a wiring. -/
private theorem assemble {P : Template} {t : ℕ} (f : P.V t ↪ Point R)
    (hedge : ∀ i e, (host R).Adj (f (P.lift i (P.src e))) (f (P.lift i (P.dst e))))
    (g : Bool ↪ Bool) (hside : ∀ v, (f v).isRight = g (P.col (P.forget v))) :
    Nonempty (Wiring P t k G) := by
  let old := f.trans (vertex R)
  choose link perm hpair hpath using fun q : Fin t × P.E => pathOfAdj R _ _ (hedge q.1 q.2)
  have hlink : Function.Injective link := by
    intro q q' heq
    apply cleanEdge_injective P t
    apply Sym2.map.injective old.injective
    exact (hpair q).trans ((congrArg (fun p : ↥R.links => s(p.val.1, p.val.2)) heq).trans (hpair q').symm)
  let mid : ((Fin t × P.E) × Fin k) ↪ V := {
    toFun := fun q => R.mid (link q.1) (perm q.1 q.2)
    inj' := by
      rintro ⟨q,j⟩ ⟨q',j'⟩ h
      have hp : (link q, perm q j) = (link q', perm q' j') := R.privateMid h
      have hq := hlink (Prod.mk_inj.mp hp).1
      subst q'
      exact Prod.ext rfl ((perm q).injective (Prod.mk_inj.mp hp).2) }
  exact ⟨{
    pole := g.trans (anchor R)
    old := old
    mid := mid
    pole_old := fun b v h => anchor_out R (g b) (h.symm ▸ vertex_mem R (f v))
    pole_mid := fun b q => anchor_mid R (g b) (link q.1) (perm q.1 q.2)
    old_mid := by
      intro v q h
      have hm : mid q ∈ R.X ∪ R.Y := h ▸ vertex_mem R (f v)
      exact (R.outMid (link q.1) (perm q.1 q.2)).2.2 hm
    attach := by
      intro v
      change G.Adj (anchor R (g (P.col (P.forget v)))) (vertex R (f v))
      rw [← hside v]
      exact anchor_adj R (f v)
    chain := fun i e => hpath (i,e) }⟩

end WireRouter
open WireRouter

theorem wire_full {P : Template} {t k : ℕ} {V : Type} {G : SimpleGraph V} (R : Router G k)
    (h : FullRouter R (Fintype.card (P.V t))) : Nonempty (Wiring P t k G) := by
  classical
  obtain ⟨hX, hY, hL⟩ := h
  rw [← Fintype.card_coe R.X] at hX
  rw [← Fintype.card_coe R.Y] at hY
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le hX
  obtain ⟨y⟩ := Function.Embedding.nonempty_of_card_le hY
  let place (v : P.V t) : Point R := if P.col (P.forget v) then .inr (y v) else .inl (x v)
  have side (v) : (place v).isRight = P.col (P.forget v) := by
    cases hc : P.col (P.forget v) <;> simp [place, hc]
  have hinj : Function.Injective place := by
    intro u v huv
    cases hu : P.col (P.forget u) <;> cases hv : P.col (P.forget v) <;> simp_all [place]
  have complete (v w : Point R) (hne : v.isRight ≠ w.isRight) : (host R).Adj v w := by
    cases v <;> cases w <;> simp_all [host]
  refine assemble R (P := P) ⟨place, hinj⟩ ?_ (Function.Embedding.refl Bool) side
  intro i e
  apply complete
  change (place _).isRight ≠ (place _).isRight
  simpa only [side, Template.forget_lift] using P.proper e

theorem wire_dense {P : Template} {t k : ℕ} {V : Type} {G : SimpleGraph V} (R : Router G k)
    {β C : ℝ} (h : AtScale P t β C)
    (he : C * ((R.X.card + R.Y.card : ℕ) : ℝ)^(1+β) < R.links.card) : Nonempty (Wiring P t k G) := by
  classical
  have hV : Fintype.card (Point R) = R.X.card + R.Y.card := by simp [Point]
  obtain ⟨F⟩ := h (host R) (by rwa [hV, card_edges])
  have proper (v w : Point R) (ha : (host R).Adj v w) : v.isRight ≠ w.isRight := by
    cases v <;> cases w <;> simp_all [host]
  obtain ⟨g, hg, hside⟩ := F.recolor Sum.isRight proper
  exact assemble R F.f F.mapEdge ⟨g,hg⟩ hside

end Erdos571
