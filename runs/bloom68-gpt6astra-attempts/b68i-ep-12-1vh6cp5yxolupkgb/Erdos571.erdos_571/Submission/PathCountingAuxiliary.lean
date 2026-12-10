import Submission.PathCountingPacking

/-! The packed auxiliary graph and its collision-free lifting property. -/

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan.PathCounting

open Finset SimpleGraph
attribute [local instance] Classical.propDecidable

/-- A finite family of middle paths satisfying exactly the separation properties
needed by the auxiliary-graph argument. -/
structure PackedPathSystem {W : Type*} (G : SimpleGraph W) (k : ℕ) (u v : W) (E : Type*) where
  path : E → OrderedPath G k
  pair_injective : Function.Injective (fun e => ((path e).first, (path e).last))
  interior_injective : Function.Injective (fun ei : E × Fin (k - 1) => (path ei.1).interior ei.2)
  left_ne_right : ∀ e f, (path e).first ≠ (path f).last
  interior_ne_endpoints : ∀ e f i,
    (path e).interior i ≠ (path f).first ∧ (path e).interior i ≠ (path f).last
  apex_avoid : ∀ e i, path e i ≠ u ∧ path e i ≠ v
  left_adj : ∀ e, G.Adj u (path e).first
  right_adj : ∀ e, G.Adj v (path e).last
  apex_ne : u ≠ v

namespace PackedPathSystem

variable {W E : Type*} [Fintype E] [DecidableEq W] {G : SimpleGraph W} {k : ℕ} {u v : W}

noncomputable def leftSet (P : PackedPathSystem G k u v E) : Finset W :=
  univ.image (fun e => (P.path e).first)

noncomputable def rightSet (P : PackedPathSystem G k u v E) : Finset W :=
  univ.image (fun e => (P.path e).last)

abbrev AuxVertex (P : PackedPathSystem G k u v E) := P.leftSet ⊕ P.rightSet

def auxAdj (P : PackedPathSystem G k u v E) : P.AuxVertex → P.AuxVertex → Prop
  | .inl x, .inr y => ∃ e, (P.path e).first = x.val ∧ (P.path e).last = y.val
  | .inr y, .inl x => ∃ e, (P.path e).first = x.val ∧ (P.path e).last = y.val
  | _, _ => False

def auxiliary (P : PackedPathSystem G k u v E) : SimpleGraph P.AuxVertex where
  Adj := P.auxAdj
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact not_false⟩

def auxColor (P : PackedPathSystem G k u v E) : P.AuxVertex → Bool
  | .inl _ => false
  | .inr _ => true

def hostMap (P : PackedPathSystem G k u v E) : P.AuxVertex → W
  | .inl x => x.val
  | .inr y => y.val

theorem auxColor_proper (P : PackedPathSystem G k u v E) :
    Turan.ProperBoolColor P.auxiliary P.auxColor := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [auxiliary, auxAdj, auxColor]

theorem hostMap_injective (P : PackedPathSystem G k u v E) : Function.Injective P.hostMap := by
  intro x y hh
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (Subtype.ext hh)
    | inr y =>
      obtain ⟨e, _, he⟩ := mem_image.mp x.property
      obtain ⟨f, _, hf⟩ := mem_image.mp y.property
      exact False.elim (P.left_ne_right e f (he.trans (hh.trans hf.symm)))
  | inr x =>
    cases y with
    | inl y =>
      obtain ⟨e, _, he⟩ := mem_image.mp y.property
      obtain ⟨f, _, hf⟩ := mem_image.mp x.property
      exact False.elim (P.left_ne_right e f (he.trans (hh.symm.trans hf.symm)))
    | inr y => exact congrArg Sum.inr (Subtype.ext hh)

theorem map_is_endpoint (P : PackedPathSystem G k u v E) (x : P.AuxVertex) :
    ∃ e, P.hostMap x = (P.path e).first ∨ P.hostMap x = (P.path e).last := by
  cases x with
  | inl x => obtain ⟨e, _, he⟩ := mem_image.mp x.property; exact ⟨e, Or.inl he.symm⟩
  | inr x => obtain ⟨e, _, he⟩ := mem_image.mp x.property; exact ⟨e, Or.inr he.symm⟩

theorem map_ne_apices (P : PackedPathSystem G k u v E) (x : P.AuxVertex) :
    P.hostMap x ≠ u ∧ P.hostMap x ≠ v := by
  obtain ⟨e, hx | hx⟩ := P.map_is_endpoint x
  · rw [hx]; exact P.apex_avoid e 0
  · rw [hx]; exact P.apex_avoid e (Fin.last _)

theorem interior_ne_map (P : PackedPathSystem G k u v E) (e : E) (i : Fin (k - 1))
    (x : P.AuxVertex) : (P.path e).interior i ≠ P.hostMap x := by
  obtain ⟨f, hx | hx⟩ := P.map_is_endpoint x
  · rw [hx]; exact (P.interior_ne_endpoints e f i).1
  · rw [hx]; exact (P.interior_ne_endpoints e f i).2

theorem map_left_adj (P : PackedPathSystem G k u v E) (x : P.AuxVertex)
    (hx : P.auxColor x = false) : G.Adj u (P.hostMap x) := by
  cases x with
  | inl x =>
    obtain ⟨e, _, he⟩ := mem_image.mp x.property
    simpa [hostMap, ← he] using P.left_adj e
  | inr y => simp [auxColor] at hx

theorem map_right_adj (P : PackedPathSystem G k u v E) (x : P.AuxVertex)
    (hx : P.auxColor x = true) : G.Adj v (P.hostMap x) := by
  cases x with
  | inl x => simp [auxColor] at hx
  | inr y =>
    obtain ⟨e, _, he⟩ := mem_image.mp y.property
    simpa [hostMap, ← he] using P.right_adj e

theorem forward_path_of_adj (P : PackedPathSystem G k u v E) (x y : P.AuxVertex)
    (hxy : P.auxiliary.Adj x y) (hx : P.auxColor x = false) (hy : P.auxColor y = true) :
    ∃ e, (P.path e).first = P.hostMap x ∧ (P.path e).last = P.hostMap y := by
  cases x <;> cases y <;> simp_all [auxiliary, auxAdj, auxColor, hostMap]

/-- Distinct middle endpoint pairs give distinct genuine edges of the auxiliary graph. -/
theorem card_le_auxiliary_edges (P : PackedPathSystem G k u v E) :
    Fintype.card E ≤ P.auxiliary.edgeFinset.card := by
  classical
  let f : E → P.auxiliary.edgeSet := fun e =>
    ⟨s(Sum.inl ⟨(P.path e).first, mem_image_of_mem _ (mem_univ e)⟩,
       Sum.inr ⟨(P.path e).last, mem_image_of_mem _ (mem_univ e)⟩),
      ⟨e, rfl, rfl⟩⟩
  rw [← SimpleGraph.card_edgeSet]
  apply Fintype.card_le_of_injective f
  intro e e' hh
  have hs := Sym2.eq_iff.mp (congrArg Subtype.val hh)
  rcases hs with ⟨hx, hy⟩ | ⟨hx, _⟩
  · apply P.pair_injective
    exact Prod.ext (congrArg Subtype.val (Sum.inl.inj hx)) (congrArg Subtype.val (Sum.inr.inj hy))
  · cases hx

theorem card_auxVertex_le {Δ : ℕ} [Fintype W] [DecidableRel G.Adj]
    (P : PackedPathSystem G k u v E) (hΔ : ∀ x, G.degree x ≤ Δ) :
    Fintype.card P.AuxVertex ≤ 2 * Δ := by
  classical
  have hl : P.leftSet.card ≤ Δ := by
    apply le_trans (Finset.card_le_card ?_) (hΔ u)
    intro x hx
    obtain ⟨e, _, rfl⟩ := mem_image.mp hx
    exact (G.mem_neighborFinset _ _).mpr (P.left_adj e)
  have hr : P.rightSet.card ≤ Δ := by
    apply le_trans (Finset.card_le_card ?_) (hΔ v)
    intro x hx
    obtain ⟨e, _, rfl⟩ := mem_image.mp hx
    exact (G.mem_neighborFinset _ _).mpr (P.right_adj e)
  simp only [AuxVertex, Fintype.card_sum, Fintype.card_coe]
  omega

end PackedPathSystem

/-- Choosing distinct labelled paths from a separated family gives the shared
subdivision model. Label injectivity follows from injectivity of old vertices. -/
theorem lift_selected_paths {V W E : Type*} [DecidableEq W]
    (B : SimpleGraph V) (c : V → Bool) (k : ℕ) (G : SimpleGraph W)
    (hc : Turan.ProperBoolColor B c) (hk : 1 ≤ k)
    (paths : E → OrderedPath G k) (old : V → W) (apex : Bool → W)
    (hold : Function.Injective old) (hapex : Function.Injective apex)
    (hne : ∀ x b, old x ≠ apex b)
    (hadj : ∀ x, G.Adj (apex (c x)) (old x))
    (hinside : Function.Injective (fun ei : E × Fin (k - 1) => (paths ei.1).interior ei.2))
    (hOld : ∀ e i x, (paths e).interior i ≠ old x)
    (hApex : ∀ e i b, (paths e).interior i ≠ apex b)
    (havailable : ∀ e : Turan.OrientedEdge B c,
      ∃ t, (paths t).first = old e.val.1 ∧ (paths t).last = old e.val.2) :
    Turan.UniversalApexSubdivision B c k ⊑ G := by
  classical
  choose label hlabel using havailable
  have hinj : Function.Injective label := by
    intro e e' hh
    apply Subtype.ext
    apply Prod.ext
    · apply hold
      exact (hlabel e).1.symm.trans (hh ▸ (hlabel e').1)
    · apply hold
      exact (hlabel e).2.symm.trans (hh ▸ (hlabel e').2)
  apply SubdivisionModel.isContained (hc := hc) (hk := hk)
  exact {
    apex := apex
    old := old
    path := fun e => paths (label e)
    apex_injective := hapex
    old_injective := hold
    old_ne_apex := hne
    path_first := fun e => (hlabel e).1
    path_last := fun e => (hlabel e).2
    interior_ne_old := fun e i x => hOld (label e) i x
    interior_ne_apex := fun e i b => hApex (label e) i b
    interior_injective := by
      intro ei ei' hh
      have he : (label ei.1, ei.2) = (label ei'.1, ei'.2) := hinside hh
      have he₁ : label ei.1 = label ei'.1 := congrArg (fun z : E × Fin (k - 1) => z.1) he
      have he₂ : ei.2 = ei'.2 := congrArg (fun z : E × Fin (k - 1) => z.2) he
      exact Prod.ext (hinj he₁) he₂
    apex_adj := fun x _ => hadj x }

/-- Reversing every packed path preserves injectivity of the complete interior labelling. -/
theorem reverse_path_interior {W : Type*} [DecidableEq W] {G : SimpleGraph W} {k : ℕ}
    (p : OrderedPath G k) (i : Fin (k - 1)) : p.reverse.interior i = p.interior i.rev := by
  apply congrArg p
  apply Fin.ext
  dsimp [OrderedPath.interior, OrderedPath.reverse]
  omega

namespace PackedPathSystem

variable {W E : Type*} [Fintype E] [DecidableEq W] {G : SimpleGraph W} {k : ℕ} {u v : W}

/-- A connected copy in the auxiliary graph lifts, respecting the prescribed
bipartition up to one global reversal (which swaps the two apices). -/
theorem lift_copy {V : Type*} (B : SimpleGraph V) (c : V → Bool)
    (hc : Turan.ProperBoolColor B c) (hconn : B.Connected) (hk : 1 ≤ k)
    (P : PackedPathSystem G k u v E) (f : SimpleGraph.Copy B P.auxiliary) :
    Turan.UniversalApexSubdivision B c k ⊑ G := by
  classical
  let old := fun x => P.hostMap (f x)
  have hold : Function.Injective old := P.hostMap_injective.comp f.injective
  have hcol : Turan.ProperBoolColor B (fun x => P.auxColor (f x)) := by
    intro x y hxy
    exact P.auxColor_proper (f.toHom.map_rel' hxy)
  rcases Turan.properBoolColor_eq_or_complement hconn hc hcol with hcol | hcol
  · let apex : Bool → W := fun b => if b = false then u else v
    have ha : Function.Injective apex := by
      intro b b' hh
      have hne := P.apex_ne
      have hne' := P.apex_ne.symm
      cases b <;> cases b' <;> simp_all [apex]
    apply lift_selected_paths B c k G hc hk P.path old apex hold ha
    · intro x b
      cases b
      · simpa [apex] using (P.map_ne_apices (f x)).1
      · simpa [apex] using (P.map_ne_apices (f x)).2
    · intro x
      cases hx : c x
      · simpa [apex] using P.map_left_adj (f x) (by simpa [hx] using hcol x)
      · simpa [apex] using P.map_right_adj (f x) (by simpa [hx] using hcol x)
    · exact P.interior_injective
    · exact fun e i x => P.interior_ne_map e i (f x)
    · intro e i b
      cases b
      · simpa [apex, OrderedPath.interior] using (P.apex_avoid e ⟨i.val + 1, by omega⟩).1
      · simpa [apex, OrderedPath.interior] using (P.apex_avoid e ⟨i.val + 1, by omega⟩).2
    · intro e
      exact P.forward_path_of_adj (f e.val.1) (f e.val.2) (f.toHom.map_rel' e.property.1)
        ((hcol _).trans e.property.2.1) ((hcol _).trans e.property.2.2)
  · let apex : Bool → W := fun b => if b = false then v else u
    have ha : Function.Injective apex := by
      intro b b' hh
      have hne := P.apex_ne
      have hne' := P.apex_ne.symm
      cases b <;> cases b' <;> simp_all [apex]
    apply lift_selected_paths B c k G hc hk (fun e => (P.path e).reverse) old apex hold ha
    · intro x b
      cases b
      · simpa [apex] using (P.map_ne_apices (f x)).2
      · simpa [apex] using (P.map_ne_apices (f x)).1
    · intro x
      cases hx : c x
      · simpa [apex] using P.map_right_adj (f x) (by simpa [hx] using hcol x)
      · simpa [apex] using P.map_left_adj (f x) (by simpa [hx] using hcol x)
    · intro ei ei' hh
      simp only [reverse_path_interior] at hh
      have he : (ei.1, ei.2.rev) = (ei'.1, ei'.2.rev) := P.interior_injective hh
      have he₁ := (Prod.mk.inj he).1
      have he₂ := (Prod.mk.inj he).2
      exact Prod.ext he₁ (Fin.rev_injective he₂)
    · intro e i x
      rw [reverse_path_interior]
      exact P.interior_ne_map e i.rev (f x)
    · intro e i b
      rw [reverse_path_interior]
      cases b
      · simpa [apex, OrderedPath.interior] using (P.apex_avoid e ⟨i.rev.val + 1, by omega⟩).2
      · simpa [apex, OrderedPath.interior] using (P.apex_avoid e ⟨i.rev.val + 1, by omega⟩).1
    · intro e
      obtain ⟨t, ht⟩ := P.forward_path_of_adj (f e.val.2) (f e.val.1)
        (f.toHom.map_rel' e.property.1.symm)
        (by rw [hcol, e.property.2.2]; rfl) (by rw [hcol, e.property.2.1]; rfl)
      exact ⟨t, by simpa using ht.2, by simpa using ht.1⟩

/-- Hence an excluded universal-apex subdivision forces the packed auxiliary
graph to be `B`-free, and its number of labelled paths obeys the extremal bound. -/
theorem card_le_extremal {V : Type*} (B : SimpleGraph V) (c : V → Bool)
    (hc : Turan.ProperBoolColor B c) (hconn : B.Connected) (hk : 1 ≤ k)
    (P : PackedPathSystem G k u v E)
    (hfree : (Turan.UniversalApexSubdivision B c k).Free G) :
    Fintype.card E ≤ extremalNumber (Fintype.card P.AuxVertex) B := by
  classical
  apply P.card_le_auxiliary_edges.trans
  apply SimpleGraph.card_edgeFinset_le_extremalNumber
  rintro ⟨f⟩
  exact hfree (P.lift_copy B c hc hconn hk f)

end PackedPathSystem
end Turan.PathCounting
