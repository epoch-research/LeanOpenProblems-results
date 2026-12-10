import Submission.ReservoirGraft

/-!
# Physical graft lifting and skipped layers

The conclusion is an injective `SimpleGraph.Copy` of the actual enlarged
`RootedGraph.power`. Every old vertex is preserved, the new nonport roots are
shared by all petals, and each new nonroot avoids *every* old vertex (including
the shared anchor and all other ports). No cross-port packing independence is
assumed. Host inclusions are actual injective graph homomorphisms, so unused
layers may be skipped by composition.
-/

noncomputable section
open scoped Classical

namespace Erdos571.Reservoir

open Finset SimpleGraph RootedGraph RootedPacking

variable {R N M A V W Z : Type*}

/-- Data at one anchor of a genuine reservoir layer. Freshness is outside the
*whole inner vertex set*, not merely outside its roots or the current copy. -/
structure AnchorReservoir {K : SimpleGraph W} {G : SimpleGraph V}
    (inc : Copy K G) (H : SimpleGraph (Option M ⊕ A)) (Q : ℕ) (x : W) where
  block : M → V
  injective : Function.Injective block
  fresh : ∀ m w, block m ≠ inc w
  ample : ∀ y, K.Adj x y → Ample H G (portRoots (inc y) block) Q

/-- Project a layer to a port-preserving, root/nonroot-preserving child
subpattern. Discarded roots and interiors are not retained or budgeted. -/
def AnchorReservoir.project {K : SimpleGraph W} {G : SimpleGraph V}
    {inc : Copy K G} {H : SimpleGraph (Option M ⊕ A)} {Q : ℕ} {x : W}
    (D : AnchorReservoir inc H Q x)
    {M' A' : Type*} {H' : SimpleGraph (Option M' ⊕ A')}
    (p : Copy H' H) (roots : M' → M) (interiors : A' → A)
    (hport : p (.inl none) = .inl none)
    (hroots : ∀ m, p (.inl (some m)) = .inl (some (roots m)))
    (hinteriors : ∀ a, p (.inr a) = .inr (interiors a)) :
    AnchorReservoir inc H' Q x := by
  have hinj : Function.Injective roots := by
    intro m n h
    have he : p (.inl (some m)) = p (.inl (some n)) := by rw [hroots, hroots, h]
    simpa using p.injective he
  refine ⟨fun m => D.block (roots m), D.injective.comp hinj,
    fun m w => D.fresh (roots m) w, ?_⟩
  intro y hxy
  apply ample_project p (Option.map roots) interiors ?_ hinteriors ?_ (D.ample y hxy)
  · intro r
    cases r with
    | none => exact hport
    | some m => exact hroots m
  · intro r
    cases r <;> rfl

/-- Lift from one common root block and physical packings at all old ports.
The budget is the order of the completed power, including its new shared roots.
Root independence is needed only for the old petal copies; no tree assumption
or terminal-role assumption is used. -/
theorem graft_lift [Fintype R] [Fintype N] [Fintype M] [Fintype A] [Nonempty A]
    {F : SimpleGraph (R ⊕ N)} {H : SimpleGraph (Option M ⊕ A)} {G : SimpleGraph V}
    (hF : RootsIndependent F) (y : N) {t Q : ℕ}
    (old : Copy (power F (Fin t)) G) (block : M → V)
    (hb : Function.Injective block)
    (hfresh : ∀ m v, block m ≠ old v)
    (hamp : ∀ i : Fin t, Ample H G (portRoots (old (.inr (i, y))) block) Q)
    (hQ : Fintype.card ((R ⊕ M) ⊕ (Fin t × (N ⊕ A))) ≤ Q) :
    ∃ enlarged : Copy (power (graft F H y) (Fin t)) G,
      (∀ v, enlarged (oldPowerVertex v) = old v) ∧
      (∀ m, enlarged (.inl (.inr m)) = block m) ∧
      ∀ i a v, enlarged (.inr (i, .inr a)) ≠ old v := by
  let S : Finset V := univ.image old
  have hS : S.card = Fintype.card (R ⊕ (Fin t × N)) := by
    change (univ.image (fun v => old v)).card = _
    rw [Finset.card_image_of_injective (f := (fun v => old v)) _ old.injective, Finset.card_univ]
  have hbudget : S.card + t * Fintype.card A ≤ Q := by
    rw [card_graft_power, Fintype.card_fin] at hQ
    omega
  obtain ⟨c, hc, hd, havoid⟩ := select_reservoirs
    (fun i : Fin t => portRoots (old (.inr (i, y))) block) hamp S hbudget
  have hsep (i : Fin t) (v : R ⊕ (Fin t × N)) (a : A) : old v ≠ c i (.inr a) := by
    intro he
    apply Set.disjoint_left.mp (havoid i) ⟨a, rfl⟩
    change c i (.inr a) ∈ S
    rw [← he]
    exact Finset.mem_image.mpr ⟨v, mem_univ _, rfl⟩
  let petals (i : Fin t) : Copy (graft F H y) G :=
    graftCopy y (old.comp (petalCopy F hF i)) block (c i) (hc i) hb
      (fun v m => (hfresh m (petalVertex i v)).symm)
      (fun v a => hsep i (petalVertex i v) a)
  let roots : R ⊕ M → V := Sum.elim (fun r => old (.inl r)) block
  have hroots : Function.Injective roots :=
    Sum.elim_injective.mpr ⟨old.injective.comp Sum.inl_injective, hb,
      fun r m => (hfresh m (.inl r)).symm⟩
  have hp : ∀ i, HasRoots (petals i) roots := by
    intro i r
    cases r <;> rfl
  have hpd : InternallyDisjoint petals := by
    apply (internallyDisjoint_iff _).mpr
    intro i j hij u v he
    rcases u with n | a <;> rcases v with k | b
    · change old (.inr (i, n)) = old (.inr (j, k)) at he
      exact hij (congrArg Prod.fst (Sum.inr_injective (old.injective he)))
    · exact hsep j (.inr (i, n)) b he
    · exact hsep i (.inr (j, k)) a he.symm
    · exact (internallyDisjoint_iff c).mp hd i j hij a b he
  refine ⟨glueCopy roots hroots petals hp hpd, ?_, ?_, ?_⟩
  · rintro (r | ⟨i, n⟩) <;> rfl
  · intro m
    rfl
  · intro i a v
    exact (hsep i v a).symm

/-- One anchored stage: all `t` old nonroot ports are adjacent to the same
old shared root. The old anchor is retained and is explicitly avoided by every
restored child nonroot, as is every other old target vertex. -/
theorem anchored_graft_lift [Fintype R] [Fintype N] [Fintype M] [Fintype A] [Nonempty A]
    {F : SimpleGraph (R ⊕ N)} {H : SimpleGraph (Option M ⊕ A)}
    {K : SimpleGraph W} {G : SimpleGraph V} (inc : Copy K G)
    (hF : RootsIndependent F) (r : R) (y : N) (hry : F.Adj (.inl r) (.inr y))
    {t Q : ℕ} (old : Copy (power F (Fin t)) K)
    (D : AnchorReservoir inc H Q (old (.inl r)))
    (hQ : Fintype.card ((R ⊕ M) ⊕ (Fin t × (N ⊕ A))) ≤ Q) :
    ∃ enlarged : Copy (power (graft F H y) (Fin t)) G,
      (∀ v, enlarged (oldPowerVertex v) = inc (old v)) ∧
      (∀ m, enlarged (.inl (.inr m)) = D.block m) ∧
      ∀ i a v, enlarged (.inr (i, .inr a)) ≠ inc (old v) := by
  apply graft_lift hF y (inc.comp old) D.block D.injective
    (fun m v => D.fresh m (old v)) ?_ hQ
  intro i
  apply D.ample (old (.inr (i, y)))
  exact old.toHom.map_rel (show (power F (Fin t)).Adj (.inl r) (.inr (i, y)) from hry)

/-- A fixed-root interface for iteration. All new shared root images are
known from the old root map and the stored block, before any child is selected.
Consequently later stages need reservoirs only at their actual planned anchors. -/
theorem AnchorReservoir.lift_rooted
    [Fintype R] [Fintype N] [Fintype M] [Fintype A] [Nonempty A]
    {F : SimpleGraph (R ⊕ N)} {H : SimpleGraph (Option M ⊕ A)}
    {K : SimpleGraph W} {G : SimpleGraph V} {inc : Copy K G}
    (hF : RootsIndependent F) (r : R) (y : N) (hry : F.Adj (.inl r) (.inr y))
    {t Q : ℕ} {w : R → W} (D : AnchorReservoir inc H Q (w r))
    (hQ : Fintype.card ((R ⊕ M) ⊕ (Fin t × (N ⊕ A))) ≤ Q)
    (hold : HasRootedPower F K w t) :
    HasRootedPower (graft F H y) G (Sum.elim (fun r => inc (w r)) D.block) t := by
  obtain ⟨old, hw⟩ := hold
  have hamp (i : Fin t) : Ample H G
      (portRoots (inc (old (.inr (i, y)))) D.block) Q := by
    apply D.ample
    rw [← hw r]
    exact old.toHom.map_rel (show (power F (Fin t)).Adj (.inl r) (.inr (i, y)) from hry)
  obtain ⟨new, hpres, hnew, _⟩ := graft_lift hF y (inc.comp old) D.block D.injective
    (fun m z => D.fresh m (old z)) hamp hQ
  refine ⟨new, ?_⟩
  rintro (r' | m)
  · exact (hpres (.inl r')).trans (congrArg inc (hw r'))
  · exact hnew m

/-- Any actual intermediate layers may be skipped: first include the current
power in the next used inner graph, then perform the anchored stage. -/
theorem anchored_graft_lift_skipping
    [Fintype R] [Fintype N] [Fintype M] [Fintype A] [Nonempty A]
    {F : SimpleGraph (R ⊕ N)} {H : SimpleGraph (Option M ⊕ A)}
    {K : SimpleGraph Z} {L : SimpleGraph W} {G : SimpleGraph V}
    (skip : Copy K L) (inc : Copy L G)
    (hF : RootsIndependent F) (r : R) (y : N) (hry : F.Adj (.inl r) (.inr y))
    {t Q : ℕ} (old : Copy (power F (Fin t)) K)
    (D : AnchorReservoir inc H Q (skip (old (.inl r))))
    (hQ : Fintype.card ((R ⊕ M) ⊕ (Fin t × (N ⊕ A))) ≤ Q) :
    ∃ enlarged : Copy (power (graft F H y) (Fin t)) G,
      (∀ v, enlarged (oldPowerVertex v) = inc (skip (old v))) ∧
      (∀ m, enlarged (.inl (.inr m)) = D.block m) ∧
      ∀ i a v, enlarged (.inr (i, .inr a)) ≠ inc (skip (old v)) :=
  anchored_graft_lift inc hF r y hry (skip.comp old) D hQ

/-- Convert a marked spanning subgraph and a positive-degree extraction into
exactly the reservoir data used by the lifting theorem. The sole orientation
condition says that edges out of this anchor have the recorded direction. -/
def anchorReservoir_of_marking
    {G J : SimpleGraph V} (o : EdgeOrientation G) (hJG : J ≤ G)
    {K : SimpleGraph W} (f : Copy K J) (hpos : ∀ w, ∃ z, K.Adj w z)
    {H : SimpleGraph (Option M ⊕ A)} {Q : ℕ} (Rblock : V → M → V)
    (hdec : ∀ e : G.edgeSet, J.Adj (o.anchor e) (o.port e) →
      Function.Injective (Rblock (o.anchor e)) ∧
      (∀ m v, ¬ J.Adj (Rblock (o.anchor e) m) v) ∧
      Ample H G (portRoots (o.port e) (Rblock (o.anchor e))) Q)
    (x : W)
    (horient : ∀ y, K.Adj x y → ∃ e : G.edgeSet, o.anchor e = f x ∧ o.port e = f y) :
    AnchorReservoir ((Copy.ofLE J G hJG).comp f) H Q x := by
  have hh : Function.Injective (Rblock (f x)) ∧
      ∀ m v, ¬ J.Adj (Rblock (f x) m) v := by
    obtain ⟨y, hxy⟩ := hpos x
    obtain ⟨e, he₁, he₂⟩ := horient y hxy
    have heJ : J.Adj (o.anchor e) (o.port e) := by
      rw [he₁, he₂]
      exact f.toHom.map_rel hxy
    obtain ⟨hinj, hi, _⟩ := hdec e heJ
    rw [he₁] at hinj hi
    exact ⟨hinj, hi⟩
  refine ⟨Rblock (f x), hh.1, ?_, ?_⟩
  · intro m w
    exact (isolated_avoids_copy f hpos (hh.2 m) w).symm
  · intro z hxz
    obtain ⟨e', he'₁, he'₂⟩ := horient z hxz
    have he'J : J.Adj (o.anchor e') (o.port e') := by
      rw [he'₁, he'₂]
      exact f.toHom.map_rel hxz
    have ha := (hdec e' he'J).2.2
    rw [he'₁, he'₂] at ha
    exact ha

end Erdos571.Reservoir
