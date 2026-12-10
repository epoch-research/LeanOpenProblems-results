import Submission.Packed

/-!
# Fitting a cap using packed paths

The auxiliary vertices are the two *used* endpoint layers of the central slices.
Every packed path gives one auxiliary edge. A colored fit in this graph tells us
both where to put the old vertices and in which direction to read the slices.
-/

namespace E571.Pat

variable {X : Type} {k : ℕ} {G : SimpleGraph X} {u v : X} {S : Finset (Seq X (k + 3))}

private def branchPos (k : ℕ) : Bool → Fin ((k + 3) + 1)
  | false => posA k
  | true => posB k

private def hubPos (k : ℕ) : Bool → Fin ((k + 3) + 1)
  | false => 0
  | true => Fin.last (k + 3)

private def hub (u v : X) : Bool → X
  | false => u
  | true => v

private theorem at_hub (hpack : Packed G k u v S) (p : ↥S) (b : Bool) :
    p.val (hubPos k b) = hub u v b := by
  cases b
  · exact hpack.first p.val p.property
  · exact hpack.last p.val p.property

private theorem spoke_adj (hpack : Packed G k u v S) (p : ↥S) (b : Bool) :
    G.Adj (hub u v b) (p.val (branchPos k b)) := by
  rw [← at_hub hpack p]
  cases b
  · exact (hpack.path p.val p.property).2 0
  · exact ((hpack.path p.val p.property).2 (Fin.last (k + 2))).symm

open scoped Classical in
private noncomputable def layer (S : Finset (Seq X (k + 3))) (b : Bool) : Finset X :=
  S.image (fun p => p (branchPos k b))

private abbrev AuxV (S : Finset (Seq X (k + 3))) := ↥(layer S false) ⊕ ↥(layer S true)

private def coord : AuxV S → X := Sum.elim Subtype.val Subtype.val

private def auxColor : AuxV S → Bool := Sum.elim (fun _ => false) (fun _ => true)

/-- The two tags distinguish disjoint sets even after projecting to the original host. -/
private theorem coord_injective (hpack : Packed G k u v S) :
    Function.Injective (coord (S := S)) := by
  classical
  apply Subtype.val_injective.sumElim Subtype.val_injective
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  have hij := congrArg Fin.val (hpack.sep p hp q hq (posA k) (posB k) h)
  change 1 = k + 2 at hij
  omega

private theorem coord_used (w : AuxV S) :
    ∃ p : ↥S, p.val (branchPos k (auxColor w)) = coord w := by
  classical
  cases w with
  | inl x | inr x =>
    obtain ⟨p, hp, hx⟩ := Finset.mem_image.mp x.property
    exact ⟨⟨p, hp⟩, hx⟩

open scoped Classical in
private def branch (p : ↥S) : Bool → AuxV S
  | false => .inl ⟨_, Finset.mem_image_of_mem (fun q => q (branchPos k false)) p.property⟩
  | true => .inr ⟨_, Finset.mem_image_of_mem (fun q => q (branchPos k true)) p.property⟩

private def auxEdge (p : ↥S) : Sym2 (AuxV S) := s(branch p false, branch p true)

private def auxGraph (S : Finset (Seq X (k + 3))) : SimpleGraph (AuxV S) :=
  SimpleGraph.fromEdgeSet (Set.range auxEdge)

private theorem aux_proper {a b : AuxV S} (h : (auxGraph S).Adj a b) :
    auxColor a ≠ auxColor b := by
  obtain ⟨p, hp⟩ := h.1
  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [auxColor, branch]

open scoped Classical in
private theorem card_aux [Fintype X] (hpack : Packed G k u v S) {D : ℕ}
    (hD : ∀ x, G.degree x ≤ D) : Fintype.card (AuxV S) ≤ 2 * D := by
  have bound (b : Bool) : (layer S b).card ≤ D := by
    have sub : layer S b ⊆ G.neighborFinset (hub u v b) := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (G.mem_neighborFinset _ _).mpr (spoke_adj hpack ⟨p, hp⟩ b)
    exact (Finset.card_le_card sub).trans (hD _)
  simpa only [AuxV, Fintype.card_sum, Fintype.card_coe, two_mul] using
    Nat.add_le_add (bound false) (bound true)

private theorem auxEdge_injective (hpack : Packed G k u v S) :
    Function.Injective (auxEdge (S := S)) := by
  intro p q h
  rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨hbad, _⟩
  · exact Subtype.ext (hpack.pair p.val p.property q.val q.property
      (congrArg coord ha) (congrArg coord hb))
  · cases hbad

private theorem aux_edgeCount (hpack : Packed G k u v S) : edgeCount (auxGraph S) = S.card := by
  classical
  have hedges : (auxGraph S).edgeFinset = Finset.univ.image auxEdge := by
    ext xy
    rw [SimpleGraph.mem_edgeFinset, auxGraph, SimpleGraph.edgeSet_fromEdgeSet]
    simp only [Set.mem_sdiff, Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · exact And.left
    · rintro ⟨p, rfl⟩
      refine ⟨⟨p, rfl⟩, fun h => ?_⟩
      cases (Sym2.mk_isDiag_iff.mp h : branch p false = branch p true)
  change (auxGraph S).edgeFinset.card = S.card
  rw [hedges, Finset.card_image_of_injective _ (auxEdge_injective hpack)]
  simp

/-- Recover the packed path representing each fitted edge. The start of *every*
edge is in layer `flip`, since the fit respects colors up to a single flip. -/
private theorem select_paths {P : Pat} (hb : P.Bip) (hsimp : P.Simple) (f : P.V ↪ AuxV S)
    (hf : ∀ e, (auxGraph S).Adj (f (P.l e)) (f (P.r e))) (flip : Bool)
    (hside : ∀ x, auxColor (f x) = (P.col x ^^ flip)) :
    ∃ pick : P.E ↪ ↥S, ∀ e,
      (pick e).val (branchPos k flip) = coord (f (P.start e)) ∧
      (pick e).val (branchPos k (!flip)) = coord (f (P.stop e)) := by
  choose pick hp using fun e => (hf e).1
  have hinj : Function.Injective pick := by
    intro e d hed
    apply hsimp
    apply Sym2.map.injective f.injective
    exact (hp e).symm.trans ((congrArg auxEdge hed).trans (hp d))
  refine ⟨⟨pick, hinj⟩, fun e => ?_⟩
  have hends : auxEdge (pick e) = s(f (P.start e), f (P.stop e)) := by
    rw [hp]
    cases hc : P.col (P.l e) <;> simp [start, stop, hc, Sym2.eq_swap]
  have hs : auxColor (f (P.start e)) = flip := by rw [hside, P.col_start hb, Bool.false_xor]
  rcases Sym2.eq_iff.mp hends with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
  · obtain rfl : flip = false := hs.symm.trans (congrArg auxColor ha.symm)
    exact ⟨congrArg coord ha, congrArg coord hb'⟩
  · obtain rfl : flip = true := hs.symm.trans (congrArg auxColor hb'.symm)
    exact ⟨congrArg coord hb', congrArg coord ha⟩

/-- The middle slice starts at 1, and is read backwards if the fit swaps the layers. -/
private def midPos (k : ℕ) (flip : Bool) (i : Fin ((k + 1) + 1)) : Fin ((k + 3) + 1) :=
  Seq.sliceIndex 1 (k + 1) (by omega) (if flip then i.rev else i)

private theorem midPos_val (k : ℕ) (flip : Bool) (i : Fin ((k + 1) + 1)) :
    (midPos k flip i).val = 1 + (if flip then i.rev else i).val := rfl

private theorem midPos_injective (k : ℕ) (flip : Bool) : Function.Injective (midPos k flip) := by
  let I := Seq.sliceIndex (n := k + 3) 1 (k + 1) (by omega)
  cases flip
  · exact I.injective
  · exact I.injective.comp Fin.rev_injective

private theorem mid_path {p : Seq X (k + 3)} (hp : Seq.path G p) (flip : Bool) :
    Seq.path G (fun i => p (midPos k flip i)) := by
  let mid := Seq.slice p 1 (k + 1) (by omega)
  have hm : Seq.path G mid := Seq.path_slice hp 1 (k + 1) (by omega)
  cases flip
  · exact hm
  · refine ⟨hm.1.comp Fin.rev_injective, fun i => ?_⟩
    change G.Adj (mid i.castSucc.rev) (mid i.succ.rev)
    simpa only [Fin.rev_castSucc, Fin.rev_succ] using (hm.2 i.rev).symm

private theorem midPos_ends (k : ℕ) (flip : Bool) :
    midPos k flip 0 = branchPos k flip ∧
      midPos k flip (Fin.last (k + 1)) = branchPos k (!flip) := by
  cases flip <;> constructor <;> apply Fin.ext <;>
    simp [midPos_val, branchPos, posA, posB] <;> omega

private theorem midPos_inner (flip : Bool) (j : Fin k) :
    1 < (midPos k flip j.succ.castSucc).val ∧ (midPos k flip j.succ.castSucc).val < k + 2 := by
  cases flip <;> simp [midPos_val, Fin.val_rev] <;> omega

private theorem branch_levels (k : ℕ) (b : Bool) :
    (branchPos k b).val = 1 ∨ (branchPos k b).val = k + 2 := by
  cases b <;> simp [branchPos, posA, posB]

private theorem hub_levels (k : ℕ) (b : Bool) :
    (hubPos k b).val = 0 ∨ (hubPos k b).val = k + 3 := by
  cases b <;> simp [hubPos]

private theorem hubPos_injective (k : ℕ) : Function.Injective (hubPos k) := by
  intro a b h
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp_all [hubPos]

open scoped Classical in
/-- If a simple bipartite pattern is forced in the small auxiliary graph of a
packed family, its cap fits in the original properly colored graph. -/
theorem cap_fits_of_packed (P : Pat) (k : ℕ) (hb : P.Bip) (he : Nonempty P.E)
    (hsimp : P.Simple) {X : Type} [Fintype X] (G : SimpleGraph X) (s : X → Bool)
    (hcol : ∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) (u v : X) (S : Finset (Seq X (k + 3)))
    (hpack : Packed G k u v S) (hS : S.Nonempty) (D : ℕ) (hD : ∀ x, G.degree x ≤ D)
    (hforce : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (c : W → Bool),
      (∀ ⦃x y⦄, H.Adj x y → c x ≠ c y) → Fintype.card W ≤ 2 * D →
      S.card ≤ edgeCount H → P.Fits H c) : (P.cap k).Fits G s := by
  classical
  obtain ⟨f, hf, hcolor⟩ := hforce (AuxV S) (auxGraph S) auxColor
    (fun ⦃_ _⦄ h => aux_proper h) (card_aux hpack hD) (aux_edgeCount hpack).ge
  obtain ⟨flip, hside⟩ : ∃ flip : Bool, ∀ x, auxColor (f x) = (P.col x ^^ flip) := by
    rcases hcolor with h | h
    · exact ⟨false, fun x => by simpa only [Bool.xor_false] using h x⟩
    · exact ⟨true, fun x => by simpa only [Bool.xor_true] using h x⟩
  obtain ⟨pick, hpick⟩ := select_paths hb hsimp f hf flip hside
  let old (x : P.V) := coord (f x)
  let hubs (b : Bool) := hub u v (b ^^ flip)
  let paths (e : P.E) : Seq X (k + 1) := fun i => (pick e).val (midPos k flip i)
  have old_rep (x : P.V) : ∃ p : ↥S, p.val (branchPos k (P.col x ^^ flip)) = old x := by
    simpa only [hside] using coord_used (f x)
  -- Any one packed path witnesses the positions of both hubs.
  obtain ⟨p₀⟩ := hS.coe_sort
  have hub_rep (b : Bool) : p₀.val (hubPos k (b ^^ flip)) = hubs b := at_hub hpack p₀ _
  have apart {p q : ↥S} {i j : Fin ((k + 3) + 1)} (hij : i.val ≠ j.val) : p.val i ≠ q.val j :=
    fun h => hij (congrArg Fin.val (hpack.sep _ p.property _ q.property i j h))
  refine P.cap_fits_paths k hb he old hubs paths ((coord_injective hpack).comp f.injective) ?_
    (fun e => mid_path (hpack.path _ (pick e).property) flip) ?_ ?_ ?_ ?_
    (Set.disjoint_range_iff.mpr ?_) (Set.disjoint_range_iff.mpr ?_)
    (Set.disjoint_range_iff.mpr ?_) hcol
  · intro a b hab
    have hij := (hpack.path _ p₀.property).1 ((hub_rep a).trans (hab.trans (hub_rep b).symm))
    exact Bool.xor_left_inj.mp (hubPos_injective k hij)
  · intro e
    exact (congrArg (pick e).val (midPos_ends k flip).1).trans (hpick e).1
  · intro e
    exact (congrArg (pick e).val (midPos_ends k flip).2).trans (hpick e).2
  · intro x
    obtain ⟨p, hp⟩ := old_rep x
    rw [← hp]
    exact spoke_adj hpack p _
  · rintro ⟨e, i⟩ ⟨d, j⟩ h
    -- A shared interior fixes first its position and then its entire packed path.
    change (pick e).val (midPos k flip i.succ.castSucc) =
      (pick d).val (midPos k flip j.succ.castSucc) at h
    have hij := hpack.sep _ (pick e).property _ (pick d).property _ _ h
    obtain rfl : i = j := Fin.succ_inj.mp (Fin.castSucc_inj.mp (midPos_injective k flip hij))
    have hi := midPos_inner flip i
    have same : pick e = pick d := Subtype.ext
      (hpack.inner _ (pick e).property _ (pick d).property _ hi.1 hi.2 h)
    exact Prod.ext (pick.injective same) rfl
  · intro x b
    obtain ⟨p, hp⟩ := old_rep x
    rw [← hp, ← hub_rep b]
    apply apart
    have := branch_levels k (P.col x ^^ flip)
    have := hub_levels k (b ^^ flip)
    omega
  · rintro x ⟨e, j⟩
    obtain ⟨p, hp⟩ := old_rep x
    rw [← hp]
    apply apart (q := pick e) (j := midPos k flip j.succ.castSucc)
    have := branch_levels k (P.col x ^^ flip)
    have := midPos_inner flip j
    omega
  · rintro b ⟨e, j⟩
    rw [← hub_rep b]
    apply apart (q := pick e) (j := midPos k flip j.succ.castSucc)
    have := hub_levels k (b ^^ flip)
    have := midPos_inner flip j
    omega

end E571.Pat
