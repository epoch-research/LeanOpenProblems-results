import Submission.Wire713.Located

/-! # Lifting the books of a located skeleton

First reserve all outer bags, then a different helper bag for every page of every
book. Only the two tuples of resident page vertices compete for room *within*
a spine bag; each tuple is chosen at once, with the spine endpoint removed.
-/

namespace Wire713

open Finset SimpleGraph

variable {I V : Type*} [Fintype I] {J : SimpleGraph I} {G : SimpleGraph V}
  {C : I → Finset V} {r : ℕ}

private abbrev First (r : ℕ) := Fin ((t r + 1) / 2)
private abbrev Second (r : ℕ) := Fin (t r / 2)
private abbrev Halves (r : ℕ) := First r ⊕ Second r
private abbrev Request (r : ℕ) := Mid r × Halves r

private def splitPage (r : ℕ) : Fin (t r) ≃ Halves r :=
  (finCongr (show t r = (t r + 1) / 2 + t r / 2 by omega)).trans finSumFinEquiv.symm

/-- Count skeleton bags, spine extensions, and one helper request per page. -/
private theorem bookCost (r : ℕ) : Fintype.card (SkVert r) + Fintype.card (Mid r) +
    Fintype.card (Request r) ≤ Fintype.card (XVert r) := by
  rw [show Fintype.card (Request r) = Fintype.card (Mid r) * Fintype.card (Halves r) from
    Fintype.card_prod .., ← Fintype.card_congr (splitPage r), Fintype.card_fin]
  rw [show Fintype.card (XVert r) = Fintype.card (SkVert r) +
    Fintype.card (Mid r × BookSlot r) from Fintype.card_sum .., Fintype.card_prod (Mid r) (BookSlot r),
    show Fintype.card (BookSlot r) = 1 + (t r + t r) by simp [BookSlot],
    Nat.mul_add, Nat.mul_one, Nat.mul_add]
  omega

/-- Simultaneous fresh representatives. A deficient Hall union could itself be
forbidden, along with the previously reserved bags. -/
private theorem freshSDR {D : Type*} [Fintype D] (used : Finset I)
    (cost : used.card + Fintype.card D ≤ budget r) (P : D → I → Prop)
    (next : ∀ d (S : Finset I), S.card ≤ budget r → ∃ j, j ∉ S ∧ P d j) :
    ∃ b : D ↪ I, ∀ d, b d ∉ used ∧ P d (b d) := by
  classical
  let pool (d : D) := univ.filter fun j ↦ j ∉ used ∧ P d j
  have hall (s : Finset D) : s.card ≤ (s.biUnion pool).card := by
    by_contra! hsmall
    obtain ⟨d, hds⟩ := card_pos.mp (show 0 < s.card by omega)
    have hb : (used ∪ s.biUnion pool).card ≤ budget r := (card_union_le ..).trans <|
      (Nat.add_le_add_left (hsmall.le.trans s.card_le_univ) _).trans cost
    obtain ⟨j, hnew, hj⟩ := next d _ hb
    have hpool : j ∈ pool d := mem_filter.mpr
      ⟨mem_univ _, fun h ↦ hnew (mem_union_left _ h), hj⟩
    exact hnew (mem_union_right _ (mem_biUnion.mpr ⟨d, hds, hpool⟩))
  obtain ⟨b, hinj, hp⟩ := (all_card_le_biUnion_card_iff_existsInjective' pool).mp hall
  exact ⟨⟨b, hinj⟩, fun d ↦ (mem_filter.mp (hp d)).2⟩

private theorem scale_bound (hr : 100 ≤ r) : 100 * r ≤ s r := by
  simpa only [s, pow_two] using Nat.mul_le_mul_right r hr

private theorem pool_pos {c n : ℕ} (hr : 100 ≤ r) (hroom : 99 * s r ≤ 100 * c)
    (hpool : 17 * c ≤ 20 * n) : 0 < n := by
  have := scale_bound hr
  omega

/-- One dense row accommodates even the *larger* half of the pages, after
reserving one specified vertex. Taking the tuple in an erased finset gives both
its internal injectivity and separation from the already placed endpoint. -/
private theorem halfTuple (hr : 100 ≤ r) (h : WireCell.DenseCells J G C) {j : I} {x : V}
    (hroom : 99 * s r ≤ 100 * (C j).card) (row : WireCell.RowDense G 20 x (C j))
    (reserved : V) (n : ℕ) (hn : n ≤ (t r + 1) / 2) :
    ∃ e : Fin n ↪ V, ∀ k, e k ∈ WireCell.good J G C j ∧ G.Adj x (e k) ∧ e k ≠ reserved := by
  classical
  let pool := WireCell.commonGood J G C j x x
  have hpool : 17 * (C j).card ≤ 20 * pool.card := WireCell.commonGood_card h row row
  have he : pool.card - 1 ≤ (pool.erase reserved).card := pred_card_le_card_erase
  have cap : n ≤ (pool.erase reserved).card := by
    have := scale_bound hr
    unfold t at hn
    omega
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin n)
    (s := pool.erase reserved) (by simpa only [Fintype.card_fin] using cap)
  refine ⟨e, fun k ↦ ?_⟩
  obtain ⟨hne, hmem⟩ := mem_erase.mp (he ⟨k, rfl⟩)
  obtain ⟨hg, hadj, _⟩ := WireCell.mem_commonGood.mp hmem
  exact ⟨hg, hadj, hne⟩

variable [Fintype V]

private abbrev root (loc : Located J G C r) (m : Mid r) := loc.f (.mid m)
private abbrev home (loc : Located J G C r) (m : Mid r) := loc.bag (.mid m)

/-- All spines, with their resident half-tuples. The other vertex of *each*
page will go in a helper bag, not in another spine bag. -/
private structure Residents (loc : Located J G C r) where
  outer : Mid r ↪ I
  fresh : ∀ m u, outer m ≠ loc.bag u
  near : ∀ m, J.Adj (home loc m) (outer m)
  y : Mid r → V
  yGood : ∀ m, y m ∈ WireCell.good J G C (outer m)
  rootY : ∀ m, G.Adj (root loc m) (y m)
  a : Mid r → First r ↪ V
  aSpec : ∀ m k, a m k ∈ WireCell.good J G C (outer m) ∧
    G.Adj (root loc m) (a m k) ∧ a m k ≠ y m
  b : Mid r → Second r ↪ V
  bSpec : ∀ m k, b m k ∈ WireCell.good J G C (home loc m) ∧
    G.Adj (y m) (b m k) ∧ b m k ≠ root loc m

open scoped Classical in
private theorem placeResidents (hr : 100 ≤ r) (h : WireCell.DenseCells J G C)
    (hroom : ∀ i, 99 * s r ≤ 100 * (C i).card)
    (hmin : ∀ i, 0 < J.degree i → 10 * budget r ≤ J.degree i) (loc : Located J G C r) :
    Nonempty (Residents loc) := by
  classical
  let used := univ.image loc.bag
  have hu : used.card ≤ Fintype.card (SkVert r) := card_image_le.trans_eq card_univ
  have cost : used.card + Fintype.card (Mid r) ≤ budget r := by
    have := bookCost r; unfold budget; omega
  let P (m : Mid r) (j : I) := J.Adj (home loc m) j ∧
    WireCell.RowDense G 20 (root loc m) (C j) ∧
    (WireCell.bookChoices J G C (home loc m) j (root loc m)).Nonempty
  obtain ⟨U, hU⟩ := freshSDR used cost P (by
    intro m S hS
    have ha := loc.active (.mid m)
    obtain ⟨j, hj, hf, hrow, hcard⟩ := WireCell.fresh_book h (loc.good_at (.mid m)) ha
      ((Nat.mul_le_mul_left 10 hS).trans (hmin _ ha))
    exact ⟨j, hf, hj, hrow, card_pos.mp (pool_pos hr (hroom j) hcard)⟩)
  choose y hy using fun m ↦ (hU m).2.2.2
  have spec m := WireCell.mem_bookChoices.mp (hy m)
  choose a ha using fun m ↦ halfTuple hr h (hroom (U m)) (hU m).2.2.1 (y m) _ le_rfl
  choose b hb using fun m ↦ halfTuple hr h (hroom (home loc m)) (spec m).2.2 (root loc m)
    (t r / 2) (by omega)
  exact ⟨⟨U, fun m u he ↦ (hU m).1 (mem_image.mpr ⟨u, mem_univ _, he.symm⟩),
    fun m ↦ (hU m).2.1, y, fun m ↦ (spec m).1, fun m ↦ (spec m).2.1, a, ha, b, hb⟩⟩

variable {loc : Located J G C r}

/-- At the helper-selection stage a page asks for a common neighbor of two
*already fixed* good vertices in `site`. Their roles swap at the half boundary. -/
private def site (B : Residents loc) (p : Request r) : I :=
  Sum.elim (fun _ ↦ B.outer p.1) (fun _ ↦ home loc p.1) p.2
private def resident (B : Residents loc) (p : Request r) : V := Sum.elim (B.a p.1) (B.b p.1) p.2
private def endpoint (B : Residents loc) (p : Request r) : V :=
  Sum.elim (fun _ ↦ B.y p.1) (fun _ ↦ root loc p.1) p.2

private structure Helpers (B : Residents loc) where
  bag : Request r ↪ I
  notOld : ∀ p u, bag p ≠ loc.bag u
  notOuter : ∀ p m, bag p ≠ B.outer m
  near : ∀ p, J.Adj (site B p) (bag p)
  z : Request r → V
  good : ∀ p, z p ∈ WireCell.good J G C (bag p)
  toResident : ∀ p, G.Adj (resident B p) (z p)
  toEndpoint : ∀ p, G.Adj (endpoint B p) (z p)

open scoped Classical in
private theorem placeHelpers (hr : 100 ≤ r) (h : WireCell.DenseCells J G C)
    (hroom : ∀ i, 99 * s r ≤ 100 * (C i).card)
    (hmin : ∀ i, 0 < J.degree i → 10 * budget r ≤ J.degree i) (B : Residents loc) :
    Nonempty (Helpers B) := by
  classical
  let used := univ.image loc.bag ∪ univ.map B.outer
  have hu : used.card ≤ Fintype.card (SkVert r) + Fintype.card (Mid r) :=
    (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans_eq card_univ) (by simp))
  have cost : used.card + Fintype.card (Request r) ≤ budget r :=
    ((Nat.add_le_add_right hu _).trans (bookCost r)).trans (Nat.le_add_right _ _)
  have ready (p : Request r) : 0 < J.degree (site B p) ∧
      resident B p ∈ WireCell.good J G C (site B p) ∧ endpoint B p ∈ WireCell.good J G C (site B p) := by
    rcases p with ⟨m, k | k⟩
    · exact ⟨(B.near m).degree_pos_right, (B.aSpec m k).1, B.yGood m⟩
    · exact ⟨loc.active (.mid m), (B.bSpec m k).1, loc.good_at (.mid m)⟩
  let P (p : Request r) (j : I) := J.Adj (site B p) j ∧
    (WireCell.commonGood J G C j (resident B p) (endpoint B p)).Nonempty
  obtain ⟨bag, hbag⟩ := freshSDR used cost P (by
    intro p S hS
    obtain ⟨ha, hv, hw⟩ := ready p
    obtain ⟨j, hj, hf, _, _, hcard⟩ := WireCell.fresh_common h hv hw ha
      ((Nat.mul_le_mul_left 10 hS).trans (hmin _ ha))
    exact ⟨j, hf, hj, card_pos.mp (pool_pos hr (hroom j) hcard)⟩)
  choose z hz using fun p ↦ (hbag p).2.2
  have spec p := WireCell.mem_commonGood.mp (hz p)
  refine ⟨⟨bag, ?_, ?_, fun p ↦ (hbag p).2.1, z, fun p ↦ (spec p).1,
    fun p ↦ (spec p).2.1, fun p ↦ (spec p).2.2⟩⟩
  · exact fun p u he ↦ (hbag p).1 (mem_union_left _ (mem_image.mpr ⟨u, mem_univ _, he.symm⟩))
  · exact fun p m he ↦ (hbag p).1 (mem_union_right _ (mem_map.mpr ⟨m, mem_univ _, he.symm⟩))

/- Injectivity by the bag that owns each vertex

Use names grouped by actual placement. `OldNames` also includes the `b`-tuple
in a middle's private bag. `OuterNames` includes the center and its `a`-tuple.
The remaining names are precisely the helper requests.
-/

private abbrev OldNames (r : ℕ) := SkVert r ⊕ (Mid r × Second r)
private abbrev OuterNames (r : ℕ) := Mid r × (Unit ⊕ First r)
private abbrev Name (r : ℕ) := (OldNames r ⊕ OuterNames r) ⊕ Request r

omit [Fintype V] in
private theorem bag_eq (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) {i j : I} {v w : V}
    (hv : v ∈ WireCell.good J G C i) (hw : w ∈ WireCell.good J G C j) (he : v = w) : i = j := by
  subst w
  by_contra hn
  exact disjoint_left.mp (hd hn) (WireCell.good_subset hv) (WireCell.good_subset hw)

private def oldOwner : OldNames r → SkVert r := Sum.elim id fun p ↦ .mid p.1
private def oldSheet (B : Residents loc) : OldNames r → V := Sum.elim loc.f fun p ↦ B.b p.1 p.2
private def outerTuple (B : Residents loc) (m : Mid r) : Unit ⊕ First r → V :=
  Sum.elim (fun _ ↦ B.y m) (B.a m)
private def outerSheet (B : Residents loc) (p : OuterNames r) : V := outerTuple B p.1 p.2

private theorem oldGood (B : Residents loc) : ∀ p, oldSheet B p ∈ WireCell.good J G C (loc.bag (oldOwner p))
  | .inl u => loc.good_at u
  | .inr (m,k) => (B.bSpec m k).1

private theorem outerGood (B : Residents loc) : ∀ p, outerSheet B p ∈ WireCell.good J G C (B.outer p.1)
  | (m, .inl ()) => B.yGood m
  | (m, .inr k) => (B.aSpec m k).1

private theorem oldSheet_injective (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (B : Residents loc) :
    Function.Injective (oldSheet B) := by
  refine loc.f.injective.sumElim ?_ ?_
  · rintro ⟨m,k⟩ ⟨n,l⟩ he
    have eq := bag_eq hd (B.bSpec m k).1 (B.bSpec n l).1 he
    obtain rfl : m = n := Sum.inr.inj (loc.privateMid n (.mid m) eq)
    exact Prod.ext rfl ((B.b m).injective he)
  · rintro u ⟨m,k⟩ he
    obtain rfl := loc.privateMid m u (bag_eq hd (loc.good_at u) (B.bSpec m k).1 he)
    exact (B.bSpec m k).2.2 he.symm

private theorem outerSheet_injective (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (B : Residents loc) :
    Function.Injective (outerSheet B) := by
  have hinj (m : Mid r) : Function.Injective (outerTuple B m) := by
    refine Function.Injective.sumElim (fun _ _ _ ↦ Subsingleton.elim _ _) (B.a m).injective ?_
    exact fun _ k ↦ ((B.aSpec m k).2.2).symm
  rintro ⟨m,k⟩ ⟨n,l⟩ he
  obtain rfl : m = n := B.outer.injective (bag_eq hd (outerGood B (m,k)) (outerGood B (n,l)) he)
  exact Prod.ext rfl (hinj m he)

variable {B : Residents loc}

private def placed (H : Helpers B) : Name r → V :=
  Sum.elim (Sum.elim (oldSheet B) (outerSheet B)) H.z

private theorem placed_injective (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (H : Helpers B) :
    Function.Injective (placed H) := by
  have hp := (oldSheet_injective hd B).sumElim (outerSheet_injective hd B) (fun x p he ↦
    B.fresh p.1 (oldOwner x) (bag_eq hd (outerGood B p) (oldGood B x) he.symm))
  have hz : Function.Injective H.z := fun p q he ↦ H.bag.injective (bag_eq hd (H.good p) (H.good q) he)
  refine hp.sumElim hz ?_
  rintro (x | p) q he
  · exact H.notOld q (oldOwner x) (bag_eq hd (H.good q) (oldGood B x) he.symm)
  · exact H.notOuter q p.1 (bag_eq hd (H.good q) (outerGood B p) he.symm)

/- Reindex by the pattern vertices and check the edges. -/

private def nameA (m : Mid r) : Halves r → Name r
  | .inl k => .inl (.inr (m,.inr k))
  | .inr k => .inr (m,.inr k)
private def nameB (m : Mid r) : Halves r → Name r
  | .inl k => .inr (m,.inl k)
  | .inr k => .inl (.inl (.inr (m,k)))

private def name : XVert r → Name r
  | .inl u => .inl (.inl (.inl u))
  | .inr (m,.inl ()) => .inl (.inr (m,.inl ()))
  | .inr (m,.inr (.inl i)) => nameA m (splitPage r i)
  | .inr (m,.inr (.inr i)) => nameB m (splitPage r i)

private def readName : Name r → XVert r
  | .inl (.inl (.inl u)) => .old u
  | .inl (.inl (.inr (m,k))) => .b m ((splitPage r).symm (.inr k))
  | .inl (.inr (m,.inl ())) => .center m
  | .inl (.inr (m,.inr k)) => .a m ((splitPage r).symm (.inl k))
  | .inr (m,.inl k) => .b m ((splitPage r).symm (.inl k))
  | .inr (m,.inr k) => .a m ((splitPage r).symm (.inr k))

private theorem name_injective : Function.Injective (@name r) := by
  have ra (m : Mid r) (k : Halves r) : readName (nameA m k) = .a m ((splitPage r).symm k) := by
    cases k <;> rfl
  have rb (m : Mid r) (k : Halves r) : readName (nameB m k) = .b m ((splitPage r).symm k) := by
    cases k <;> rfl
  apply Function.LeftInverse.injective (g := readName)
  rintro (u | ⟨m, ⟨⟩ | (i | i)⟩)
  · rfl
  · rfl
  · exact (ra m _).trans (congrArg (XVert.a m) ((splitPage r).symm_apply_apply i))
  · exact (rb m _).trans (congrArg (XVert.b m) ((splitPage r).symm_apply_apply i))

private theorem copyWithBooks (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (H : Helpers B) :
    (X r) ⊑ G := by
  let f : XVert r ↪ V := ⟨fun x ↦ placed H (name x), (placed_injective hd H).comp name_injective⟩
  refine ⟨xCopy f ?_⟩
  intro u v huv
  cases huv with
  | old h => exact loc.f.toHom.map_rel (show (Sk r).Adj _ _ from Or.inl h)
  | root m => exact B.rootY m
  | start m i =>
    change G.Adj (root loc m) (placed H (nameA m (splitPage r i)))
    cases splitPage r i with
    | inl k => exact (B.aSpec m k).2.1
    | inr k => exact H.toEndpoint (m,.inr k)
  | page m i =>
    change G.Adj (placed H (nameA m (splitPage r i))) (placed H (nameB m (splitPage r i)))
    cases splitPage r i with
    | inl k => exact H.toResident (m,.inl k)
    | inr k => exact (H.toResident (m,.inr k)).symm
  | finish m i =>
    change G.Adj (placed H (nameB m (splitPage r i))) (B.y m)
    cases splitPage r i with
    | inl k => exact (H.toEndpoint (m,.inl k)).symm
    | inr k => exact (B.bSpec m k).2.1.symm

open scoped Classical in
private noncomputable abbrev bookLocallyFinite (J : SimpleGraph I) : J.LocallyFinite := fun _ ↦ inferInstance

/-- Extend the given skeleton copy with all of its rooted books. Both rounds of
fresh-bag selection are global; no further placement or cleaning assumptions
are required. -/
theorem X_of_located [lf : J.LocallyFinite] (hr : 100 ≤ r)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (h : WireCell.DenseCells J G C)
    (hroom : ∀ i, 99 * s r ≤ 100 * (C i).card)
    (hmin : ∀ i, 0 < J.degree i → 10 * budget r ≤ J.degree i) (loc : Located J G C r) :
    (X r) ⊑ G := by
  classical
  have hlf : lf = bookLocallyFinite J := Subsingleton.elim _ _
  subst lf
  obtain ⟨B⟩ := placeResidents hr h hroom hmin loc
  obtain ⟨H⟩ := placeHelpers hr h hroom hmin B
  exact copyWithBooks hd H

end Wire713
