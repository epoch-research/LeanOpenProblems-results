import Submission.E571.AlignedDefs
import Submission.E571.Physical
import Submission.E571.GrowthSide
import Submission.E571.FlagGeometryFull

/-! # Free-center tiles of an ordinary side

`PathClosed` is used only on copies of paths in the **ordinary side**. In
particular a bond cut by the boundary is not an available path. The tile
through a specified free center needs no assumption about bonds leaving the
side. It gives an entire actual flag when all its incident bonds stay inside.

* `PathClosed.exists_free_cell`, `PathClosed.exists_tile`: find a free cell,
  or take the tile through a given free center (in particular the first one).
* `Tile.flagAmple`, `Tile.flagEvent_of_lt`: read the actual ordinary flag
  on each row, obtaining a copy avoiding any ban smaller than the family.
* `PathClosed.exists_cut_flagEvent`, `PathClosed.proper_flagEvent_or_fullAmple`:
  the eligible tests for the fixed-first and full-tree fiber arguments.
-/

noncomputable section
open SimpleGraph Function Finset
open scoped Classical
namespace Erdos571.Upper.Kernel

variable {K : Kernel} {k : ℕ} {S J : Finset K.A} {pin : Set (K.Role k)}

theorem isCell_of_free_center (anchors : ∀ z ∈ S, K.anchor k z ∈ pin) {x : K.A}
    (hx : x ∈ S) (free : K.center k x ∉ pin) : K.IsCell x := by
  by_contra hn
  exact free (by simpa only [K.anchor_of_not_cell k hn] using anchors x hx)

/-- Viewed from either end, the tested path starts at the short leaf and
has exactly `j.left + 1` edges. Its first bond position is the center. -/
theorem PathClosed.center_mem_of_fromEnd_mem (closed : K.PathClosed k S pin)
    (anchors : ∀ z ∈ S, K.anchor k z ∈ pin) {x y : K.A} (adj : K.D.Adj x y)
    (hx : x ∈ S) (hy : y ∈ S) (j : PathTools.Cut k) (fixed : K.fromEnd k x y j.val ∈ pin) :
    K.center k x ∈ pin := by
  by_cases cell : K.IsCell x
  · have hk : 0 < k := j.left_pos.trans j.left_lt
    let q := (K.sideBondCopy hk adj hx hy).comp j.pre
    let leaf : ↥(K.side k S) := ⟨K.short k ⟨x,cell⟩,hx⟩
    have start : (q 0).val = K.center k x := by
      change K.fromEnd k x y (j.pre 0) = _
      rw [j.pre_zero, K.fromEnd_zero hk adj]
    have spoke : (K.GraphOn k (K.side k S)).Adj leaf (q 0) := by
      change (K.phys k).Adj (K.short k _) (q 0).val
      rw [start]; exact (K.adj_short k _).symm
    have fresh : leaf ∉ Set.range q := by
      rintro ⟨i,hi⟩
      have he : K.fromEnd k x y (j.pre i) = K.short k ⟨x,cell⟩ := congrArg Subtype.val hi
      obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := K.adj_out_cases adj <;> simp at he
    let p := PathTools.prepend q spoke fresh
    have first : (p 0).val ∈ pin := by
      change K.short k ⟨x,cell⟩ ∈ pin
      simpa only [K.anchor_of_cell k cell] using anchors x hx
    have last : (p (Fin.last (j.left+1))).val ∈ pin := by
      change K.fromEnd k x y (j.pre (Fin.last j.left)) ∈ pin
      rwa [j.pre_last]
    have center := closed (j.left+1) j.left_lt p first last (0 : Fin (j.left+1)).succ
    change (q 0).val ∈ pin at center
    rwa [start] at center
  · simpa only [K.anchor_of_not_cell k cell] using anchors x hx

/-- A fixed strict interior of a present bond pins **each** of its ends.
For the second end the prefix length on the oriented bond is `k - j.left`,
not `j.left`. -/
theorem PathClosed.centers_mem_of_middle_mem (closed : K.PathClosed k S pin)
    (anchors : ∀ z ∈ S, K.anchor k z ∈ pin) {e : K.D.edgeSet}
    (inside : ∀ z ∈ e.val, z ∈ S) (j : PathTools.Cut k) (fixed : K.middle k e j ∈ pin) :
    ∀ z ∈ e.val, K.center k z ∈ pin := by
  have hl := inside _ (Sym2.out_fst_mem _)
  have hr := inside _ (Sym2.out_snd_mem _)
  intro z hz
  rw [← show s(e.val.out.1, e.val.out.2) = e.val from Quot.out_eq _] at hz
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · apply closed.center_mem_of_fromEnd_mem anchors (K.bond_out_adj e) hl hr j
    simpa only [fromEnd_out, atBond_cut] using fixed
  · let r : PathTools.Cut k := ⟨j.val.rev,
        fun he => j.prop.2 (by simpa using congrArg Fin.rev he),
        fun he => j.prop.1 (by simpa using congrArg Fin.rev he)⟩
    apply closed.center_mem_of_fromEnd_mem anchors (K.bond_out_adj e).symm hr hl r
    simpa only [r, fromEnd_out_swap, Fin.rev_rev, atBond_cut] using fixed

/-- In the other direction the *whole* length-`k` path is available. -/
theorem PathClosed.middle_mem_of_centers_mem (closed : K.PathClosed k S pin) {e : K.D.edgeSet}
    (inside : ∀ z ∈ e.val, z ∈ S) (fixed : ∀ z ∈ e.val, K.center k z ∈ pin)
    (j : PathTools.Cut k) : K.middle k e j ∈ pin := by
  have hk : 0 < k := j.left_pos.trans j.left_lt
  let p := K.sideBondCopy hk (K.bond_out_adj e) (inside _ (Sym2.out_fst_mem _)) (inside _ (Sym2.out_snd_mem _))
  have first : (p 0).val ∈ pin := by simpa [p] using fixed _ (Sym2.out_fst_mem _)
  have last : (p (Fin.last k)).val ∈ pin := by simpa [p,hk] using fixed _ (Sym2.out_snd_mem _)
  simpa only [p, sideBondCopy_val, fromEnd_out, atBond_cut] using closed k le_rfl p first last j.val

/-- If all cell centers were pinned, every role in the side would be pinned. -/
theorem PathClosed.exists_free_cell (closed : K.PathClosed k S pin)
    (anchors : ∀ z ∈ S, K.anchor k z ∈ pin) (outside : ∃ a ∈ K.side k S, a ∉ pin) :
    ∃ x ∈ S, K.IsCell x ∧ K.center k x ∉ pin := by
  by_contra! no
  have centers (x) (hx : x ∈ S) : K.center k x ∈ pin := by
    by_contra hn
    exact hn (no x hx (isCell_of_free_center anchors hx hn))
  obtain ⟨a,ha,hn⟩ := outside
  apply hn
  rcases a with x | c | ⟨e,j⟩
  · exact centers x ha
  · simpa only [anchor_cell] using anchors c.val ha
  · exact closed.middle_mem_of_centers_mem ha (fun z hz => centers z (ha z hz)) j

/-- Take the component of the **specified** vertex in the graph induced on
free centers, then forget its subtype labels. Thus the region is connected
using only its own vertices, not via other vertices of the side. -/
theorem PathClosed.exists_tile (closed : K.PathClosed k S pin)
    (anchors : ∀ z ∈ S, K.anchor k z ∈ pin) {x : K.A} (hx : x ∈ S) (free : K.center k x ∉ pin) :
    ∃ J, x ∈ J ∧ K.Tile k S pin J := by
  classical
  let U : Set K.A := {z | z ∈ S ∧ K.center k z ∉ pin}
  let F := K.D.induce U
  let C := F.connectedComponentMk (⟨x,hx,free⟩ : U)
  let J : Finset K.A := (Subtype.val '' C.supp).toFinset
  have memJ (z : K.A) : z ∈ J ↔ ∃ w : U, w ∈ C.supp ∧ w.val = z := Set.mem_toFinset
  have inU {z : K.A} (hz : z ∈ J) : z ∈ U := by
    obtain ⟨w,_,rfl⟩ := (memJ z).mp hz; exact w.prop
  let forget : C.toSimpleGraph →g K.D.induce (J : Set K.A) :=
    ⟨fun w => ⟨w.val.val,(memJ _).mpr ⟨w.val,w.prop,rfl⟩⟩, fun h => h⟩
  have onto : Surjective forget := by
    rintro ⟨z,hz⟩; obtain ⟨w,hw,rfl⟩ := (memJ z).mp hz; exact ⟨⟨w,hw⟩,rfl⟩
  refine ⟨J,(memJ x).mpr ⟨⟨x,hx,free⟩,rfl,rfl⟩,⟨?_, C.connected_toSimpleGraph.map forget onto⟩,
    fun _ hz => (inU hz).1, fun _ hz => (inU hz).2, ?_, ?_⟩
  · intro z hz; exact isCell_of_free_center anchors (inU hz).1 (inU hz).2
  · intro z ha hz hout
    by_contra hn
    obtain ⟨y,hy,adj⟩ := (K.mem_around.mp ha).resolve_left hout
    obtain ⟨w,hw,rfl⟩ := (memJ y).mp hy
    let t : U := ⟨z,hz,hn⟩
    exact hout ((memJ z).mpr ⟨t,C.mem_supp_of_adj_mem_supp hw (show F.Adj w t from adj),rfl⟩)
  · rintro e j inside ⟨y,hy,he⟩ fixed
    exact (inU hy).2 (closed.centers_mem_of_middle_mem anchors inside j fixed y he)

/-- Entry point when the family has some moving role, but its location is
not prescribed. -/
theorem PathClosed.exists_tile_of_outside (closed : K.PathClosed k S pin)
    (anchors : ∀ z ∈ S, K.anchor k z ∈ pin) (outside : ∃ a ∈ K.side k S, a ∉ pin) :
    ∃ J, K.Tile k S pin J := by
  obtain ⟨x,hx,_,free⟩ := closed.exists_free_cell anchors outside
  obtain ⟨J,_,tile⟩ := closed.exists_tile anchors hx free
  exact ⟨J,tile⟩

/-- For a tile the neighbor-set formulation of staying in the side is
exactly the assertion that every kernel edge incident to `J` is internal. -/
theorem Tile.around_subset_iff_bonds (tile : K.Tile k S pin J) : K.around J ⊆ S ↔
    ∀ e : K.D.edgeSet, (∃ x ∈ J, x ∈ e.val) → ∀ y ∈ e.val, y ∈ S := by
  constructor
  · rintro stay e ⟨x,hx,he⟩
    obtain ⟨y,hxy⟩ := Sym2.mem_iff_exists.mp he
    have adj : K.D.Adj x y := (show s(x,y) ∈ K.D.edgeSet by rw [← hxy]; exact e.prop)
    rw [hxy]
    exact Sym2.forall_mem_pair.mpr ⟨tile.sub hx,stay (K.mem_around.mpr (.inr ⟨x,hx,adj⟩))⟩
  · intro bonds z hz
    rcases K.mem_around.mp hz with h | ⟨x,hx,adj⟩
    · exact tile.sub h
    · exact bonds ⟨s(x,z),adj⟩ ⟨x,hx,Sym2.mem_mk_left ..⟩ z (Sym2.mem_mk_right ..)

theorem Tile.body_subset_side (tile : K.Tile k S pin J) (stay : K.around J ⊆ S) :
    K.body k J ⊆ K.side k S := by
  rintro (x | c | ⟨e,j⟩) ha
  · exact stay ha
  · exact tile.sub ha
  · exact tile.around_subset_iff_bonds.mp stay e ha

/-- The boundary root is the neighbor's **center**, not its anchor. -/
theorem Tile.flagPos_mem_pin (tile : K.Tile k S pin J) (anchors : ∀ z ∈ S, K.anchor k z ∈ pin)
    {b : K.A} (hb : b ∈ K.around J) (hs : b ∈ S) : K.flagPos k J b ∈ pin := by
  by_cases h : b ∈ J
  · simpa only [flagPos,if_pos h] using anchors b hs
  · simpa only [flagPos,if_neg h] using tile.fixedBoundary b hb hs h

/-- Even if a bond leaves `S`, all *present* actual private roles of the
flag are free. This also works for the partial tile used in strict growth. -/
theorem Tile.private_notMem_pin_of_mem_side (tile : K.Tile k S pin J) (a : ↥(K.body k J))
    (hs : a.val ∈ K.side k S) (privateRole : a ∉ Set.range (K.flagRoot k J)) : a.val ∉ pin := by
  rcases a with ⟨x | c | ⟨e,j⟩,ha⟩
  · by_cases hx : x ∈ J
    · exact tile.free x hx
    · exact (privateRole ⟨⟨x,ha⟩,Subtype.ext (if_neg hx)⟩).elim
  · change c.val ∈ J at ha
    apply False.elim <| privateRole ?_
    exact ⟨⟨c.val,K.mem_around.mpr (.inl ha)⟩,Subtype.ext (by simp [flagRoot,flagPos,ha])⟩
  · exact tile.freeMiddle e j hs ha

theorem Tile.private_notMem_pin (tile : K.Tile k S pin J) (stay : K.around J ⊆ S)
    (a : ↥(K.body k J)) (privateRole : a ∉ Set.range (K.flagRoot k J)) : a.val ∉ pin :=
  tile.private_notMem_pin_of_mem_side a (tile.body_subset_side stay a.prop) privateRole

theorem Tile.frame_id_subset_side (tile : K.Tile k S pin J) (stay : K.around J ⊆ S) :
    K.frame k J id ⊆ K.side k S := fun _ ha => tile.body_subset_side stay ha.1

section Family
variable {V : Type*} {G : SimpleGraph V} {m n : ℕ}
variable (tile : K.Tile k S pin J) (anchors : ∀ z ∈ S, K.anchor k z ∈ pin) (stay : K.around J ⊆ S)
variable (f : Fin m → K.GraphOn k (K.side k S) →g G) (inj : ∀ i, Injective (f i))
    (aligned : Aligned (K.side k S) pin (fun i => f i))
include anchors inj aligned

/-- For the tuple read on any given row `i`, choose **one** row `r` whose
free images avoid the entire ban. Its fixed flag positions agree with `i`. -/
theorem Tile.flagAmple_of_lt (budget : n < m) (i : Fin m) : K.FlagAmple k J G n
    (fun b => f i (Set.inclusion (tile.body_subset_side stay) (K.flagRoot k J b))) := by
  intro ban hb
  obtain ⟨r,hr⟩ := aligned.fresh_row ban (hb.trans_lt budget)
  let inc := ((K.phys k).induceHomOfLE (tile.body_subset_side stay)).toCopy
  refine ⟨((f r).toCopy (inj r)).comp inc, fun b => ?_, fun a hp => ?_⟩
  · exact aligned.fixed r i (inc (K.flagRoot k J b)) (tile.flagPos_mem_pin anchors b.prop (stay b.prop))
  · exact hr (inc a) (tile.private_notMem_pin stay a hp)

/-- In particular each row's own ordinary flag tuple is `m-1` ample;
there is no positivity assumption needed in the empty-family case. -/
theorem Tile.flagAmple (i : Fin m) : K.FlagAmple k J G (m-1)
    (fun b => f i (Set.inclusion (tile.body_subset_side stay) (K.flagRoot k J b))) :=
  tile.flagAmple_of_lt anchors stay f inj aligned (by have := i.isLt; omega) i

/-- The event on the restricted row, in precisely the `Obs` form used for
ordinary-flag deletion. The threshold can be any preassigned `n < m`. -/
theorem Tile.flagEvent_of_lt (budget : n < m) (i : Fin m) : K.FlagEvent k J id G n
    (f i ∘ Set.inclusion (tile.frame_id_subset_side stay)) := by
  refine ⟨_,tile.flagAmple_of_lt anchors stay f inj aligned budget i,fun b => ?_⟩
  refine ⟨⟨K.flagPos k J b,?_⟩,by rw [K.framePos_id],rfl⟩
  rw [K.frame_id]; exact K.flagPos_mem k b

end Family

/-! ## Eligible tests on a cut and on the full side -/

theorem Tile.notMem_of_center_mem_pin (tile : K.Tile k S pin J) {v : K.A}
    (fixed : K.center k v ∈ pin) : v ∉ J := fun hv => tile.free v hv fixed

/-- It is the *first* center of the cut, not an arbitrary pinned cell, whose
absence guarantees that the flag can be tested in the cut side. -/
theorem Boundary.around_subset_of_first_notMem {v u : K.A} (cut : Boundary K.D S v u)
    (sub : J ⊆ S) (miss : v ∉ J) : K.around J ⊆ S := by
  intro z hz
  rcases K.mem_around.mp hz with h | ⟨x,hx,adj⟩
  · exact sub h
  · by_contra hn
    exact miss ((cut.only_edge (sub hx) hn adj).1 ▸ hx)

/-- With the first center fixed, a moving role produces a single eligible
ordinary test that fires on every row, at any threshold below the row count. -/
theorem PathClosed.exists_cut_flagEvent {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (closed : K.PathClosed k S pin) (anchors : ∀ z ∈ S, K.anchor k z ∈ pin)
    (outside : ∃ a ∈ K.side k S, a ∉ pin) {v u : K.A} (cut : Boundary K.D S v u)
    (fixed : K.center k v ∈ pin) (f : Fin m → K.GraphOn k (K.side k S) →g G)
    (inj : ∀ i, Injective (f i)) (aligned : Aligned (K.side k S) pin (fun i => f i)) :
    ∃ (J : Finset K.A) (tile : K.Tile k S pin J) (miss : v ∉ J), ∀ n < m, ∀ i,
      K.FlagEvent k J id G n (f i ∘ Set.inclusion
        (tile.frame_id_subset_side (cut.around_subset_of_first_notMem tile.sub miss))) := by
  obtain ⟨J,tile⟩ := closed.exists_tile_of_outside anchors outside
  have miss := tile.notMem_of_center_mem_pin fixed
  exact ⟨J,tile,miss,fun _ hn =>
    tile.flagEvent_of_lt anchors (cut.around_subset_of_first_notMem tile.sub miss) f inj aligned hn⟩

theorem Tile.subset_cellSet (tile : K.Tile k S pin J) : J ⊆ K.cellSet :=
  fun x hx => (K.mem_cellSet x).mpr (tile.region.cells x hx)

/-- An extra pin (at any non-anchor role, including a middle) rules out a
full tile: every private of such a tile would have to move. -/
theorem Tile.ssubset_cellSet_of_extra_pin (tile : K.Tile k univ pin J)
    (extra : ∃ a ∈ pin, a ∉ Set.range (K.anchor k)) : J ⊂ K.cellSet := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨tile.subset_cellSet,?_⟩
  rintro rfl
  obtain ⟨a,hp,hr⟩ := extra
  have ha : a ∈ K.body k K.cellSet := by rw [K.body_cellSet k tile.region.nonempty]; trivial
  refine tile.private_notMem_pin (subset_univ _) ⟨a,ha⟩ ?_ hp
  rintro ⟨b,he⟩
  exact hr ⟨b.val,(K.flagPos_cellSet k b.val).symm.trans (congrArg Subtype.val he)⟩

section Full
variable {V : Type*} {G : SimpleGraph V} {m n : ℕ}
variable (anchors : ∀ x, K.anchor k x ∈ pin)
    (f : Fin m → K.GraphOn k (K.side k univ) →g G) (inj : ∀ i, Injective (f i))
    (aligned : Aligned (K.side k univ) pin (fun i => f i))
include anchors inj aligned

/-- If the component is the full cell set, no deletion for a proper flag is
needed: the actual row's true-root tuple itself passes the full test. -/
theorem Tile.fullAmple_of_lt (tile : K.Tile k univ pin K.cellSet) (budget : n < m) (i : Fin m) :
    K.FullAmple k G n (fun x => f i (K.sideRoot k univ ⟨x,mem_univ _⟩)) := by
  apply (K.flagAmple_cellSet_iff k n tile.region.nonempty _).mp
  have pos (b : ↥(K.around K.cellSet)) :
      Set.inclusion (tile.body_subset_side (subset_univ _)) (K.flagRoot k K.cellSet b) =
      K.sideRoot k univ ⟨b.val,mem_univ _⟩ := Subtype.ext (K.flagPos_cellSet k b.val)
  simpa only [pos,comp_def] using tile.flagAmple_of_lt (fun x _ => anchors x) (subset_univ _) f inj aligned budget i

/-- Full-side alternative for advance pruning. The first alternative is a
*proper* ordinary flag. The second contradicts pointwise full-tuple
exclusion directly; no assumption about clean powers enters this result. -/
theorem PathClosed.proper_flagEvent_or_fullAmple (closed : K.PathClosed k univ pin)
    (outside : ∃ a ∈ K.side k univ, a ∉ pin) :
    (∃ (J : Finset K.A) (tile : K.Tile k univ pin J), J ⊂ K.cellSet ∧ ∀ n < m, ∀ i,
      K.FlagEvent k J id G n (f i ∘ Set.inclusion (tile.frame_id_subset_side (subset_univ _)))) ∨
    ∀ n < m, ∀ i, K.FullAmple k G n (fun x => f i (K.sideRoot k univ ⟨x,mem_univ _⟩)) := by
  obtain ⟨J,tile⟩ := closed.exists_tile_of_outside (fun x _ => anchors x) outside
  by_cases he : J = K.cellSet
  · subst J; exact .inr (fun _ hn => tile.fullAmple_of_lt anchors f inj aligned hn)
  · exact .inl ⟨J,tile,Finset.ssubset_iff_subset_ne.mpr ⟨tile.subset_cellSet, he⟩,
      fun _ hn => tile.flagEvent_of_lt (fun x _ => anchors x) (subset_univ _) f inj aligned hn⟩

end Full
end Erdos571.Upper.Kernel
