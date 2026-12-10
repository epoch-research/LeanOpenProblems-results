import Submission.E571.GrowthExtension

/-! # Actual unions and successor sampling frames

`sidePiece` is an **ordinary** set of physical roles. On the actual flag its
first short is still a genuine short; only in the sampling frame do we apply
`sideMap`. The part of an incident bond crossing the cut is supplied by the
old flag/frame, not by a truncated path in the side.
-/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Kernel
variable (K : Kernel) {k : ℕ} {I J S : Finset K.A} {σ : K.A → K.A} {v u : K.A}

@[simp] theorem shift_first (σ : K.A → K.A) (v u : K.A) : K.shift σ v u v = u := update_self ..

theorem shift_of_ne (σ : K.A → K.A) (u : K.A) {x v : K.A} (h : x ≠ v) : K.shift σ v u x = σ x :=
  update_of_ne h ..

theorem around_union (I J : Finset K.A) : K.around (I ∪ J) = K.around I ∪ K.around J := by
  ext x; simp only [mem_around, mem_union]; aesop

theorem body_union (k : ℕ) (I J : Finset K.A) : K.body k (I ∪ J) = K.body k I ∪ K.body k J := by
  ext (x | c | ⟨e,j⟩)
  · exact (show x ∈ K.around (I ∪ J) ↔ _ by rw [K.around_union]; exact mem_union)
  · exact mem_union
  · change (∃ x ∈ I ∪ J, x ∈ e.val) ↔ (∃ x ∈ I, x ∈ e.val) ∨ ∃ x ∈ J, x ∈ e.val
    simp only [mem_union]; aesop

/-- The part of the ordinary actual patch lying on the ordinary side. -/
def sidePiece (k : ℕ) (S J : Finset K.A) := K.body k J ∩ K.side k S

namespace Growth
variable {K} (g : K.Growth I S v u)
include g

theorem region_union (hI : K.Region I) (hJ : K.Region J) (hv : v ∈ J) : K.Region (I ∪ J) := by
  refine ⟨fun x hx => (mem_union.mp hx).elim (hI.cells x) (hJ.cells x),?_⟩
  rw [coe_union]
  exact connected_induce_union hI.conn.preconnected hJ.conn.preconnected g.past hv g.boundary.adj.symm

theorem ssubset_union (hv : v ∈ J) : I ⊂ I ∪ J :=
  (ssubset_iff_of_subset subset_union_left).mpr ⟨v,mem_union_right _ hv,g.first_notMem_old⟩

theorem card_lt_union (hv : v ∈ J) : I.card < (I ∪ J).card := card_lt_card (g.ssubset_union hv)

/-- No old arrow points to the first cell, including from its past neighbor. -/
theorem old_arrow_ne_first (hσ : K.Decoration I σ) {x : K.A} (hx : x ≠ v) : σ x ≠ v := by
  by_cases hs : σ x = x
  · simpa only [hs] using hx
  · exact fun he => g.first_notMem_old (he ▸ (hσ.internal x hs).2.1)

theorem decoration_shift (hσ : K.Decoration I σ) (hv : v ∈ J) : K.Decoration (I ∪ J) (K.shift σ v u) := by
  constructor
  · intro x hn; by_cases hx : x = v
    · subst x; rw [K.shift_first]; exact ⟨mem_union_right _ hv,mem_union_left _ g.past,g.boundary.adj⟩
    · rw [K.shift_of_ne σ u hx] at hn ⊢
      obtain ⟨hi,hs,ha⟩ := hσ.internal x hn; exact ⟨mem_union_left _ hi,mem_union_left _ hs,ha⟩
  · intro x hn; by_cases hx : x = v
    · subst x; rw [K.shift_first, K.shift_of_ne σ u g.boundary.adj.ne.symm]
      exact g.old_arrow_ne_first hσ g.boundary.adj.ne.symm
    · rw [K.shift_of_ne σ u hx] at hn ⊢; rw [K.shift_of_ne σ u (g.old_arrow_ne_first hσ hx)]
      exact hσ.no_pair x hn

/-- An outer neighbor of a subregion can escape the side only by the inward bond. -/
theorem around_escape (sub : J ⊆ S) {x : K.A} (hx : x ∈ K.around J) (hn : x ∉ S) : v ∈ J ∧ x = u := by
  rcases K.mem_around.mp hx with h | ⟨y,hy,h⟩
  · exact (hn (sub h)).elim
  · obtain ⟨rfl,he⟩ := g.boundary.only_edge (sub hy) hn h; exact ⟨hy,he⟩

theorem bond_cases {x : K.A} {e : K.D.edgeSet} (hx : x ∈ S) (hm : x ∈ e.val) :
    (∀ y ∈ e.val, y ∈ S) ∨ (x = v ∧ e.val = s(v,u)) := by
  obtain ⟨y,he⟩ := Sym2.mem_iff_exists.mp hm
  by_cases hy : y ∈ S
  · left; rw [he]; exact Sym2.forall_mem_pair.mpr ⟨hx,hy⟩
  · have hadj : K.D.Adj x y := (show s(x,y) ∈ K.D.edgeSet by rw [← he]; exact e.prop)
    obtain ⟨rfl,rfl⟩ := g.boundary.only_edge hx hy hadj; exact .inr ⟨rfl,he⟩

/-- Away from the first cell, the *entire* ordinary flag lies in the
ordinary side, including all outer neighbor centers and bond interiors. -/
theorem body_subset_side (k : ℕ) (sub : J ⊆ S) (hv : v ∉ J) : K.body k J ⊆ K.side k S := by
  rintro (x | c | ⟨e,j⟩) h
  · exact by_contra (fun hn => hv (g.around_escape sub h hn).1)
  · exact sub h
  · obtain ⟨x,hx,hm⟩ := h
    exact (g.bond_cases (sub hx) hm).resolve_right (fun hh => hv (hh.1 ▸ hx))

def bodySideCopy (k : ℕ) (sub : J ⊆ S) (hv : v ∉ J) :
    (K.GraphOn k (K.body k J)).Copy (K.GraphOn k (K.side k S)) :=
  ((K.phys k).induceHomOfLE (g.body_subset_side k sub hv)).toCopy

@[simp] theorem bodySideCopy_val (k : ℕ) (sub : J ⊆ S) (hv : v ∉ J) (a : ↥(K.body k J)) :
    (g.bodySideCopy k sub hv a).val = a.val := rfl

theorem body_union_piece (k : ℕ) (sub : J ⊆ S) : K.body k (I ∪ J) = K.body k I ∪ K.sidePiece k S J := by
  rw [K.body_union]; ext a
  refine ⟨fun h => ?_, fun h => h.elim Or.inl (fun hp => Or.inr hp.1)⟩
  rcases h with h | h
  · exact Or.inl h
  · by_cases hs : a ∈ K.side k S
    · exact Or.inr ⟨h,hs⟩
    · left; rcases a with x | c | ⟨e,j⟩
      · obtain ⟨_,rfl⟩ := g.around_escape sub h hs; exact K.mem_around.mpr (.inl g.past)
      · exact (hs (sub h)).elim
      · obtain ⟨x,hx,hm⟩ := h; obtain ⟨_,he⟩ := (g.bond_cases (sub hx) hm).resolve_left hs
        exact ⟨u,g.past,he ▸ Sym2.mem_mk_right ..⟩

theorem body_inter_piece (k : ℕ) (hv : v ∈ J) : K.body k I ∩ K.sidePiece k S J = {K.center k v} := by
  have eq := g.frame_inter_side k id; rw [K.frame_id] at eq
  ext a; constructor
  · rintro ⟨ho,_,hs⟩; exact eq ▸ (show a ∈ K.body k I ∩ K.side k S from ⟨ho,hs⟩)
  · rintro rfl; exact ⟨g.first_mem_around, K.mem_around.mpr (.inl hv),g.boundary.inside⟩

theorem old_frame_subset_successor (k : ℕ) (σ : K.A → K.A) (J : Finset K.A) :
    K.frame k I σ ⊆ K.frame k (I ∪ J) (K.shift σ v u) := by
  rintro a ⟨hb,hf⟩
  refine ⟨K.body_union k I J ▸ Or.inl hb,?_⟩; rcases a with x | c | ej
  · trivial
  · exact (K.shift_of_ne σ u (fun he : c.val = v => g.first_notMem_old (he ▸ hb))).trans hf
  · trivial

theorem first_anchor_notMem_successor (k : ℕ) (σ : K.A → K.A) (J : Finset K.A) :
    K.anchor k v ∉ K.frame k (I ∪ J) (K.shift σ v u) := by
  rw [K.anchor_of_cell k g.first, K.short_mem_frame]; exact fun h => g.boundary.adj.ne.symm ((K.shift_first ..).symm.trans h.2)

/-- Exact description of the successor. Old decoration arrows are unchanged;
the new piece contributes its *sideMap* labels, not its literal short at `v`. -/
theorem successor_frame_eq (hk : 2 ≤ k) (hσ : K.Decoration I σ) (sub : J ⊆ S) :
    K.frame k (I ∪ J) (K.shift σ v u) = K.frame k I σ ∪ K.sideMap k v u '' K.sidePiece k S J := by
  ext a; constructor
  · intro ha; have hb := ha.1; rw [g.body_union_piece k sub] at hb
    rcases hb with ho | hp
    · left; refine ⟨ho,?_⟩; rcases a with x | c | ej
      · trivial
      · exact (K.shift_of_ne σ u (fun he : c.val = v => g.first_notMem_old (he ▸ ho))).symm.trans ha.2
      · trivial
    · exact Or.inr ⟨a,hp,K.sideMap_of_ne (fun he => g.first_anchor_notMem_successor k σ J (he ▸ ha)) _⟩
  · rintro (h | ⟨b,hb,rfl⟩)
    · exact g.old_frame_subset_successor k σ J h
    · by_cases he : b = K.anchor k v
      · subst b; rw [K.sideMap_first]; exact g.old_frame_subset_successor k σ J (g.predecessor_mem_frame hk σ)
      · rw [K.sideMap_of_ne he]; refine ⟨K.body_union k I J ▸ Or.inr hb.1,?_⟩
        rcases b with x | c | ej
        · trivial
        · have hn : c.val ≠ v := fun hh => he (((K.anchor_eq_short_iff k v c).mpr hh.symm).symm)
          exact (K.shift_of_ne σ u hn).trans (hσ.eq_self_of_notMem (g.notMem_old_of_mem_side hb.2))
        · trivial

theorem successor_subset_extended (hk : 2 ≤ k) (hσ : K.Decoration I σ) (sub : J ⊆ S) :
    K.frame k (I ∪ J) (K.shift σ v u) ⊆ K.extended k I σ S v u := by
  rw [g.successor_frame_eq hk hσ sub]; exact Set.union_subset_union_right _ (Set.image_mono Set.inter_subset_right)

def successorCopy (hk : 2 ≤ k) (hσ : K.Decoration I σ) (sub : J ⊆ S) :
    (K.GraphOn k (K.frame k (I ∪ J) (K.shift σ v u))).Copy (K.GraphOn k (K.extended k I σ S v u)) :=
  ((K.phys k).induceHomOfLE (g.successor_subset_extended hk hσ sub)).toCopy

@[simp] theorem successorCopy_val (hk : 2 ≤ k) (hσ : K.Decoration I σ) (sub : J ⊆ S)
    (a : ↥(K.frame k (I ∪ J) (K.shift σ v u))) : (g.successorCopy hk hσ sub a).val = a.val := rfl

theorem successor_isTree (hk : 0 < k) (hI : K.Region I) (hJ : K.Region J) (hv : v ∈ J) (σ : K.A → K.A) :
    (K.GraphOn k (K.frame k (I ∪ J) (K.shift σ v u))).IsTree := K.frame_isTree hk (g.region_union hI hJ hv) _

/-- Old root positions except the newly absorbed boundary cell remain at
exactly the same sampling roles, including old projected shorts. -/
theorem framePos_shift_old (k : ℕ) (σ : K.A → K.A) (sub : J ⊆ S) {x : K.A}
    (ha : x ∈ K.around I) (hne : x ≠ v) :
    K.framePos k (I ∪ J) (K.shift σ v u) x = K.framePos k I σ x := by
  have hn : x ∉ J := fun h => hne (g.eq_first_of_mem_around_side ha (sub h))
  simp [framePos,hn,K.shift_of_ne σ u hne]

theorem framePos_old_mem_remainder (hk : 2 ≤ k) (hσ : K.Decoration I σ) {x : K.A}
    (ha : x ∈ K.around I) (hne : x ≠ v) : K.framePos k I σ x ∈ K.frameRemainder k I σ v := by
  refine ⟨K.framePos_mem (by omega) hσ ⟨x,ha⟩, fun he => hne (K.framePos_injective hk hσ ?_)⟩
  change K.framePos k I σ x = K.center k v at he
  simpa only [show K.framePos k I σ v = K.center k v from if_neg g.first_notMem_old] using he

/-- `z` is not a root position of the old decorated frame. In particular a
midpoint at length two is not already occupied by an old projected short. -/
theorem predecessor_ne_old_pos (hk : 2 ≤ k) (hσ : K.Decoration I σ) (x : K.A) :
    K.predecessor k v u ≠ K.framePos k I σ x := by
  intro he; have bad := congrArg (K.carrierPair k) he
  rw [show K.carrierPair k (K.predecessor k v u) = s(v,u) from K.carrierPair_fromEnd_cut g.boundary.adj (flagStepCut hk),
    K.carrierPair_framePos hk hσ] at bad
  rcases Sym2.eq_iff.mp bad with ⟨rfl,h⟩ | ⟨h,rfl⟩
  · exact g.boundary.adj.ne (h ▸ hσ.eq_self_of_notMem g.first_notMem_old).symm
  · exact g.old_arrow_ne_first hσ g.boundary.adj.ne.symm h.symm

/-- Inside the new part *including its first cell*, the ordinary true-root
labels are read through `sideMap`. Outside `J` on the side the sampling role
is just the ordinary center, whether or not the node is on the boundary. -/
theorem framePos_shift_side (k : ℕ) (hσ : K.Decoration I σ) (J : Finset K.A) {x : K.A} (hx : x ∈ S) :
    K.framePos k (I ∪ J) (K.shift σ v u) x = K.sideMap k v u (K.flagPos k J x) := by
  have hn := g.notMem_old_of_mem_side hx
  by_cases h : x ∈ J
  · by_cases he : x = v
    · subst x; simp [framePos, flagPos, h, g.boundary.adj.ne.symm, predecessor, flagStep]
    · simp [framePos, flagPos, h, K.shift_of_ne σ u he, hσ.eq_self_of_notMem hn, K.sideMap_other_anchor k u he]
  · simp [framePos, flagPos, h, hn, K.sideMap_center k u x g.first]

theorem framePos_shift_first (k : ℕ) (σ : K.A → K.A) (hv : v ∈ J) :
    K.framePos k (I ∪ J) (K.shift σ v u) v = K.predecessor k v u := by
  simp [framePos,hv,g.boundary.adj.ne.symm,predecessor,flagStep]

theorem framePos_shift_boundary (k : ℕ) (σ : K.A → K.A) {x : K.A} (hx : x ∈ S) (h : x ∉ J) :
    K.framePos k (I ∪ J) (K.shift σ v u) x = K.center k x := by simp [framePos,g.notMem_old_of_mem_side hx,h]

end Growth
end Erdos571.Upper.Kernel
