import Submission.E571.GrowthSpliceCore
import Submission.E571.Tile

/-! # The second sunflower: deterministic flag splicing

`Growth.splice_flagEvent` is the splice on actual injective homomorphisms of
`extended`. The tested tuple is the tuple of **any specified row**, on the
successor's **own** frame. `Growth.splice_flagAmple` gives the same conclusion
directly at `successorRoot`, for use with advance pruning.

For each ban choose one aligned row whose free side roles miss it. Reserve
that row's image, and draw one actual old flag at *its own* tuple. No other
trial row is reserved: `m + Nat.card (K.Role k)` suffices for the old threshold,
independently of the number of rows. The environment only needs to be used on
`frameRemainder`: agreement on the side anchors follows from their being pinned.
-/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Kernel.Growth
variable {K : Kernel} {k b m L : ℕ} {I J S : Finset K.A} {v u : K.A} {σ : K.A → K.A}
variable {V : Type*} {G : SimpleGraph V} {pin : Set (K.Role k)}
variable (g : K.Growth I S v u)
include g
local notation "W" => K.extended k I σ S v u

/-- Private roles in the assembled body. The shared center, formerly an old
boundary root, is now supplied as a **free side center**. A fixed side role
past the boundary of the tile is not added as a successor private role. -/
theorem splice_private_cases (tile : K.Tile k S pin J) (hv : v ∈ J) (a : ↥(K.body k (I ∪ J)))
    (ha : a ∉ Set.range (K.flagRoot k (I ∪ J))) :
    (∃ h : a.val ∈ K.body k I, (⟨a.val,h⟩ : ↥(K.body k I)) ∉ Set.range (K.flagRoot k I)) ∨
    (a.val ∈ K.sidePiece k S J ∧ a.val ∉ pin) := by
  by_cases hp : a.val ∈ K.sidePiece k S J
  · right; refine ⟨hp,tile.private_notMem_pin_of_mem_side ⟨a.val,hp.1⟩ hp.2 ?_⟩
    rintro ⟨r,he⟩
    have eq : K.flagPos k J r = a.val := congrArg Subtype.val he
    have hs : r.val ∈ S := by
      by_cases hj : r.val ∈ J
      · exact tile.sub hj
      · have h : K.flagPos k J r ∈ K.side k S := eq.symm ▸ hp.2
        rwa [flagPos,if_neg hj,K.center_mem_side] at h
    have mem : r.val ∈ K.around (I ∪ J) := by rw [K.around_union]; exact mem_union_right _ r.prop
    exact ha ⟨⟨r.val,mem⟩,Subtype.ext ((g.flagPos_union_side k J hs).trans eq)⟩
  · have cover : a.val ∈ K.body k I ∪ K.sidePiece k S J := g.body_union_piece k tile.sub ▸ a.prop
    left; refine ⟨cover.resolve_right hp,?_⟩
    rintro ⟨r,he⟩
    have eq : K.flagPos k I r = a.val := congrArg Subtype.val he
    by_cases first : r.val = v
    · have atFirst : a.val = K.center k v := by rw [← eq,first,flagPos,if_neg g.first_notMem_old]
      exact hp (atFirst.symm ▸ (show K.center k v ∈ K.sidePiece k S J from
        ⟨K.mem_around.mpr (.inl hv),g.boundary.inside⟩))
    · have mem : r.val ∈ K.around (I ∪ J) := by rw [K.around_union]; exact mem_union_left _ r.prop
      exact ha ⟨⟨r.val,mem⟩,Subtype.ext ((g.flagPos_union_old k tile.sub r.prop first).trans eq)⟩

/-- The successor tuple, not the whole successor frame, is common. In
particular the coordinate indexed by `v` is the short read at the frozen
predecessor, **not** the free center at which the old copy will be attached. -/
theorem splice_tuple_eq (hk : 2 ≤ k) (hσ : K.Decoration I σ) (tile : K.Tile k S pin J) (hv : v ∈ J)
    (anchors : ∀ x ∈ S, K.anchor k x ∈ pin) (F : Fin b → ↥W → V)
    (fixed : ∀ i j a, F i (K.remainderCopy k I σ S v u a) = F j (K.remainderCopy k I σ S v u a))
    (aligned : Aligned (K.side k S) pin (fun i => F i ∘ g.sideCopy hk σ)) (i j : Fin b) :
    F i ∘ g.successorRoot hk hσ tile.sub hv = F j ∘ g.successorRoot hk hσ tile.sub hv := by
  funext x; simp only [comp_apply]
  rcases g.splice_index_cases tile.sub hv x.prop with ⟨hi,hn⟩ | ⟨hj,hs⟩
  · rw [g.successorRoot_old hk hσ tile.sub hv x hi hn]; exact fixed i j _
  · rw [g.successorRoot_side hk hσ tile.sub hv x hs]
    exact aligned.fixed i j _ (tile.flagPos_mem_pin anchors hj hs)

/-- One ban and one fresh row. Every role used from the side (and every old
sampling root) is in the reserved row image. The old draw only has to keep
its private vertices out of this reserve and the given ban. -/
theorem splice_avoiding (hk : 2 ≤ k) (hσ : K.Decoration I σ) (tile : K.Tile k S pin J) (hv : v ∈ J)
    (row : (K.GraphOn k W).Copy G) (oldEvent : K.FlagEvent k I σ G L (row ∘ K.oldFrameCopy k I σ S v u))
    (ban : Finset V) (budget : ban.card + Nat.card (K.Role k) ≤ L)
    (free : ∀ x : ↥(K.side k S), x.val ∉ pin → row (g.sideCopy hk σ x) ∉ ban) :
    ∃ f : (K.GraphOn k (K.body k (I ∪ J))).Copy G,
      (∀ x, f (K.flagRoot k (I ∪ J) x) = row (g.successorRoot hk hσ tile.sub hv x)) ∧
       ∀ a, a ∉ Set.range (K.flagRoot k (I ∪ J)) → f a ∉ ban := by
  classical
  let images := univ.image row
  have mem (w : ↥W) : row w ∈ images := mem_image_of_mem row (mem_univ w)
  have size : images.card ≤ Nat.card (K.Role k) := calc
    _ ≤ (univ : Finset ↥W).card := card_image_le
    _ = Nat.card ↥W := by rw [card_univ,Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.card_le_card_of_injective (Subtype.val : ↥W → K.Role k) Subtype.val_injective
  have fits : (ban ∪ images).card ≤ L :=
    (card_union_le ..).trans ((Nat.add_le_add_left size _).trans budget)
  obtain ⟨old,roots,avoid⟩ := ((K.flagEvent_iff (by omega) hσ L _).mp oldEvent) (ban ∪ images) fits
  have off (a) (h : a ∉ Set.range (K.flagRoot k I)) : old a ∉ Set.range row := by
    rintro ⟨w,he⟩; exact avoid a h (mem_union_right _ (he ▸ mem w))
  obtain ⟨f,left,right⟩ := g.splice_bodyCopy hk hσ tile.sub hv row old roots off
  refine ⟨f,?_,?_⟩
  · intro x
    rcases g.splice_index_cases tile.sub hv x.prop with ⟨hi,hn⟩ | ⟨hj,hs⟩
    · let r : ↥(K.around I) := ⟨x.val,hi⟩
      have eq : (K.flagRoot k (I ∪ J) x).val = (K.flagRoot k I r).val := g.flagPos_union_old k tile.sub hi hn
      calc
        f (K.flagRoot k (I ∪ J) x) = old (K.flagRoot k I r) :=
          (left _ (eq.symm ▸ (K.flagRoot k I r).prop)).trans (congrArg old (Subtype.ext eq))
        _ = row (K.oldFrameCopy k I σ S v u (K.frameRoot (by omega) hσ r)) := roots r
        _ = row (g.successorRoot hk hσ tile.sub hv x) :=
          congrArg row (Subtype.ext (g.framePos_shift_old k σ tile.sub hi hn).symm)
    · let r : ↥(K.around J) := ⟨x.val,hj⟩
      have eq : (K.flagRoot k (I ∪ J) x).val = (K.flagRoot k J r).val := g.flagPos_union_side k J hs
      have piece : (K.flagRoot k J r).val ∈ K.sidePiece k S J :=
        ⟨(K.flagRoot k J r).prop,K.flagPos_mem_side k J hs⟩
      rw [right _ (eq.symm ▸ piece),g.successorRoot_side hk hσ tile.sub hv x hs]
      exact congrArg (fun y : ↥(K.side k S) => row (g.sideCopy hk σ y)) (Subtype.ext eq)
  · intro a ha
    rcases g.splice_private_cases tile hv a ha with ⟨h,priv⟩ | ⟨h,unpinned⟩
    · rw [left a h]; exact fun hit => avoid _ priv (mem_union_left _ hit)
    · rw [right a h]; exact free _ unpinned

section Rows
variable (hk : 2 ≤ k) (hσ : K.Decoration I σ) (tile : K.Tile k S pin J) (hv : v ∈ J)
variable (rows : Fin b → K.GraphOn k (K.extended k I σ S v u) →g G) (inj : ∀ i, Injective (rows i))
    (fixed : ∀ i j a, rows i (K.remainderCopy k I σ S v u a) = rows j (K.remainderCopy k I σ S v u a))
    (old : ∀ i, K.FlagEvent k I σ G L (rows i ∘ K.oldFrameCopy k I σ S v u))
    (aligned : Aligned (K.side k S) pin (fun i => rows i ∘ g.sideCopy hk σ))
    (anchors : ∀ x ∈ S, K.anchor k x ∈ pin)
    (count : m < b) (budget : m + Nat.card (K.Role k) ≤ L)
include hk hσ tile hv inj fixed old aligned anchors count budget

/-- Deterministic second sunflower in the tuple form of `rare_any_successor`.
Even if the tuple is read from row `i`, the old flag is always inserted at
the boundary value of the row chosen **after** seeing the ban. -/
theorem splice_flagAmple (i : Fin b) : K.FlagAmple k (I ∪ J) G m
    (rows i ∘ g.successorRoot hk hσ tile.sub hv) := by
  intro ban hban
  obtain ⟨j,hj⟩ := aligned.fresh_row ban (hban.trans_lt count)
  obtain ⟨f,roots,avoid⟩ := g.splice_avoiding hk hσ tile hv ((rows j).toCopy (inj j)) (old j) ban
    ((Nat.add_le_add_right hban _).trans budget) hj
  have eq := g.splice_tuple_eq hk hσ tile hv anchors (fun a => rows a) fixed aligned j i
  exact ⟨f,fun x => (roots x).trans (congrFun eq x),avoid⟩

/-- The exact event on the specified row restricted to the successor frame.
No hom on all ambient roles, unproved geometry, or freshness across all
trial rows is required. -/
theorem splice_flagEvent (i : Fin b) : K.FlagEvent k (I ∪ J) (K.shift σ v u) G m
    (rows i ∘ g.successorCopy hk hσ tile.sub) :=
  (K.flagEvent_iff (by omega) (g.decoration_shift hσ hv) m _).mpr
    (g.splice_flagAmple hk hσ tile hv rows inj fixed old aligned anchors count budget i)

end Rows
end Erdos571.Upper.Kernel.Growth
