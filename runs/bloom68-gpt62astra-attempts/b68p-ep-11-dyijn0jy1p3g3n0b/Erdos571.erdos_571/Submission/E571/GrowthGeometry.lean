import Submission.E571.GrowthSuccessor
import Submission.E571.GrowthEnv

/-! # Geometry and counts for strict growth of a rooted cut flag

* `side_isTree`, `card_side`, `side_degree_one_iff`: the ordinary experiment.
* `Growth.sideCopy`, `oldFrameCopy`, `Growth.frame_inter_sideImage`,
  `Growth.remainder_isTree`, `Growth.extended_isTree`, `Growth.scale_extended`:
  its placement against the old, possibly decorated frame.
* `Growth.body_subset_side`, `Growth.body_union_piece`, `Growth.body_edge_cover`:
  the ordinary lower-height test and the *actual*, unprojected successor.
* `Growth.region_union`, `Growth.card_lt_union`, `Growth.decoration_shift`,
  `Growth.successor_frame_eq`, `Growth.successorCopy`, `Growth.successorRoot`:
  the larger flag's own sampling scaffold and designated positions.
* `Growth.env_card`, `Growth.env_rare`: the normalized-count bound with the
  frame remainder and the `S.erase v` side colors frozen. No alignment or
  conditional sampling assumption enters these theorems.
-/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Kernel
variable (K : Kernel) {k : ℕ} {I J S : Finset K.A} {v u : K.A} {σ : K.A → K.A}

theorem flagPos_mem_side (k : ℕ) (J : Finset K.A) {x : K.A} (hx : x ∈ S) :
    K.flagPos k J x ∈ K.side k S := by unfold flagPos; split <;> simpa using hx

/-- In the actual flag, *either* endpoint in the region buys the full bond. -/
theorem fromEnd_mem_body (hk : 0 < k) {x y : K.A} (h : K.D.Adj x y) (hi : x ∈ I ∨ y ∈ I)
    (j : Fin (k+1)) : K.fromEnd k x y j ∈ K.body k I := by
  rw [← K.frame_id]; rcases hi with hx | hy
  · exact K.fromEnd_mem_frame hk id hx h j
  · rw [← K.fromEnd_rev k h.symm j]; exact K.fromEnd_mem_frame hk id hy h.symm _

/-- At length at least two every path edge sees a strict interior. Thus the
presence of both of its roles in a body certifies incidence with the region. -/
theorem incident_of_body_step (hk : 2 ≤ k) {x y : K.A} (h : K.D.Adj x y) (j : Fin k)
    (ha : K.fromEnd k x y j.castSucc ∈ K.body k I) (hb : K.fromEnd k x y j.succ ∈ K.body k I) :
    x ∈ I ∨ y ∈ I := by
  rw [← K.frame_id] at ha hb
  by_cases hz : j.castSucc = 0
  · have hlast : j.succ ≠ Fin.last k := by
      intro he; have : j.val + 1 = k := congrArg Fin.val he; have : j.val = 0 := congrArg Fin.val hz; omega
    exact (K.fromEnd_cut_mem_frame_iff h ⟨j.succ,j.succ_ne_zero,hlast⟩).mp hb
  · exact (K.fromEnd_cut_mem_frame_iff h ⟨j.castSucc,hz,j.castSucc_ne_last⟩).mp ha

/-- All potential successors for a specified ordinary side. -/
abbrev GrowthPart (S : Finset K.A) (v : K.A) := {J : Finset K.A // K.Region J ∧ J ⊆ S ∧ v ∈ J}

namespace Growth
variable {K} (g : K.Growth I S v u)
include g

/-- No edge of the actual successor needs one private endpoint from each
piece: it is an edge of the old actual flag or an edge of the ordinary side
piece. Together with `body_inter_piece` this is a gluing interface at `v`.
The inward bond belongs to the old actual copy, *not* to the sampled side. -/
theorem body_edge_cover (hk : 2 ≤ k) (sub : J ⊆ S) {a b : K.Role k} (ha : a ∈ K.body k (I ∪ J))
    (hb : b ∈ K.body k (I ∪ J)) (h : (K.phys k).Adj a b) :
    (a ∈ K.body k I ∧ b ∈ K.body k I) ∨ (a ∈ K.sidePiece k S J ∧ b ∈ K.sidePiece k S J) := by
  have hp : 0 < k := by omega
  have spoke (c : K.Cell) (hc : c.val ∈ I ∪ J) :
      (K.center k c ∈ K.body k I ∧ K.short k c ∈ K.body k I) ∨
      (K.center k c ∈ K.sidePiece k S J ∧ K.short k c ∈ K.sidePiece k S J) := by
    rcases mem_union.mp hc with hx | hx
    · exact .inl ⟨K.mem_around.mpr (.inl hx),hx⟩
    · exact .inr ⟨⟨K.mem_around.mpr (.inl hx), sub hx⟩, hx, sub hx⟩
  rcases (K.phys_adj_iff_spoke_or_step k _ _).mp h with ⟨c,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨x,y,j,hxy,rfl,rfl⟩
  · exact spoke c hb
  · exact (spoke c ha).imp And.symm And.symm
  · by_cases old : x ∈ I ∨ y ∈ I
    · exact .inl ⟨K.fromEnd_mem_body hp hxy old _, K.fromEnd_mem_body hp hxy old _⟩
    · have inc := K.incident_of_body_step hk hxy j ha hb
      have inJ : x ∈ J ∨ y ∈ J := by simp only [mem_union] at inc; tauto
      have stays {s t : K.A} (hs : s ∈ J) (hst : K.D.Adj s t) (ht : t ∉ I) : t ∈ S := by
        by_contra hn; exact ht ((g.boundary.only_edge (sub hs) hn hst).2 ▸ g.past)
      have both : x ∈ S ∧ y ∈ S := inJ.elim
        (fun hx => ⟨sub hx, stays hx hxy (fun hy => old (.inr hy))⟩)
        (fun hy => ⟨stays hy hxy.symm (fun hx => old (.inl hx)),sub hy⟩)
      exact .inr ⟨⟨K.fromEnd_mem_body hp hxy inJ _,K.fromEnd_mem_side hp hxy both.1 both.2 _⟩,
        K.fromEnd_mem_body hp hxy inJ _,K.fromEnd_mem_side hp hxy both.1 both.2 _⟩

/-- Even after including the ordinary side in the extension, a tested body
missing `v` is included by its literal labels. -/
theorem sideCopy_bodySideCopy_val (hk : 2 ≤ k) (σ : K.A → K.A) (sub : J ⊆ S) (hv : v ∉ J) (a : ↥(K.body k J)) :
    (g.sideCopy hk σ (g.bodySideCopy k sub hv a)).val = a.val := by
  apply K.sideMap_of_ne
  intro he; rw [K.anchor_of_cell k g.first] at he
  exact hv (show K.short k ⟨v,g.first⟩ ∈ K.body k J from he ▸ a.prop)

/-- A successor tuple coordinate as an actual vertex of the extended tree. -/
def successorRoot (hk : 2 ≤ k) (hσ : K.Decoration I σ) (sub : J ⊆ S) (hv : v ∈ J) (x : ↥(K.around (I ∪ J))) :
    ↥(K.extended k I σ S v u) := g.successorCopy hk hσ sub (K.frameRoot (by omega) (g.decoration_shift hσ hv) x)

@[simp] theorem successorRoot_val (hk : 2 ≤ k) (hσ : K.Decoration I σ) (sub : J ⊆ S) (hv : v ∈ J) (x : ↥(K.around (I ∪ J))) :
    (g.successorRoot hk hσ sub hv x).val = K.framePos k (I ∪ J) (K.shift σ v u) x := rfl

theorem successorRoot_old (hk : 2 ≤ k) (hσ : K.Decoration I σ) (sub : J ⊆ S) (hv : v ∈ J)
    (x : ↥(K.around (I ∪ J))) (hx : x.val ∈ K.around I) (hn : x.val ≠ v) :
    g.successorRoot hk hσ sub hv x = K.remainderCopy k I σ S v u ⟨_,g.framePos_old_mem_remainder hk hσ hx hn⟩ :=
  Subtype.ext (g.framePos_shift_old k σ sub hx hn)

theorem successorRoot_side (hk : 2 ≤ k) (hσ : K.Decoration I σ) (sub : J ⊆ S) (hv : v ∈ J)
    (x : ↥(K.around (I ∪ J))) (hx : x.val ∈ S) :
    g.successorRoot hk hσ sub hv x = g.sideCopy hk σ ⟨_,K.flagPos_mem_side k J hx⟩ :=
  Subtype.ext (g.framePos_shift_side k hσ J hx)

theorem successorRoot_first (hk : 2 ≤ k) (hσ : K.Decoration I σ) (sub : J ⊆ S) (hv : v ∈ J) :
    g.successorRoot hk hσ sub hv ⟨v,K.mem_around.mpr (.inl (mem_union_right I hv))⟩ =
      K.remainderCopy k I σ S v u ⟨_,g.predecessor_mem_remainder hk σ⟩ := Subtype.ext (g.framePos_shift_first k σ hv)

/-- Any actual successor-root index is covered by `successorRoot_old` or
`successorRoot_side`. There is no unidentified position just outside `S`. -/
theorem successor_index_cases (sub : J ⊆ S) {x : K.A} (hx : x ∈ K.around (I ∪ J)) :
    (x ∈ K.around I ∧ x ≠ v) ∨ x ∈ S := by
  by_cases hs : x ∈ S
  · exact .inr hs
  · left; refine ⟨?_, fun he => hs (he ▸ g.boundary.inside)⟩
    rw [K.around_union, mem_union] at hx
    exact hx.elim id (fun h => (g.around_escape sub h hs).2 ▸ K.mem_around.mpr (.inl g.past))

/-- Transfer all specified larger-flag tests *before* choosing any side
component. Each threshold is tested on its own decorated sampling tree. -/
theorem rare_any_successor {β : ℝ} (H : HostSeq β) (hk : 2 ≤ k) (hI : K.Region I) (hσ : K.Decoration I σ)
    (m : K.GrowthPart S v → ℕ)
    (tests : ∀ J : K.GrowthPart S v, H.Rare (K.GraphOn k (K.frame k (I ∪ J.val) (K.shift σ v u)))
      (fun i => K.FlagEvent k (I ∪ J.val) (K.shift σ v u) (H.G i) (m J))) :
    H.Rare (K.GraphOn k (K.extended k I σ S v u)) (fun i f => ∃ J : K.GrowthPart S v,
      K.FlagAmple k (I ∪ J.val) (H.G i) (m J) (f ∘ g.successorRoot hk hσ J.prop.2.1 J.prop.2.2)) := by
  apply H.rare_exists
  intro J
  have h := H.rare_lift (g.successor_isTree (by omega : 0 < k) hI J.prop.1 J.prop.2.2 σ)
    (g.extended_isTree hk hI σ) (g.successorCopy hk hσ J.prop.2.1) (tests J)
  refine H.rare_mono _ ?_ h; intro i f hf
  exact (K.flagEvent_iff (by omega : 0 < k) (g.decoration_shift hσ J.prop.2.2) _ _).mpr hf

end Growth
end Erdos571.Upper.Kernel
