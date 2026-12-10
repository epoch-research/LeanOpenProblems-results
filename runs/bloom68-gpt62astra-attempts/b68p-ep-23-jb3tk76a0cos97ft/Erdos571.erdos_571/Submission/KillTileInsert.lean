import Submission.KillTileFresh
import Submission.KillTileBoundary

/-! Restore the entire tile in each selected slice, including the last edge to
its active core. A penultimate used as a satellite guard is in `block` and
cannot reappear in a fresh tile interior. -/
namespace E571.KillTile
open Finset SimpleGraph Chain Chain.Word Chain.Piece Abundance
noncomputable section

/-- Room for the satellites *after* selection, the frame and `t`
entire old rows. This amplitude is independent even of the density loss. -/
def threshold (W : Word) (l h t : ℕ) :=
  (Fintype.card (TV W l h) + capacity (outside W l h) W.k t) + t*Fintype.card (TV W l h) + 1

namespace Fitted
variable {n d M C l h t : ℕ} {W : Word} {b : Bool} {H : Host n}
  {F : Fibre W b l h H d M C} {ok : W.Valid l h} (S : Fitted F ok t)

include S in
/-- Relabel the tile according to the permanent (target) roots, not the test
roots. Covers the whole candidate and empty complementary satellites. -/
theorem occurs [Nonempty (Fin n)] (ht : 0 < t) (room : threshold W l h t ≤ M) : W.Occurs H b t := by
  classical
  let R := W.testRoots l h
  have amp (i : Fin t) := (mem_ampleCopies.mp (F.ample _ (S.mem i))).2
  have blocks : S.block.card ≤ Fintype.card (TV W l h) + capacity (outside W l h) W.k t :=
    (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans (card_le_univ _)) (card_used S.pl))
  have size : S.block.card + t*Fintype.card (TV W l h) < M :=
    (Nat.lt_succ_of_le (Nat.add_le_add_right blocks _)).trans_le room
  obtain ⟨f,prop,free⟩ := fresh_rows S.row amp S.block size
  let cp (i : Fin t) := (prop i).1.toCopy
  have clean (i j : Fin t) (v w : TV W l h) : cp i v = cp j w ↔ v = w ∧ (i = j ∨ Permanent W.k v.val) := by
    change f i v = f j w ↔ _
    constructor
    · intro eqn; by_cases hij : i = j
      · subst j; exact ⟨(prop i).1.inj eqn,Or.inl rfl⟩
      by_cases hv : v ∈ R <;> by_cases hw : w ∈ R
      · exact S.roots_clean hv hw (((prop i).2.1 v hv).symm.trans (eqn.trans ((prop j).2.1 w hw)))
      · exact ((prop j).2.2 w hw (eqn ▸ ((prop i).2.1 v hv).symm ▸ S.root_block hv)).elim
      · exact ((prop i).2.2 v hv (eqn.symm ▸ ((prop j).2.1 w hw).symm ▸ S.root_block hw)).elim
      · exact (free i j hij v hv w hw eqn).elim
    · rintro ⟨rfl,hij|hp⟩
      · rw [hij]
      · have hr : v ∈ R := mem_roots.mpr (Or.inl hp)
        rw [(prop i).2.1 v hr,(prop j).2.1 v hr,F.fixed _ (S.mem i) _ (perm_frame hp),F.fixed _ (S.mem j) _ (perm_frame hp)]
  let tile : Pl H W (W.tile l h) t := Placement.ofSlices ht cp clean
  have lab (i : Fin t) (v : TV W l h) : tile.get (stamp (Permanent W.k) i v.val) = f i v :=
    Placement.ofSlices_stamp ht cp clean i v
  have orient : tile.Oriented (H := H) b := by
    intro p hp; obtain ⟨i,v,rfl⟩ := live_stamp ht p hp
    rw [lab]; exact (prop i).1.side v
  have m : S.pl.Matches tile := by
    constructor
    · intro p hp htile
      obtain ⟨i,v,rfl⟩ := live_stamp ht p htile
      have ha : v.val ∈ W.active l h := W.tile_overlap ok ▸ mem_inter.mpr ⟨hp.1,v.property⟩
      rw [lab,(prop i).2.1 v (mem_roots.mpr (Or.inr ha))]; exact (S.at_active i v ha).2.symm
    · intro p hp q hq eqn
      obtain ⟨i,v,rfl⟩ := live_stamp ht q hq
      rw [lab] at eqn
      by_cases hr : v ∈ R
      · rw [(prop i).2.1 v hr] at eqn
        rcases S.boundary i v hr with ⟨_,_,hm⟩|⟨hl,he⟩
        · exact (S.fresh p hp (eqn.symm ▸ hm)).elim
        · exact S.pl.clean hp hl (eqn.trans he)
      · exact ((prop i).2.2 v hr (eqn ▸ mem_union_right _ ((mem_used S.pl _).mpr ⟨p,hp,rfl⟩))).elim
  have union : outside W l h ∪ W.tile l h = W.shape := by rw [← W.split_tile ok]; unfold outside; ac_rfl
  apply (W.occurs_iff H b t).mpr
  rw [← union]; exact ⟨S.pl.glue tile m,S.oriented.glue orient m⟩

end Fitted
end
end E571.KillTile
