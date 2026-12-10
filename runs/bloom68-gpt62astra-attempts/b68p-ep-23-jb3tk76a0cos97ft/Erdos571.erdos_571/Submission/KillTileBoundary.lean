import Submission.KillTileFit

/-! Collision rules on the boundary of the fresh slices. Permanent labels live
in the reserved frame; all other boundary labels are *private* live port names
of the fitted satellites. -/
namespace E571.KillTile
open Finset SimpleGraph Chain Chain.Word Chain.Piece Abundance
noncomputable section

variable {n d M C l h t : ℕ} {W : Word} {b : Bool} {H : Host n}

lemma stamp_eq {S : Piece} {k : ℕ} {i j : Fin t} {v w : S.Vertex k}
    (eqn : stamp (Permanent k) i v.val = stamp (Permanent k) j w.val) :
    v = w ∧ (i = j ∨ Permanent k v.val) := by
  obtain rfl : v=w := Subtype.ext (congrArg (fun p : Name t => p.2) eqn)
  by_cases hp : Permanent k v.val
  · exact ⟨rfl,Or.inr hp⟩
  · exact ⟨rfl,Or.inl (by simpa only [stamp,if_neg hp,Prod.mk.injEq,Option.some.injEq,and_true] using eqn)⟩

lemma live_stamp {S : Piece} {k : ℕ} (ht : 0 < t) (p : Name t) (hp : Live S k (Permanent k) p) :
    ∃ (i : Fin t) (v : S.Vertex k), p = stamp (Permanent k) i v.val := by
  obtain ⟨tag,x⟩ := p
  cases tag with
  | none => exact ⟨⟨0,ht⟩,⟨x,hp.1⟩,by simp [stamp,hp.2.mp rfl]⟩
  | some i =>
    have hn : ¬ Permanent k x := fun h => Option.some_ne_none i (hp.2.mpr h)
    exact ⟨i,⟨x,hp.1⟩,by simp [stamp,hn]⟩

namespace Fitted
variable {F : Fibre W b l h H d M C} {ok : W.Valid l h} (S : Fitted F ok t)

lemma at_active (i : Fin t) (v : TV W l h) (ha : v.val ∈ W.active l h) :
    Live (outside W l h) W.k (Permanent W.k) (stamp (Permanent W.k) i v.val) ∧
      S.row i v = S.pl.get (stamp (Permanent W.k) i v.val) := by
  obtain ⟨e,ex,he⟩ := W.active_iff_port.mp ha
  obtain rfl : v = tip ok e ex := Subtype.ext he
  exact ⟨tip_live_out ok e ex i,S.fits i e ex⟩

lemma boundary (i : Fin t) (v : TV W l h) (hr : v ∈ W.testRoots l h) :
    (Permanent W.k v.val ∧ S.row i v = F.base v ∧ S.row i v ∈ F.reserved) ∨
    (Live (outside W l h) W.k (Permanent W.k) (stamp (Permanent W.k) i v.val) ∧
      S.row i v = S.pl.get (stamp (Permanent W.k) i v.val)) := by
  rcases mem_roots.mp hr with hp|ha
  · exact Or.inl ⟨hp,F.fixed _ (S.mem _) _ (perm_frame hp),F.perm_reserved (S.mem _) hp⟩
  · exact Or.inr (S.at_active i v ha)

lemma roots_clean {i j : Fin t} {u v : TV W l h} (hu : u ∈ W.testRoots l h) (hv : v ∈ W.testRoots l h)
    (he : S.row i u = S.row j v) : u = v ∧ (i = j ∨ Permanent W.k u.val) := by
  rcases S.boundary i u hu with ⟨hp,eq,hm⟩|⟨hl,eq⟩ <;> rcases S.boundary j v hv with ⟨_,eq',hm'⟩|⟨hl',eq'⟩
  · exact ⟨(F.copy F.mem).inj (eq.symm.trans (he.trans eq')),Or.inr hp⟩
  · exact (S.fresh _ hl' ((he.trans eq') ▸ hm)).elim
  · exact (S.fresh _ hl ((he.symm.trans eq) ▸ hm')).elim
  · exact stamp_eq (S.pl.clean hl hl' (eq.symm.trans (he.trans eq')))

/-- Block the entire old frame, in addition to all live satellite labels.
Unused slices of the oversized first satellite need not be blocked. -/
def block := (W.frameSet l h).image F.base ∪ used S.pl

lemma root_block {i : Fin t} {v : TV W l h} (hr : v ∈ W.testRoots l h) : S.row i v ∈ S.block := by
  rcases S.boundary i v hr with ⟨hp,eq,_⟩|⟨hl,eq⟩
  · rw [eq]; exact mem_union_left _ (mem_image_of_mem _ (mem_roots.mpr (perm_frame hp)))
  · exact mem_union_right _ ((mem_used S.pl _).mpr ⟨_,hl,eq.symm⟩)

end Fitted
end
end E571.KillTile
