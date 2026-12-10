import Submission.Light.PLBranchPins

/-! # Distinguish the short leaf, its actual key, and its retained port -/
namespace PP.PL
open Finset
noncomputable section
open Classical
variable {T : Page} {P : Pin T}
structure Shape (P : Pin T) where
  I : Block T
  hk : 2≤ T.k
  guard : Guard I P

namespace Shape
variable (B : Shape P)
def shift (r : Ray) := B.I.rp r (T.k-1)∈P.val
def N (r : Ray) := if B.shift r then T.k-1 else T.k
def A (r : Ray) := if B.shift r then T.k-2 else T.k
def cut (r : Ray) := r=Ray.left ∨ r=.right
def Qn (r : Ray) := if cut r then B.A r-1 else B.N r
def dom := B.I.model B.N
def Q := B.I.model B.Qn
include B in
lemma pos : 0< T.k := (Nat.zero_lt_two.trans_le B.hk)
lemma big {r} (hr : r∈B.I.rays) (hs : B.shift r) : 4≤ T.k := by
  have hk := B.hk; exact (B.guard.near r hr _ (by omega) (by omega) hs).2
lemma lengths {r} (hr : r∈B.I.rays) : 2≤ B.A r ∧ B.A r≤ B.N r ∧ B.N r≤ T.k ∧ 1≤ B.Qn r ∧ B.Qn r≤ B.N r := by
  have hk := B.hk; by_cases hs : B.shift r
  · have hh := B.big hr hs; simp [A,N,Qn,hs]; split_ifs <;> omega
  · simp [A,N,Qn,hs]; split_ifs <;> omega
lemma nLe (r) : B.N r≤ T.k := by simp [N]; split_ifs <;> omega
lemma qLe {r} (hr : r∈B.I.rays) : B.Qn r≤T.k := (B.lengths hr).2.2.2.2.trans (B.nLe r)
lemma qsub : B.Q⊆B.dom := B.I.model_mono (fun _ hr => (B.lengths hr).2.2.2.2)
lemma sub : B.dom⊆B.I.full := B.I.model_mono (fun r _ => B.nLe r)
lemma inX {x} (hx : x∈B.I.base.vertices) : x∈B.I.X ↔ x.Root := by
  have I := B.I; cases x with
  | hub i | direct i | tip i j => simp_all [Block.X,Block.base,Block.C,Page.roots,Page.sub] <;> tauto
  | mid l s => simp [Block.X,Page.roots]
lemma anchored_base {x} (hx : x∈B.I.base.vertices) : (x∈B.I.O ∨ x∈B.I.X) ↔ x∈P.val := by
  rw [B.inX hx,B.guard.base x hx]; simp [B.I.base_not_ext hx]
lemma anchor_end {r} (hr : r∈B.I.rays) : B.I.endp r∈B.I.O ∨ B.I.endp r∈B.I.X := by
  cases r with
  | left => exact Or.inl (B.I.ext_ray hr (Or.inl rfl))
  | right => exact Or.inl (B.I.ext_ray hr (Or.inr rfl))
  | arm i j => obtain ⟨hi,hj⟩ := (B.I.rArm ..).mp hr; exact Or.inr (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ (mem_range.mpr hj)⟩))
lemma anchored_ray {r} (hr : r∈B.I.rays) {s} (hs : 0< s) (ht : s≤ T.k) :
    (B.I.rp r s∈B.I.O ∨ B.I.rp r s∈B.I.X) ↔ s=T.k := by
  refine ⟨?_,fun h => by rw [h,B.I.endRay B.pos hr]; exact B.anchor_end hr⟩
  rintro (ho|hx)
  · exact (B.I.ray_ext hr hs ht ho).1
  by_contra! he; have H := B.I.xRoot hx; rw [B.I.midRay hs (by omega)] at H; exact H
lemma pinned_ray {r} (hr : r∈B.I.rays) {s} (hs : 0< s) (ht : s≤ B.N r) : B.I.rp r s∈P.val ↔ s=B.N r := by
  have hn := B.nLe r; have hk := B.hk
  by_cases sh : B.shift r
  · have en : B.N r=T.k-1 := if_pos sh; have hbig := B.big hr sh
    refine ⟨fun p => ((B.guard.near _ hr s hs (by omega) p).1.trans en.symm),fun e => ?_⟩
    rw [e,en]; exact sh
  · have en : B.N r=T.k := if_neg sh
    refine ⟨?_,fun e => by rw [e,en,B.I.endRay B.pos hr]; exact B.guard.ends _ hr⟩
    intro p; by_contra! he
    have h := (B.guard.near _ hr s hs (by omega) p).1; exact sh (by change B.I.rp r (T.k-1)∈P.val; rwa [← h])

def foot : Foot T P where
  dom := B.dom
  leaves := B.dom.filter (·∈P.val)
  sub := B.sub.trans B.I.fullSub
  lsub := filter_subset ..
  pinned := fun _ hp => (mem_filter.mp hp).2
  free := by intro p hp; obtain ⟨h,hn⟩ := mem_sdiff.mp hp; exact mem_sdiff.mpr ⟨B.I.fullSub (B.sub h),fun e => hn (mem_filter.mpr ⟨h,e⟩)⟩
  nonempty := by
    have hm : Pos.hub B.I.a∈B.I.base.vertices := (has_hub ..).mpr (mem_Ico.mpr ⟨le_rfl,B.I.pos⟩)
    exact ⟨_,mem_sdiff.mpr ⟨B.I.model_base hm,fun hp => ((B.guard.base _ hm).mp (mem_filter.mp hp).2 : False)⟩⟩
  f := B.dom.card-1
  edges_le := by have hh := card_le_card (B.sub.trans B.I.fullSub); have e := size_page (B.I.lo.trans_lt (B.I.pos.trans_le B.I.hi)) B.pos; omega
lemma size : B.foot.f+1=B.foot.dom.card := by have hh := B.foot.nonempty; obtain ⟨p,hp⟩ := hh; have h := card_pos.mpr ⟨p,(mem_sdiff.mp hp).1⟩; exact Nat.sub_add_cancel h
lemma Dleaf (x : B.foot.dom) : x.val∈B.foot.leaves ↔ x.val∈P.val := mem_filter.trans (and_iff_right x.prop)

def missing := B.I.full\B.dom
lemma missing_spec (a : B.missing) : ∃ r∈B.I.rays, B.shift r ∧ B.I.rp r T.k=a.val := by
  obtain ⟨h,hn⟩ := mem_sdiff.mp a.prop; rcases B.I.inModel.mp h with hb|⟨r,hr,s,hs,ht,eq⟩
  · exact (hn (B.I.model_base hb)).elim
  have hlen : ¬s≤ B.N r := fun h => hn (eq ▸ B.I.model_ray B.pos hr h)
  by_cases sh : B.shift r
  · refine ⟨r,hr,sh,?_⟩; have e : B.N r=T.k-1 := if_pos sh; have H : s=T.k := by omega
    rwa [← H]
  · have e : B.N r=T.k := if_neg sh; omega

def rayOf (a : B.missing) := (B.missing_spec a).choose
lemma ray_spec (a : B.missing) : B.rayOf a∈B.I.rays ∧ B.shift (B.rayOf a) ∧ B.I.rp (B.rayOf a) T.k=a.val := (B.missing_spec a).choose_spec
lemma missing_end {r} (hr : r∈B.I.rays) (sh : B.shift r) : B.I.rp r T.k∈B.missing := by
  apply mem_sdiff.mpr; refine ⟨B.I.model_ray B.pos hr le_rfl,?_⟩
  intro h; have := (B.I.mem_model_iff (fun r _ => B.nLe r) hr B.pos le_rfl).mp h; have e : B.N r=T.k-1 := if_pos sh; have := B.pos; omega
lemma ray_eq {r} (hr : r∈B.I.rays) (a : B.missing) (eq : a.val=B.I.rp r T.k) : B.rayOf a=r :=
  (B.I.rpUnique (B.ray_spec a).1 hr B.pos le_rfl B.pos le_rfl ((B.ray_spec a).2.2.trans eq)).1

def shortPos (r) (hr : r∈B.I.rays) : B.foot.dom := ⟨_,B.I.model_ray B.pos hr (le_rfl : B.N r≤ B.N r)⟩
def keyPos (r) (hr : r∈B.I.rays) : B.foot.dom := ⟨_,B.I.model_ray B.pos hr (B.lengths hr).2.1⟩

end Shape
end
end PP.PL
