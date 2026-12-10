import Submission.Erdos571.DualLargeSkeleton
import Submission.Erdos571.DualLargeAvoid

/-! Reserve precisely the pole skeleton and its marks, and then route each
central edge. All the other vertices of the sampled pole walks are discarded. -/
namespace E571Work.Dual.Large
open Finset Function
noncomputable section
open scoped Classical
variable {U E V M : Type} [Fintype U] [Fintype V] {F : Frame U E} {s h : ℕ} {H : Host V M}

namespace Skeleton
variable (S : Skeleton F s H h)

abbrev poleLab (u : U) := H.marks (S.v (.inr (F.side u))) (S.v (.inl u))

def reserve : Finset (V ⊕ M) :=
  univ.image (fun z ↦ Sum.inl (S.v z)) ∪ univ.biUnion (fun u ↦ (S.poleLab u).image Sum.inr)

lemma vertex_reserved (z : U ⊕ Bool) : Sum.inl (S.v z) ∈ S.reserve :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ z))

lemma mark_reserved (u : U) {m : M} (hm : m ∈ S.poleLab u) : Sum.inr m ∈ S.reserve :=
  mem_union_right _ (mem_biUnion.mpr ⟨u,mem_univ _,mem_image_of_mem _ hm⟩)

lemma reserve_size {b B : ℕ} (hb : Bounded H b B) :
    S.reserve.card ≤ Fintype.card (U ⊕ Bool) + Fintype.card U * b := by
  apply (card_union_le ..).trans; apply add_le_add card_image_le
  simpa only [card_univ] using card_biUnion_le_card_mul univ
    (fun u ↦ (S.poleLab u).image (Sum.inr : M → V ⊕ M)) b
    (fun u _ ↦ card_image_le.trans (hb.1 _ _ (S.adj u)))

end Skeleton

/-- Size of each rich packing. The terms pay for the old vertices and two
poles, pole-edge marks, and all interiors and marks routed at earlier edges. -/
def packSize (U E : Type) [Fintype U] [Fintype E] (s b : ℕ) : ℕ :=
  Fintype.card (U ⊕ Bool) + Fintype.card U*b + Fintype.card E*(s+(s+1)*b) + 2

/-- Realize the frame from a set of fully routed, mutually noninterfering
central edges. The natural edge orientations need not be colour-sorted. -/
lemma fit_of_routing (S : Skeleton F s H h) (p : E → Route V (s+1))
    (hp : ∀ e, (p e ∈ routes H (s+1) (S.v (.inl (F.src e))) (S.v (.inl (F.dst e))) ∧ goodRoute H (p e)) ∧
      Disjoint (bag H (p e)) S.reserve)
    (hc : Pairwise (fun e d ↦ Disjoint (bag H (p e)) (bag H (p d)))) : Fit (dual F s) H := by
  have good (e : E) := (hp e).1.2
  have start (e : E) := (route_spec (hp e).1.1).2.1
  have stop (e : E) := (route_spec (hp e).1.1).2.2
  let w (z : E × Fin s) := p z.1 (innerPos z.2)
  let f : DV U E s → V := Sum.elim S.v w
  have hpos (e : E) (i : Fin (s+2)) : f (atPos F s e i) = p e i := by
    unfold atPos; split_ifs with h₀ h₁
    · have he : i = 0 := Fin.ext h₀; rw [he]; exact (start e).symm
    · have he : i = Fin.last (s+1) := Fin.ext h₁; rw [he]; exact (stop e).symm
    · change p e (innerPos ⟨i.val-1,_⟩) = p e i
      apply congrArg (p e); apply Fin.ext; dsimp [innerPos]; omega
  have vertex_mem (e : E) (i : Fin s) : Sum.inl (p e (innerPos i)) ∈ bag H (p e) :=
    (inl_mem_bag ..).mpr ⟨i,rfl⟩
  have mark_mem (e : E) (i : Fin (s+1)) {m : M} (hm : m ∈ lab H (p e) i) : Sum.inr m ∈ bag H (p e) :=
    (inr_mem_bag ..).mpr ⟨i,hm⟩
  have hi : Injective f := by
    apply Sum.elim_injective.mpr; refine ⟨S.inj, ?_, ?_⟩
    · rintro ⟨e,i⟩ ⟨d,j⟩ he
      change p e (innerPos i) = p d (innerPos j) at he
      by_cases hed : e = d
      · subst d; have ht := congrArg Fin.val ((good e).2.1 he)
        exact Prod.ext rfl (Fin.ext (by simpa [innerPos] using ht))
      · exact (disjoint_left.mp (hc hed) (vertex_mem e i) (he ▸ vertex_mem d j)).elim
    · rintro z ⟨e,i⟩ he
      change S.v z = p e (innerPos i) at he
      exact disjoint_left.mp (hp e).2 (vertex_mem e i) (he ▸ S.vertex_reserved z)
  have side₀ (e : E) : H.side (p e 0) = false := by rw [start, S.side]; simp [sideD, F.src_side]
  let listD (j : DE U E s) := H.marks (f (endsD F s j).1) (f (endsD F s j).2)
  have poleLab (u : U) : listD (.inl u) = S.poleLab u := rfl
  have armLab (e : E) (i : Fin (s+1)) : listD (.inr (e,i)) = lab H (p e) i := by
    dsimp only [listD,endsD,lab]; rw [hpos,hpos]
  have across (u : U) (e : E) (i : Fin (s+1)) : Disjoint (S.poleLab u) (lab H (p e) i) :=
    disjoint_left.mpr fun _ hm hm' ↦ disjoint_left.mp (hp e).2 (mark_mem e i hm') (S.mark_reserved u hm)
  apply fit_dual F s H f hi
  · rintro (z|⟨e,i⟩)
    · exact S.side z
    · change H.side (p e (innerPos i)) = decide (i.val%2=0)
      rw [side_along H _ (good e).1, side₀]
      simp only [innerPos, Fin.val_succ, Fin.val_castSucc]
      by_cases hi : i.val%2=0
      · have ho : (i.val+1)%2 ≠ 0 := by omega
        simp [hi,ho]
      · have ho : (i.val+1)%2 = 0 := by omega
        simp [hi,ho]
  · rintro (u|⟨e,i⟩)
    · exact S.adj u
    · simp only [endsD,hpos]; exact (good e).1 i
  · intro j j' hne; change Disjoint (listD j) (listD j')
    rcases j with u|⟨e,i⟩ <;> rcases j' with t|⟨d,j⟩
    · rw [poleLab,poleLab]; exact S.clean (fun he ↦ hne (congrArg Sum.inl he))
    · rw [poleLab,armLab]; exact across ..
    · rw [armLab,poleLab]; exact (across ..).symm
    · rw [armLab,armLab]; by_cases hed : e = d
      · subst d; exact (good e).2.2 fun hi ↦ hne (by rw [hi])
      · exact disjoint_left.mpr fun _ hm hm' ↦ disjoint_left.mp (hc hed) (mark_mem e i hm) (mark_mem d j hm')

/-- Turn the rich endpoint supplies into actual disjoint routes and a `Fit`.
Only the edge-list size part of boundedness is needed in this branch. -/
theorem fit_of_skeleton [Fintype E] {b B : ℕ} (hb : Bounded H b B)
    (S : Skeleton F s H (packSize U E s b)) : Fit (dual F s) H := by
  let L := s+(s+1)*b
  let ok (e : E) (p : Route V (s+1)) := p ∈ routes H (s+1) (S.v (.inl (F.src e))) (S.v (.inl (F.dst e))) ∧ goodRoute H p
  have size (e p) (hm : ok e p) : (bag H p).card ≤ L := bag_size hb hm.2.1
  have supply (e : E) (K : Finset (V ⊕ M)) (hK : K.card ≤ S.reserve.card + Fintype.card E * L) :
      ∃ p, ok e p ∧ Disjoint (bag H p) K := by
    have hcap := S.reserve_size hb
    have hh : K.card < packSize U E s b := by dsimp only [L] at hK; unfold packSize; omega
    obtain ⟨p,hm,hg,hd⟩ := rich_avoids H (by unfold packSize; omega) (S.rich e) K hh
    exact ⟨p,⟨hm,hg⟩,hd⟩
  obtain ⟨p,hp,hc⟩ := greedy_bags (fun _ ↦ S.v (.inr false)) (bag H) ok S.reserve L size supply
  exact fit_of_routing S p hp hc

end
end E571Work.Dual.Large
