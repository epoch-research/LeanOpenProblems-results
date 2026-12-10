import Submission.Chain.GeometryEdges

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Identity inclusions using global role indices. Boundaries of the smaller
guard need not remain roots, but its private vertices do remain private. -/
namespace SC
open Finset
open scoped Classical
noncomputable section

section Mono
variable {k l h L H : ℕ} {m M : ℕ → ℕ} {bl br Bl Br : Bool}
local notation "P" => guard k m l h bl br
local notation "Q" => guard k M L H Bl Br
variable (hS : roleSites l h ⊆ roleSites L H) (hJ : railIdx l h bl br ⊆ railIdx L H Bl Br)
  (hm : ∀ i ∈ roleSites l h, m i ≤ M i)
include hS hJ hm

theorem guard_verts_mono : (P).verts ⊆ (Q).verts := by
  intro x hx
  rcases mem_guard_verts_raw.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨i,hi,a,ha,j,hj,rfl⟩|⟨i,hi,j,hj,rfl⟩
  · exact site_mem_guard_verts (hS hi)
  · exact pin_mem_guard_verts_iff.mpr (hS hi)
  · exact leg_mem_guard_verts (hS hi) (ha.trans_le (hm i hi)) hj
  · exact rail_mem_guard_verts (hJ hi) hj

theorem guard_edges_mono : (P).edges ⊆ (Q).edges := by
  intro e he
  rcases mem_guard_edges_iff.mp he with ⟨i,hi,rfl⟩|⟨i,hi,a,ha,j,hj,rfl⟩|⟨i,hi,j,hj,rfl⟩
  · exact pinEdge_mem_guard_iff.mpr (hS hi)
  · exact legEdge_mem_guard_iff.mpr ⟨hS hi,ha.trans_le (hm i hi),hj⟩
  · exact railEdge_mem_guard_iff.mpr ⟨hJ hi,hj⟩

theorem guard_inner_mono (hk : 0<k) (hh : 0<h) (hl : bl=true → 0<l)
    (hH : 0<H) (hL : Bl=true → 0<L) : (P).inner ⊆ (Q).inner := by
  intro x hx
  rcases (mem_guard_inner_iff hk hh hl).mp hx with ⟨i,hi,rfl⟩|⟨i,hi,a,ha,j,hp,hj,rfl⟩|⟨i,hi,j,hp,hj,rfl⟩
  · exact (site_mem_guard_inner_iff hk hH hL).mpr (hS hi)
  · exact arm_mem_guard_inner_iff.mpr ⟨hS hi,ha.trans_le (hm i hi),hp,hj⟩
  · exact link_mem_guard_inner_iff.mpr ⟨hJ hi,hp,hj⟩

theorem guard_fits_mono {A : Host} {o f} (hf : (Q).Fits A o f) : (P).Fits A o f := by
  have hv := guard_verts_mono (k:=k) hS hJ hm
  exact ⟨hf.1.mono hv,fun x hx ↦ hf.2.1 x (hv hx),fun e he ↦ hf.2.2 e (guard_edges_mono hS hJ hm he)⟩
end Mono

theorem Within.trans {a b L H l h} (hp : Within a b L H) (hs : Within L H l h) : Within a b l h :=
  ⟨hp.1.trans hs.1,hs.2.1,hs.2.2.trans hp.2.2⟩
theorem Within.left_pos {a b l h} (_w : Within a b l h) : decide (a<l)=true → 0<l := by simp; omega

theorem roleSites_subset_of_within {L H l h} (hs : Within L H l h) : roleSites l h ⊆ roleSites L H := by
  obtain ⟨_,_,_⟩ := hs; intro i hi; simp only [mem_roleSites] at hi ⊢; omega

/-- Rails of the child cut relative to the original ambient interval. -/
theorem railIdx_subset_of_within {a b L H l h} (hp : Within a b L H) (hs : Within L H l h) :
    railIdx l h (decide (a<l)) (decide (l+h<a+b)) ⊆ railIdx L H (decide (a<L)) (decide (L+H<a+b)) := by
  obtain ⟨_,_,_⟩ := hp; obtain ⟨_,_,_⟩ := hs; intro i hi
  simp only [mem_railIdx,mem_roleSites,decide_eq_true_eq] at hi ⊢; omega

@[simp] theorem intGuard_full (k m a b) : intGuard k m a b a b = chain k m a b := by simp [intGuard]

section Int
variable {k a b L H l h : ℕ} {m : ℕ → ℕ}
local notation "P" => intGuard k m a b l h
local notation "Q" => intGuard k m a b L H
variable (hp : Within a b L H) (hs : Within L H l h)
include hp hs

theorem intGuard_verts_subset : (P).verts ⊆ (Q).verts :=
  guard_verts_mono (roleSites_subset_of_within hs) (railIdx_subset_of_within hp hs) (fun _ _ ↦ le_rfl)
theorem intGuard_edges_subset : (P).edges ⊆ (Q).edges :=
  guard_edges_mono (roleSites_subset_of_within hs) (railIdx_subset_of_within hp hs) (fun _ _ ↦ le_rfl)
theorem intGuard_inner_subset (hk : 0<k) : (P).inner ⊆ (Q).inner :=
  guard_inner_mono (roleSites_subset_of_within hs) (railIdx_subset_of_within hp hs) (fun _ _ ↦ le_rfl)
    hk hs.2.1 (hp.trans hs).left_pos hp.2.1 hp.left_pos

theorem intGuard_fits {A : Host} {o f} (hf : (Q).Fits A o f) : (P).Fits A o f :=
  guard_fits_mono (roleSites_subset_of_within hs) (railIdx_subset_of_within hp hs) (fun _ _ ↦ le_rfl) hf

theorem intGuard_edges_ssubset (hsize : h<H) : (P).edges ⊂ (Q).edges := by
  apply (ssubset_iff_of_subset (intGuard_edges_subset hp hs)).mpr
  have hn : ¬ roleSites L H ⊆ roleSites l h := fun h' ↦ by
    have := card_le_card h'; simp only [card_roleSites] at this; omega
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hn
  exact ⟨pinEdge i,pinEdge_mem_guard_iff.mpr hi,fun h' ↦ hi' (pinEdge_mem_guard_iff.mp h')⟩

theorem intGuard_edges_card_lt (hsize : h<H) : (P).edges.card < (Q).edges.card :=
  card_lt_card (intGuard_edges_ssubset hp hs hsize)
end Int

/-- Taking the ambient interval itself gives identity inclusions into the whole chain. -/
theorem intGuard_sub_chain {k m a b l h} (w : Within a b l h) :
    (intGuard k m a b l h).verts ⊆ (chain k m a b).verts ∧
    (intGuard k m a b l h).edges ⊆ (chain k m a b).edges := by
  have hw : Within a b a b := ⟨le_rfl,by obtain ⟨_,_,_⟩ := w; omega,le_rfl⟩
  simpa only [intGuard_full] using And.intro (intGuard_verts_subset (k:=k) (m:=m) hw w)
    (intGuard_edges_subset (k:=k) (m:=m) hw w)

end
end SC
