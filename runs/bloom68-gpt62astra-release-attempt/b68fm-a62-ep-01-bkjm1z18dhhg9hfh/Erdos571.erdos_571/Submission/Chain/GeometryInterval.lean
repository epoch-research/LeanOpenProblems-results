import Submission.Chain.GeometryBlocks
import Submission.Chain.GeometrySubsets

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Restoring the whole chain from an interval guard and the two complementary
chains. The complements can be empty. Intersections are precisely the sockets,
never a short pin, a tip, or an interior of a long path. -/
namespace SC
open Finset
open scoped Classical
noncomputable section

@[simp] theorem mem_railIdx_chain {i l h} : i ∈ railIdx l h false false ↔ l ≤ i ∧ i+1<l+h := by
  rw [mem_railIdx]; simp; omega

@[simp] theorem site_mem_chain_verts_iff {k m l h i} : site i ∈ (chain k m l h).verts ↔ i∈roleSites l h := by
  rw [mem_guard_verts_raw]; constructor
  · rintro (⟨t,ht,e⟩|⟨t,_,e⟩|⟨t,ht,_,_,_,_,e⟩|⟨t,ht,_,_,e⟩)
    · simpa [site_eq_site.mp e] using ht
    · exact (pin_ne_site t i e).elim
    · simpa [(leg_eq_site_iff.mp e).2] using ht
    · rw [mem_railIdx_chain] at ht; rw [mem_roleSites]
      rcases rail_eq_site_iff.mp e with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> omega
  · exact fun hi ↦ .inl ⟨_,hi,rfl⟩

theorem mem_railIdx_intGuard {a b l h i} (w : Within a b l h) :
    i∈railIdx l h (decide (a<l)) (decide (l+h<a+b)) ↔ a ≤ i ∧ i+1<a+b ∧ l ≤ i+1 ∧ i<l+h := by
  obtain ⟨_,_,_⟩ := w
  rw [mem_railIdx,mem_roleSites]; simp only [decide_eq_true_eq]; omega

theorem site_mem_intGuard_verts_iff {a b l h k m i} (hk : 0<k) (w : Within a b l h) :
    site i ∈ (intGuard k m a b l h).verts ↔ a ≤ i ∧ i<a+b ∧ l ≤ i+1 ∧ i≤l+h := by
  rw [site_mem_guard_verts_iff hk w.2.1 w.left_pos]; obtain ⟨_,_,_⟩ := w
  by_cases h₁ : a<l <;> by_cases h₂ : l+h<a+b <;> simp [h₁,h₂] <;> omega

section Glue
variable {k a b l h : ℕ} {m : ℕ → ℕ}
local notation "T" => chain k m a b
local notation "Q" => intGuard k m a b l h
local notation "L" => chain k m a (l-a)
local notation "R" => chain k m (l+h) (a+b-(l+h))
variable (w : Within a b l h)
include w

private theorem glue_sites : roleSites a b = roleSites a (l-a) ∪ roleSites l h ∪ roleSites (l+h) (a+b-(l+h)) := by
  obtain ⟨_,_,_⟩ := w; ext i; simp; omega
private theorem glue_rails : railIdx a b false false = railIdx a (l-a) false false ∪
    railIdx l h (decide (a<l)) (decide (l+h<a+b)) ∪ railIdx (l+h) (a+b-(l+h)) false false := by
  ext i; simp only [mem_union,mem_railIdx_intGuard w,mem_railIdx_chain]; obtain ⟨_,_,_⟩ := w; omega

private theorem glue_blocks {α : Type*} [DecidableEq α] (A B : ℕ → Finset α) :
    intervalBlocks a b false false A B = intervalBlocks a (l-a) false false A B ∪
      intervalBlocks l h (decide (a<l)) (decide (l+h<a+b)) A B ∪
      intervalBlocks (l+h) (a+b-(l+h)) false false A B := by
  unfold intervalBlocks; rw [glue_sites w,glue_rails w]; simp only [union_biUnion]; ac_rfl

theorem intGuard_glue_verts : (T).verts = (L).verts ∪ (Q).verts ∪ (R).verts := by
  simp only [guard_verts_blocks]; exact glue_blocks w ..

theorem intGuard_glue_edges : (T).edges = (L).edges ∪ (Q).edges ∪ (R).edges := by
  simp only [guard_edges_blocks]; exact glue_blocks w ..

/-- Only the left exterior site is shared with the left complementary guide. -/
theorem intGuard_inter_left_verts (hk : 0<k) : (Q).verts ∩ (L).verts =
    (if a<l then {site (l-1)} else ∅) := by
  have ⟨wa,wh,wb⟩ := w
  ext x; rcases role_cases x with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;>
    by_cases ha : a<l <;>
    simp only [mem_inter,site_mem_intGuard_verts_iff hk w,site_mem_chain_verts_iff,
      pin_mem_guard_verts_iff,arm_mem_guard_verts_iff,link_mem_guard_verts_iff,
      mem_railIdx_chain,mem_railIdx_intGuard w,mem_roleSites] <;>
    simp only [ha,if_true,if_false,mem_singleton,notMem_empty,site_eq_site,pin_ne_site,arm_ne_site,
      link_ne_site,iff_false] <;> omega

/-- Only the right exterior site is shared with the right complementary guide. -/
theorem intGuard_inter_right_verts (hk : 0<k) : (Q).verts ∩ (R).verts =
    (if l+h<a+b then {site (l+h)} else ∅) := by
  have ⟨wa,wh,wb⟩ := w
  ext x; rcases role_cases x with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;>
    by_cases hb : l+h<a+b <;>
    simp only [mem_inter,site_mem_intGuard_verts_iff hk w,site_mem_chain_verts_iff,
      pin_mem_guard_verts_iff,arm_mem_guard_verts_iff,link_mem_guard_verts_iff,
      mem_railIdx_chain,mem_railIdx_intGuard w,mem_roleSites] <;>
    simp only [hb,if_true,if_false,mem_singleton,notMem_empty,site_eq_site,pin_ne_site,arm_ne_site,
      link_ne_site,iff_false] <;> omega

theorem intGuard_complements_disjoint : Disjoint (L).verts (R).verts := by
  obtain ⟨wa,wh,wb⟩ := w
  apply disjoint_left.mpr; intro x hx hy
  rcases role_cases x with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;>
    simp only [site_mem_chain_verts_iff,pin_mem_guard_verts_iff,arm_mem_guard_verts_iff,
      link_mem_guard_verts_iff,mem_railIdx_chain,mem_roleSites] at hx hy <;> omega

/-- Though the guard and a complementary guide can share a socket, their
stored edge sets are pairwise disjoint. -/
theorem intGuard_glue_edges_disjoint (hk : 0<k) : Disjoint (Q).edges (L).edges ∧
    Disjoint (Q).edges (R).edges ∧ Disjoint (L).edges (R).edges := by
  refine ⟨guard_edges_disjoint_of_inter_subset (v:=site (l-1)) ?_,
    guard_edges_disjoint_of_inter_subset (v:=site (l+h)) ?_,
    guard_edges_disjoint_of_inter_subset (v:=site l) ?_⟩
  · rw [intGuard_inter_left_verts w hk]; split_ifs <;> simp
  · rw [intGuard_inter_right_verts w hk]; split_ifs <;> simp
  · rw [disjoint_iff_inter_eq_empty.mp (intGuard_complements_disjoint w)]; simp

/-- The original roots are the complements' roots and the subchain's ordinary
tips. The exterior sockets are not roots of the full chain. -/
theorem intGuard_glue_roots (hk : 0<k) : (T).roots = (L).roots ∪ (chain k m l h).roots ∪ (R).roots := by
  obtain ⟨wa,wh,wb⟩ := w
  ext x; rcases role_cases x with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;>
    simp only [mem_union,site_mem_guard_roots_iff hk,pin_mem_guard_roots_iff,arm_mem_guard_roots_iff,
      link_notMem_guard_roots,mem_roleSites,Bool.false_eq_true,false_and,or_false] <;> omega
end Glue

end
end SC
