import Submission.Chain.GeometryInterval

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Cutting at a fixed private site: all other sites form at most two strictly
smaller interval guards of the *original* ambient interval. Exposes the exact
vertex/edge cover, and which root labels must be supplied to those guards. -/
namespace SC
open Finset
open scoped Classical
noncomputable section
variable {k a b l h c : ℕ} {m : ℕ → ℕ}
local notation "Q" => intGuard k m a b l h
local notation "L" => intGuard k m a b l (c-l)
local notation "R" => intGuard k m a b (c+1) (l+h-(c+1))
variable (w : Within a b l h) (hc : c ∈ roleSites l h)

include hc in
theorem split_left_within (hl : l<c) : Within l h l (c-l) := by
  rw [mem_roleSites] at hc; exact ⟨le_rfl,by omega,by omega⟩
include hc in
theorem split_right_within (hr : c+1<l+h) : Within l h (c+1) (l+h-(c+1)) := by
  rw [mem_roleSites] at hc; exact ⟨by omega,by omega,by omega⟩

include w hc in
theorem intGuard_left_roots_subset (hk : 0<k) (hl : l<c) : (L).roots ⊆ insert (site c) (Q).roots := by
  have ⟨wa,wh,wb⟩ := w; rw [mem_roleSites] at hc
  intro x hx; rcases role_cases x with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;>
    simp only [mem_insert,site_eq_site,pin_ne_site,arm_ne_site,false_or,
      site_mem_guard_roots_iff hk,pin_mem_guard_roots_iff,arm_mem_guard_roots_iff,link_notMem_guard_roots,
      decide_eq_true_eq,mem_roleSites] at hx ⊢ <;> omega

include w hc in
theorem intGuard_right_roots_subset (hk : 0<k) (hr : c+1<l+h) : (R).roots ⊆ insert (site c) (Q).roots := by
  have ⟨wa,wh,wb⟩ := w; rw [mem_roleSites] at hc
  intro x hx; rcases role_cases x with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;>
    simp only [mem_insert,site_eq_site,pin_ne_site,arm_ne_site,false_or,
      site_mem_guard_roots_iff hk,pin_mem_guard_roots_iff,arm_mem_guard_roots_iff,link_notMem_guard_roots,
      decide_eq_true_eq,mem_roleSites] at hx ⊢ <;> omega

include w hc in
theorem intGuard_split_inter_verts (hk : 0<k) (hl : l<c) (hr : c+1<l+h) :
    (L).verts ∩ (R).verts = {site c} := by
  have wl := w.trans (split_left_within hc hl); have wr := w.trans (split_right_within hc hr)
  obtain ⟨wa,wh,wb⟩ := w; rw [mem_roleSites] at hc
  ext x; rcases role_cases x with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;>
    simp only [mem_inter,site_mem_intGuard_verts_iff hk wl,site_mem_intGuard_verts_iff hk wr,
      pin_mem_guard_verts_iff,arm_mem_guard_verts_iff,link_mem_guard_verts_iff,mem_roleSites,
      mem_railIdx_intGuard wl,mem_railIdx_intGuard wr,mem_singleton,site_eq_site,pin_ne_site,
      arm_ne_site,link_ne_site,iff_false] <;> omega

include w hc in
theorem intGuard_split_edges_disjoint (hk : 0<k) (hl : l<c) (hr : c+1<l+h) :
    Disjoint (L).edges (R).edges :=
  guard_edges_disjoint_of_inter_subset (intGuard_split_inter_verts w hc hk hl hr).le

include hc in
private theorem split_sites : roleSites l h =
    (if l<c then roleSites l (c-l) else ∅) ∪ {c} ∪
    (if c+1<l+h then roleSites (c+1) (l+h-(c+1)) else ∅) := by
  rw [mem_roleSites] at hc; ext i; split_ifs <;> simp only [mem_union,mem_roleSites,notMem_empty,mem_singleton,or_false,false_or] <;> omega

include w hc in
private theorem split_rails : railIdx l h (decide (a<l)) (decide (l+h<a+b)) =
    (if l<c then railIdx l (c-l) (decide (a<l)) (decide (l+(c-l)<a+b)) else ∅) ∪
    (if c+1<l+h then railIdx (c+1) (l+h-(c+1)) (decide (a<c+1))
      (decide (c+1+(l+h-(c+1))<a+b)) else ∅) ∪
    (if c=l ∧ a<l then {l-1} else ∅) ∪ (if c+1=l+h ∧ l+h<a+b then {c} else ∅) := by
  obtain ⟨wa,wh,wb⟩ := w; rw [mem_roleSites] at hc; ext i; split_ifs <;>
    simp only [mem_union,mem_railIdx,mem_roleSites,decide_eq_true_eq,notMem_empty,mem_singleton,or_false,false_or,iff_false] <;> omega

include w hc in
/-- A uniform block formula, specialized below to either vertices or edges. -/
private theorem split_blocks {α : Type*} [DecidableEq α] (A B : ℕ → Finset α) :
    intervalBlocks l h (decide (a<l)) (decide (l+h<a+b)) A B =
    (if l<c then intervalBlocks l (c-l) (decide (a<l)) (decide (l+(c-l)<a+b)) A B else ∅) ∪ A c ∪
    (if c+1<l+h then intervalBlocks (c+1) (l+h-(c+1)) (decide (a<c+1))
      (decide (c+1+(l+h-(c+1))<a+b)) A B else ∅) ∪
    (if c=l ∧ a<l then B (l-1) else ∅) ∪ (if c+1=l+h ∧ l+h<a+b then B c else ∅) := by
  unfold intervalBlocks; rw [split_sites hc,split_rails w hc]; split_ifs <;>
    simp only [union_biUnion,singleton_biUnion,biUnion_empty,empty_union,union_empty] <;> ac_rfl

include w hc in
theorem intGuard_split_verts : (Q).verts =
    (if l<c then (L).verts else ∅) ∪ siteVerts k m c ∪ (if c+1<l+h then (R).verts else ∅) ∪
    (if c=l ∧ a<l then railVerts k (l-1) else ∅) ∪ (if c+1=l+h ∧ l+h<a+b then railVerts k c else ∅) := by
  simp only [guard_verts_blocks]; exact split_blocks w hc ..

include w hc in
theorem intGuard_split_edges : (Q).edges =
    (if l<c then (L).edges else ∅) ∪ siteEdges k m c ∪ (if c+1<l+h then (R).edges else ∅) ∪
    (if c=l ∧ a<l then railEdges k (l-1) else ∅) ∪ (if c+1=l+h ∧ l+h<a+b then railEdges k c else ∅) := by
  simp only [guard_edges_blocks]; exact split_blocks w hc ..

end
end SC
