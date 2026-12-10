import Submission.Chain.GeometryCard

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Whole paths, and a decomposition into blocks indexed by sites and rails.
Intersections of paths include their named endpoints, not just their interiors. -/
namespace SC
open Finset
open scoped Classical
noncomputable section

def legVerts (k i a : ℕ) := (range (k+1)).image (leg i a)
def railVerts (k i : ℕ) := (range (k+1)).image (rail k i)
/-- The site, its pin, and all its arms (no rails). -/
def siteVerts (k : ℕ) (m : ℕ → ℕ) (i : ℕ) :=
  ({site i} ∪ {pin i}) ∪ (range (m i)).biUnion (legVerts k i)
def siteEdges (k : ℕ) (m : ℕ → ℕ) (i : ℕ) := {pinEdge i} ∪ legEdgesAt k m i

@[simp] theorem site_mem_legVerts_iff {k i a t} : site t ∈ legVerts k i a ↔ t=i := by
  simp [legVerts,eq_comm]
@[simp] theorem pin_notMem_legVerts (k i a t) : pin t ∉ legVerts k i a := by simp [legVerts]
@[simp] theorem link_notMem_legVerts (k i a t s) : link t s ∉ legVerts k i a := by simp [legVerts]
@[simp] theorem arm_mem_legVerts_iff {k i a t b s} : arm t b s ∈ legVerts k i a ↔
    t=i ∧ b=a ∧ 0<s ∧ s≤k := by
  simp only [legVerts,mem_image,mem_range,leg_eq_arm_iff]; constructor
  · rintro ⟨j,hj,hp,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,hp,by omega⟩
  · rintro ⟨rfl,rfl,hp,hk⟩; exact ⟨s,by omega,hp,rfl,rfl,rfl⟩
@[simp] theorem site_mem_railVerts_iff {k i t} : site t ∈ railVerts k i ↔ t=i ∨ (0<k ∧ t=i+1) := by
  simp only [railVerts,mem_image,mem_range,rail_eq_site_iff]; constructor
  · rintro ⟨j,hj,⟨_,rfl⟩|⟨hp,rfl,rfl⟩⟩ <;> simp [*]
  · rintro (rfl|⟨hp,rfl⟩)
    · exact ⟨0,by omega,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨k,by omega,.inr ⟨hp,rfl,rfl⟩⟩
@[simp] theorem pin_notMem_railVerts (k i t) : pin t ∉ railVerts k i := by simp [railVerts]
@[simp] theorem arm_notMem_railVerts (k i t b s) : arm t b s ∉ railVerts k i := by simp [railVerts]
@[simp] theorem link_mem_railVerts_iff {k i t s} : link t s ∈ railVerts k i ↔ t=i ∧ 0<s ∧ s<k := by
  simp only [railVerts,mem_image,mem_range,rail_eq_link_iff]; constructor
  · rintro ⟨j,hj,hp,hn,rfl,rfl⟩; exact ⟨rfl,hp,by omega⟩
  · rintro ⟨rfl,hp,hs⟩; exact ⟨s,by omega,hp,hs.ne,rfl,rfl⟩

@[simp] theorem legVerts_disjoint_iff {k i a t b} : Disjoint (legVerts k i a) (legVerts k t b) ↔ i ≠ t := by
  rw [disjoint_left]; constructor
  · rintro hd rfl; exact hd (site_mem_legVerts_iff.mpr rfl) (site_mem_legVerts_iff.mpr rfl)
  · intro hn x hx hy
    rcases role_cases x with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp_all

theorem legVerts_inter_of_ne {k i a b} (hab : a≠b) : legVerts k i a ∩ legVerts k i b = {site i} := by
  ext x; rcases role_cases x with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp
  omega

@[simp] theorem legVerts_disjoint_railVerts_iff {k i a t} : Disjoint (legVerts k i a) (railVerts k t) ↔
    i≠t ∧ (k=0 ∨ i≠t+1) := by
  rw [disjoint_left]; constructor
  · intro hd
    have := hd (site_mem_legVerts_iff.mpr (rfl : i=i)); rw [site_mem_railVerts_iff] at this; omega
  · intro hn x hx hy
    rcases role_cases x with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp_all

@[simp] theorem railVerts_disjoint_iff {k i t} : Disjoint (railVerts k i) (railVerts k t) ↔
    i≠t ∧ (k=0 ∨ (i+1≠t ∧ t+1≠i)) := by
  rw [disjoint_left]; constructor
  · intro hd
    have h₁ := hd (site_mem_railVerts_iff.mpr (Or.inl (rfl : i=i)))
    have h₂ (hk : 0<k) := hd (site_mem_railVerts_iff.mpr (Or.inr ⟨hk,(rfl : i+1=i+1)⟩))
    simp only [site_mem_railVerts_iff] at h₁ h₂; omega
  · intro hn x hx hy
    rcases role_cases x with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp_all
    omega

@[simp] theorem legVerts_card (k i a) : (legVerts k i a).card=k+1 := by
  rw [legVerts,card_image_of_injective _ (leg_injective i a),card_range]
@[simp] theorem railVerts_card (k i) : (railVerts k i).card=k+1 := by
  rw [railVerts,card_image_of_injective _ (rail_injective k i),card_range]

/-- Abstract either the vertex or the edge family of a labelled guard. -/
def intervalBlocks {α : Type*} [DecidableEq α] (l h : ℕ) (bl br : Bool) (A R : ℕ → Finset α) :=
  (roleSites l h).biUnion A ∪ (railIdx l h bl br).biUnion R

theorem guard_verts_blocks (k m l h bl br) : (guard k m l h bl br).verts =
    intervalBlocks l h bl br (siteVerts k m) (railVerts k) := by
  unfold intervalBlocks siteVerts; simp only [biUnion_union,biUnion_singleton]; rfl

theorem guard_edges_blocks (k m l h bl br) : (guard k m l h bl br).edges =
    intervalBlocks l h bl br (siteEdges k m) (railEdges k) := by
  unfold intervalBlocks siteEdges; simp only [biUnion_union,biUnion_singleton]; rfl

end
end SC
