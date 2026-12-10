import Submission.Chain.GeometryRoles

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Role-level specifications. `mem_guard_*_raw` and `mem_guard_edges_iff`
retain the original (global) path parametrizations; the subsequent iff lemmas
normalize redundant endpoints and give disjoint vertex cases. -/
namespace SC
open Finset
open scoped Classical
noncomputable section
variable {k l h : ℕ} {m : ℕ → ℕ} {bl br : Bool}
local notation "G" => guard k m l h bl br
local notation "S" => roleSites l h
local notation "J" => railIdx l h bl br

theorem mem_guard_verts_raw {x} : x ∈ (G).verts ↔
    (∃ i ∈ S, site i = x) ∨ (∃ i ∈ S, pin i = x) ∨
    (∃ i ∈ S, ∃ a < m i, ∃ j ≤ k, leg i a j = x) ∨
    ∃ i ∈ J, ∃ j ≤ k, rail k i j = x := by
  simp only [guard,mem_union,mem_image,mem_biUnion,mem_range,Nat.lt_succ_iff,or_assoc]

theorem mem_guard_roots_raw {x} : x ∈ (G).roots ↔
    (∃ i ∈ S, pin i = x) ∨ (∃ i ∈ S, ∃ a < m i, leg i a k = x) ∨
    (bl=true ∧ site (l-1) = x) ∨ (br=true ∧ site (l+h) = x) := by
  cases bl <;> cases br <;> simp [guard,eq_comm,or_comm,or_left_comm,or_assoc]

theorem mem_guard_edges_iff {e} : e ∈ (G).edges ↔
    (∃ i ∈ S, (site i, pin i) = e) ∨
    (∃ i ∈ S, ∃ a < m i, ∃ j < k, (leg i a j, leg i a (j+1)) = e) ∨
    ∃ i ∈ J, ∃ j < k, (rail k i j, rail k i (j+1)) = e := by
  simp only [guard,mem_union,mem_image,mem_biUnion,mem_range,or_assoc]

theorem site_mem_guard_verts {i} (hi : i∈S) : site i ∈ (G).verts :=
  mem_guard_verts_raw.mpr (.inl ⟨i,hi,rfl⟩)
theorem leg_mem_guard_verts {i a j} (hi : i∈S) (ha : a < m i) (hj : j≤k) : leg i a j ∈ (G).verts :=
  mem_guard_verts_raw.mpr (.inr (.inr (.inl ⟨i,hi,a,ha,j,hj,rfl⟩)))
theorem rail_mem_guard_verts {i j} (hi : i∈J) (hj : j≤k) : rail k i j ∈ (G).verts :=
  mem_guard_verts_raw.mpr (.inr (.inr (.inr ⟨i,hi,j,hj,rfl⟩)))

@[simp] theorem pin_mem_guard_verts_iff {i} : pin i ∈ (G).verts ↔ i∈S := by
  simp [mem_guard_verts_raw]
@[simp] theorem arm_mem_guard_verts_iff {i a j} : arm i a j ∈ (G).verts ↔
    i∈S ∧ a < m i ∧ 0<j ∧ j≤k := by
  simp only [mem_guard_verts_raw,site_ne_arm,pin_ne_arm,leg_eq_arm_iff,rail_ne_arm]
  constructor
  · rintro (⟨_,_,z⟩|⟨_,_,z⟩|⟨_,hi,_,ha,_,hj,hp,rfl,rfl,rfl⟩|⟨_,_,_,_,z⟩) <;> tauto
  · rintro ⟨hi,ha,hp,hj⟩; exact .inr (.inr (.inl ⟨i,hi,a,ha,j,hj,hp,rfl,rfl,rfl⟩))
@[simp] theorem link_mem_guard_verts_iff {i j} : link i j ∈ (G).verts ↔
    i∈J ∧ 0<j ∧ j<k := by
  simp only [mem_guard_verts_raw,site_ne_link,pin_ne_link,leg_ne_link,rail_eq_link_iff]
  constructor
  · rintro (⟨_,_,z⟩|⟨_,_,z⟩|⟨_,_,_,_,_,_,z⟩|⟨_,hi,_,hj,hp,hne,rfl,rfl⟩) <;> first | contradiction | exact ⟨hi,hp,by omega⟩
  · rintro ⟨hi,hp,hj⟩; exact .inr (.inr (.inr ⟨i,hi,j,hj.le,hp,hj.ne,rfl,rfl⟩))

/-- Includes the two possible external sockets. -/
@[simp] theorem site_mem_guard_verts_iff {i} (hk : 0<k) (hh : 0<h) (hl : bl=true → 0<l) :
    site i ∈ (G).verts ↔ l-bl.toNat ≤ i ∧ i < l+h+br.toNat := by
  rw [mem_guard_verts_raw]
  constructor
  · rintro (⟨t,ht,e⟩|⟨t,_,e⟩|⟨t,ht,_,_,_,_,e⟩|⟨t,ht,j,_,e⟩)
    · obtain rfl := site_eq_site.mp e; rw [mem_roleSites] at ht; omega
    · exact (pin_ne_site t i e).elim
    · obtain ⟨_,rfl⟩ := leg_eq_site_iff.mp e; rw [mem_roleSites] at ht; omega
    · rw [mem_railIdx_interval hh hl] at ht
      rcases rail_eq_site_iff.mp e with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> omega
  · intro hi
    by_cases hs : i∈S
    · exact .inl ⟨i,hs,rfl⟩
    rw [mem_roleSites] at hs
    by_cases e : i < l
    · refine .inr (.inr (.inr ⟨i,(mem_railIdx_interval hh hl).mpr ⟨hi.1,by omega⟩,0,by omega,rfl⟩))
    · have he : i-1 ∈ J := (mem_railIdx_interval hh hl).mpr (by omega)
      exact .inr (.inr (.inr ⟨i-1,he,k,le_rfl,by rw [rail_end hk]; congr 1; omega⟩))

@[simp] theorem site_mem_guard_roots_iff {i} (hk : 0<k) : site i ∈ (G).roots ↔
    (bl=true ∧ i=l-1) ∨ (br=true ∧ i=l+h) := by
  simp [mem_guard_roots_raw,leg_of_pos hk,eq_comm]
@[simp] theorem pin_mem_guard_roots_iff {i} : pin i ∈ (G).roots ↔ i∈S := by
  simp [mem_guard_roots_raw]
@[simp] theorem arm_mem_guard_roots_iff {i a j} : arm i a j ∈ (G).roots ↔
    i∈S ∧ a < m i ∧ 0<k ∧ j=k := by
  rw [mem_guard_roots_raw]; simp only [pin_ne_arm,leg_eq_arm_iff,site_ne_arm]
  constructor
  · rintro (⟨_,_,z⟩|⟨_,hi,_,ha,hp,rfl,rfl,rfl⟩|⟨_,z⟩|⟨_,z⟩) <;> tauto
  · rintro ⟨hi,ha,hp,rfl⟩; exact .inr (.inl ⟨i,hi,a,ha,hp,rfl,rfl,rfl⟩)
@[simp] theorem link_notMem_guard_roots (i j) : link i j ∉ (G).roots := by simp [mem_guard_roots_raw]

@[simp] theorem site_mem_guard_inner_iff {i} (hk : 0<k) (hh : 0<h) (hl : bl=true → 0<l) :
    site i ∈ (G).inner ↔ i∈S := by
  rw [Form.inner,mem_sdiff,site_mem_guard_verts_iff hk hh hl,site_mem_guard_roots_iff hk,mem_roleSites]
  cases bl <;> cases br <;> simp_all [Bool.toNat] <;> omega
@[simp] theorem pin_notMem_guard_inner (i) : pin i ∉ (G).inner := by simp [Form.inner]
@[simp] theorem arm_mem_guard_inner_iff {i a j} : arm i a j ∈ (G).inner ↔
    i∈S ∧ a < m i ∧ 0<j ∧ j<k := by
  rw [Form.inner,mem_sdiff,arm_mem_guard_verts_iff,arm_mem_guard_roots_iff]
  by_cases hi : i∈S <;> simp only [hi,true_and,false_and]
  omega
@[simp] theorem link_mem_guard_inner_iff {i j} : link i j ∈ (G).inner ↔
    i∈J ∧ 0<j ∧ j<k := by simp only [Form.inner,mem_sdiff,link_mem_guard_verts_iff,
      link_notMem_guard_roots,not_false_eq_true,and_true]

/-- Normal form by disjoint role tags (unlike the raw path parametrizations). -/
theorem mem_guard_verts_iff {x} (hk : 0<k) (hh : 0<h) (hl : bl=true → 0<l) : x ∈ (G).verts ↔
    (∃ i, l-bl.toNat ≤ i ∧ i<l+h+br.toNat ∧ site i=x) ∨ (∃ i ∈ S, pin i=x) ∨
    (∃ i ∈ S, ∃ a < m i, ∃ j, 0<j ∧ j≤k ∧ arm i a j=x) ∨
    ∃ i ∈ J, ∃ j, 0<j ∧ j<k ∧ link i j=x := by
  constructor
  · intro hx
    rcases role_cases x with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,a,j,rfl⟩|⟨i,j,rfl⟩
    · obtain ⟨ha,hb⟩ := (site_mem_guard_verts_iff hk hh hl).mp hx; exact .inl ⟨i,ha,hb,rfl⟩
    · exact .inr (.inl ⟨i,pin_mem_guard_verts_iff.mp hx,rfl⟩)
    · obtain ⟨hi,ha,hp,hj⟩ := arm_mem_guard_verts_iff.mp hx
      exact .inr (.inr (.inl ⟨_,hi,_,ha,_,hp,hj,rfl⟩))
    · obtain ⟨hi,hp,hj⟩ := link_mem_guard_verts_iff.mp hx
      exact .inr (.inr (.inr ⟨_,hi,_,hp,hj,rfl⟩))
  · rintro (⟨_,ha,hb,rfl⟩|⟨_,hi,rfl⟩|⟨_,hi,_,ha,_,hp,hj,rfl⟩|⟨_,hi,_,hp,hj,rfl⟩)
    · exact (site_mem_guard_verts_iff hk hh hl).mpr ⟨ha,hb⟩
    · exact pin_mem_guard_verts_iff.mpr hi
    · exact arm_mem_guard_verts_iff.mpr ⟨hi,ha,hp,hj⟩
    · exact link_mem_guard_verts_iff.mpr ⟨hi,hp,hj⟩

theorem mem_guard_roots_iff {x} (hk : 0<k) : x ∈ (G).roots ↔
    (∃ i ∈ S, pin i = x) ∨ (∃ i ∈ S, ∃ a < m i, arm i a k = x) ∨
    (bl=true ∧ site (l-1) = x) ∨ (br=true ∧ site (l+h) = x) := by
  rw [mem_guard_roots_raw]; simp only [leg_of_pos hk]

/-- The three kinds of possible private pins for decoding. -/
theorem mem_guard_inner_iff {x} (hk : 0<k) (hh : 0<h) (hl : bl=true → 0<l) : x ∈ (G).inner ↔
    (∃ i ∈ S, site i = x) ∨
    (∃ i ∈ S, ∃ a < m i, ∃ j, 0<j ∧ j<k ∧ arm i a j=x) ∨
    ∃ i ∈ J, ∃ j, 0<j ∧ j<k ∧ link i j=x := by
  constructor
  · intro hx
    rcases role_cases x with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,a,j,rfl⟩|⟨i,j,rfl⟩
    · exact .inl ⟨_,(site_mem_guard_inner_iff hk hh hl).mp hx,rfl⟩
    · exact (pin_notMem_guard_inner i hx).elim
    · obtain ⟨hi,ha,hp,hj⟩ := arm_mem_guard_inner_iff.mp hx
      exact .inr (.inl ⟨_,hi,_,ha,_,hp,hj,rfl⟩)
    · obtain ⟨hi,hp,hj⟩ := link_mem_guard_inner_iff.mp hx
      exact .inr (.inr ⟨_,hi,_,hp,hj,rfl⟩)
  · rintro (⟨_,hi,rfl⟩|⟨_,hi,_,ha,_,hp,hj,rfl⟩|⟨_,hi,_,hp,hj,rfl⟩)
    · exact (site_mem_guard_inner_iff hk hh hl).mpr hi
    · exact arm_mem_guard_inner_iff.mpr ⟨hi,ha,hp,hj⟩
    · exact link_mem_guard_inner_iff.mpr ⟨hi,hp,hj⟩

end
end SC
