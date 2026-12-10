import Submission.Chain.GeometryTree

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The actual root leaves with their actual private parents, including the
parents used as pins of the complementary guides. -/
namespace SC
open Finset
open scoped Classical
noncomputable section
variable {k l h : ℕ} {m : ℕ → ℕ} {bl br : Bool}
local notation "G" => guard k m l h bl br
local notation "S" => roleSites l h
local notation "J" => railIdx l h bl br

@[simp] theorem leg_mem_guard_inner_iff {i a j} (hi : i∈S) (ha : a < m i) (hk : 0<k)
    (hh : 0<h) (hl : bl=true → 0<l) : leg i a j ∈ (G).inner ↔ j<k := by
  by_cases hj : j=0
  · subst j; simp [site_mem_guard_inner_iff hk hh hl,hi,hk]
  · simp only [leg_of_pos (Nat.pos_of_ne_zero hj),arm_mem_guard_inner_iff,hi,ha,true_and,
      Nat.pos_of_ne_zero hj]
@[simp] theorem leg_mem_guard_roots_iff {i a j} (hi : i∈S) (ha : a < m i) (hk : 0<k)
    (hh : 0<h) (hl : bl=true → 0<l) : leg i a j ∈ (G).roots ↔ j=k := by
  by_cases hj : j=0
  · subst j
    have ht := (site_mem_guard_inner_iff (m:=m) (br:=br) hk hh hl).mpr hi
    simp [show site i ∉ (G).roots from (mem_sdiff.mp ht).2,show 0 ≠ k by omega]
  · simp only [leg_of_pos (Nat.pos_of_ne_zero hj),arm_mem_guard_roots_iff,hi,ha,hk,true_and]

theorem rail_mem_guard_inner_endpoints {i j} (hi : i∈J) (hj : j≤k) (hk : 0<k)
    (hh : 0<h) (hl : bl=true → 0<l) : rail k i j ∈ (G).inner ↔ (j=0 → i∈S) ∧ (j=k → i+1∈S) := by
  by_cases h₀ : j=0
  · subst j; simp [site_mem_guard_inner_iff hk hh hl,show 0≠k by omega]
  by_cases he : j=k
  · subst j; simp [site_mem_guard_inner_iff hk hh hl,rail_end hk,h₀]
  simp [h₀,he,hi,show 0<j by omega,show j<k by omega]

theorem rail_mem_guard_roots_endpoints {i j} (hi : i∈J) (hj : j≤k) (hk : 0<k)
    (hh : 0<h) (hl : bl=true → 0<l) : rail k i j ∈ (G).roots ↔
    (j=0 ∧ i∉S) ∨ (j=k ∧ i+1∉S) := by
  have hm := rail_mem_guard_inner_endpoints (m:=m) hi hj hk hh hl
  rw [Form.inner,mem_sdiff] at hm
  have hv := rail_mem_guard_verts (m:=m) hi hj
  tauto

private theorem guard_join_leaf {x y z} (he : (y,x)∈(G).edges)
    (hn : ∀ t, (x,t)∉(G).edges) : (G).Join x z ↔ z=y := by
  constructor
  · rintro (h|h)
    · exact (hn _ h).elim
    · exact congrArg Prod.fst (guard_snd_injOn h he rfl)
  · rintro rfl; exact .inr he

theorem guard_join_pin_iff {i z} (hi : i∈S) : (G).Join (pin i) z ↔ z=site i := by
  apply guard_join_leaf (pinEdge_mem_guard_iff.mpr hi)
  intro t; simp [mem_guard_edges_iff]

theorem guard_join_tip_iff {i a z} (hi : i∈S) (ha : a < m i) (hk : 0<k) :
    (G).Join (leg i a k) z ↔ z=leg i a (k-1) := by
  have he := legEdge_mem_guard_iff (k:=k) (bl:=bl) (br:=br) |>.mpr ⟨hi,ha,show k-1<k by omega⟩
  rw [show k-1+1=k by omega] at he
  apply guard_join_leaf he; intro t ht
  rcases mem_guard_edges_iff.mp ht with ⟨s,_,eq⟩|⟨s,_,b,_,j,hj,eq⟩|⟨s,_,j,_,eq⟩ <;>
    have e := congrArg Prod.fst eq <;> dsimp only [Prod.fst] at e <;> rw [leg_of_pos hk] at e
  · exact site_ne_arm _ _ _ _ e
  · have := (leg_eq_arm_iff.mp e).2.2.2; omega
  · exact rail_ne_arm _ _ _ _ _ _ e

private theorem guard_from_external_site {i z} (hn : i∉S) (hk : 0<k) :
    (site i,z)∈(G).edges ↔ i∈J ∧ z=rail k i 1 := by
  constructor
  · intro hmem; rcases mem_guard_edges_iff.mp hmem with ⟨t,ht,eq⟩|⟨t,ht,b,_,j,_,eq⟩|⟨t,hrail,j,hj,eq⟩ <;>
      obtain ⟨e,f⟩ := Prod.mk.inj eq
    · obtain rfl := site_eq_site.mp e; contradiction
    · obtain ⟨_,rfl⟩ := leg_eq_site_iff.mp e; contradiction
    · rcases rail_eq_site_iff.mp e with ⟨rfl,rfl⟩|⟨_,rfl,_⟩
      · exact ⟨hrail,f.symm⟩
      · omega
  · rintro ⟨hi,rfl⟩; exact railEdge_mem_guard_iff.mpr ⟨hi,hk⟩

theorem guard_join_left_socket_iff {z} (hk : 2≤k) (hl : 0<l) (hh : 0<h) (hb : bl=true) :
    (G).Join (site (l-1)) z ↔ z=link (l-1) 1 := by
  subst bl
  have hn : l-1∉S := by rw [mem_roleSites]; omega
  have hj : l-1∈railIdx l h true br := mem_railIdx.mpr (.inr (.inl ⟨rfl,rfl⟩))
  have hr : rail k (l-1) 1 = link (l-1) 1 := rail_internal (by decide) (by omega)
  rw [Form.Join,guard_from_external_site hn (by omega),hr]; constructor
  · rintro (⟨_,e⟩|he); · exact e
    have hm := mem_image_of_mem Prod.snd he
    exact (guard_start_notMem_image_snd (bl:=true) hh (fun _ ↦ hl) hm).elim
  · exact fun e ↦ .inl ⟨hj,e⟩

theorem guard_join_right_socket_iff {z} (hk : 2≤k) (hh : 0<h) (hl : bl=true → 0<l) (hb : br=true) :
    (G).Join (site (l+h)) z ↔ z=link (l+h-1) (k-1) := by
  subst br
  have hi : l+h-1∈railIdx l h bl true := mem_railIdx.mpr (.inr (.inr ⟨rfl,rfl⟩))
  have he := railEdge_mem_guard_iff (m:=m) |>.mpr ⟨hi,show k-1<k by omega⟩
  rw [show k-1+1=k by omega,rail_end (by omega),show (l+h-1)+1=l+h by omega,
    rail_internal (by omega) (by omega)] at he
  apply guard_join_leaf he; intro t ht
  have hn : l+h∉S := by simp
  have := ((guard_from_external_site hn (by omega)).mp ht).1
  rw [mem_railIdx_interval hh hl] at this; simp at this

theorem guard_left_parent_inner (hk : 2≤k) (hb : bl=true) : link (l-1) 1 ∈ (G).inner :=
  link_mem_guard_inner_iff.mpr ⟨mem_railIdx.mpr (.inr (.inl ⟨hb,rfl⟩)),by decide,by omega⟩
theorem guard_right_parent_inner (hk : 2≤k) (hb : br=true) : link (l+h-1) (k-1) ∈ (G).inner :=
  link_mem_guard_inner_iff.mpr ⟨mem_railIdx.mpr (.inr (.inr ⟨hb,rfl⟩)),by omega,by omega⟩
theorem guard_boundary_parents_ne (k) {l h} (hl : 0<l) (hh : 0<h) :
    link (l-1) 1 ≠ link (l+h-1) (k-1) := by simp only [ne_eq,link_eq_link]; omega

theorem left_parent_side (k i) : chainSide k (link i 1) = chainSide k (pin i) := by simp
theorem right_parent_side {k} (hk : 0<k) (i) : chainSide k (link i (k-1)) = chainSide k (pin (i+1)) := by
  simp only [chainSide_link,chainSide_pin,Nat.succ_mul]; congr 1; apply propext; omega

theorem guard_root_leaf {x} (hk : 2≤k) (hh : 0<h) (hl : bl=true → 0<l) (hx : x∈(G).roots) :
    ∃ y ∈ (G).inner, ∀ z, (G).Join x z ↔ z=y := by
  rcases mem_guard_roots_raw.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,a,ha,rfl⟩|⟨hb,rfl⟩|⟨hb,rfl⟩
  · exact ⟨_,(site_mem_guard_inner_iff (by omega) hh hl).mpr hi,fun _ ↦ guard_join_pin_iff hi⟩
  · exact ⟨_,(leg_mem_guard_inner_iff hi ha (by omega) hh hl).mpr (by omega : k-1<k),
      fun _ ↦ guard_join_tip_iff hi ha (by omega)⟩
  · exact ⟨_,guard_left_parent_inner hk hb,fun _ ↦ guard_join_left_socket_iff hk (hl hb) hh hb⟩
  · exact ⟨_,guard_right_parent_inner hk hb,fun _ ↦ guard_join_right_socket_iff hk hh hl hb⟩

theorem guard_roots_independent {x y} (hk : 2≤k) (hh : 0<h) (hl : bl=true → 0<l)
    (hx : x∈(G).roots) (hy : y∈(G).roots) : ¬ (G).Join x y := by
  obtain ⟨z,hz,hp⟩ := guard_root_leaf hk hh hl hx
  intro he; exact (mem_sdiff.mp hz).2 ((hp y).mp he ▸ hy)

end
end SC
