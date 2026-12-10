import Submission.Chain.GeometryMem

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Stored edges, equality/disjointness tests, root parents, and the corresponding
small path patterns. No quotienting by undirected edge reversal is needed. -/
namespace SC
open Finset
open scoped Classical
noncomputable section
variable {k l h : ℕ} {m : ℕ → ℕ} {bl br : Bool}
local notation "G" => guard k m l h bl br
local notation "S" => roleSites l h
local notation "J" => railIdx l h bl br

abbrev pinEdge (i : ℕ) := (site i, pin i)
abbrev legEdge (i a j : ℕ) := (leg i a j, leg i a (j+1))
abbrev railEdge (k i j : ℕ) := (rail k i j, rail k i (j+1))

@[simp] theorem pinEdge_eq_pinEdge {i t} : pinEdge i = pinEdge t ↔ i=t := by simp [pinEdge]
@[simp] theorem legEdge_eq_legEdge {i a j t b s} : legEdge i a j = legEdge t b s ↔
    i=t ∧ a=b ∧ j=s := by
  constructor
  · intro e; simpa using congrArg Prod.snd e
  · rintro ⟨rfl,rfl,rfl⟩; rfl
@[simp] theorem railEdge_eq_railEdge {k i j t s} : railEdge k i j = railEdge k t s ↔ i=t ∧ j=s := by
  constructor
  · intro e; exact rail_succ_eq_rail_succ.mp (congrArg Prod.snd e)
  · rintro ⟨rfl,rfl⟩; rfl
@[simp] theorem legEdge_ne_pinEdge (i a j t) : legEdge i a j ≠ pinEdge t := fun e ↦
  leg_ne_pin i a (j+1) t (congrArg Prod.snd e)
@[simp] theorem railEdge_ne_pinEdge (k i j t) : railEdge k i j ≠ pinEdge t := fun e ↦
  rail_ne_pin k i (j+1) t (congrArg Prod.snd e)
@[simp] theorem railEdge_ne_legEdge (k i j t a s) : railEdge k i j ≠ legEdge t a s := fun e ↦
  rail_ne_arm k i (j+1) t a (s+1) (congrArg Prod.snd e)
@[simp] theorem pinEdge_ne_legEdge (t i a j) : pinEdge t ≠ legEdge i a j := Ne.symm (legEdge_ne_pinEdge i a j t)
@[simp] theorem pinEdge_ne_railEdge (t k i j) : pinEdge t ≠ railEdge k i j := Ne.symm (railEdge_ne_pinEdge k i j t)
@[simp] theorem legEdge_ne_railEdge (t a s k i j) : legEdge t a s ≠ railEdge k i j := Ne.symm (railEdge_ne_legEdge k i j t a s)

@[simp] theorem pinEdge_mem_guard_iff {i} : (site i,pin i) ∈ (G).edges ↔ i∈S := by
  rw [mem_guard_edges_iff]
  change ((∃ t ∈ S, pinEdge t = pinEdge i) ∨ (∃ t ∈ S, ∃ b < m t, ∃ s < k, legEdge t b s = pinEdge i) ∨ _) ↔ _
  simp only [pinEdge_eq_pinEdge,legEdge_ne_pinEdge,railEdge_ne_pinEdge,
    exists_false,and_false,or_false]
  simp
@[simp↓] theorem legEdge_mem_guard_iff {i a j} : (leg i a j,leg i a (j+1)) ∈ (G).edges ↔
    i∈S ∧ a < m i ∧ j<k := by
  rw [mem_guard_edges_iff]
  simp only [pinEdge_ne_legEdge,legEdge_eq_legEdge,railEdge_ne_legEdge]
  constructor
  · rintro (⟨_,_,z⟩|⟨_,hi,_,ha,_,hj,rfl,rfl,rfl⟩|⟨_,_,_,_,z⟩) <;> tauto
  · rintro ⟨hi,ha,hj⟩; exact .inr (.inl ⟨_,hi,_,ha,_,hj,rfl,rfl,rfl⟩)
@[simp↓] theorem railEdge_mem_guard_iff {i j} : (rail k i j,rail k i (j+1)) ∈ (G).edges ↔
    i∈J ∧ j<k := by
  rw [mem_guard_edges_iff]
  simp only [pinEdge_ne_railEdge,legEdge_ne_railEdge,railEdge_eq_railEdge]
  constructor
  · rintro (⟨_,_,z⟩|⟨_,_,_,_,_,_,z⟩|⟨_,hi,_,hj,rfl,rfl⟩) <;> tauto
  · rintro ⟨hi,hj⟩; exact .inr (.inr ⟨_,hi,_,hj,rfl,rfl⟩)

/-- Each edge is determined by its destination. This is stronger than just
pairwise disjointness of the three edge families. -/
theorem guard_snd_injOn : Set.InjOn Prod.snd (↑(G).edges : Set (ℕ × ℕ)) := by
  intro u hu v hv eq
  rcases mem_guard_edges_iff.mp hu with ⟨i,_,rfl⟩|⟨i,_,a,_,j,_,rfl⟩|⟨i,_,j,_,rfl⟩ <;>
    rcases mem_guard_edges_iff.mp hv with ⟨t,_,rfl⟩|⟨t,_,b,_,s,_,rfl⟩|⟨t,_,s,_,rfl⟩ <;>
    dsimp only [Prod.snd] at eq
  · obtain rfl := pin_eq_pin.mp eq; rfl
  · simp at eq
  · exact (rail_ne_pin _ _ _ _ eq.symm).elim
  · simp at eq
  · exact legEdge_eq_legEdge.mpr (by simpa using eq)
  · exact (rail_ne_arm _ _ _ _ _ _ eq.symm).elim
  · exact (rail_ne_pin _ _ _ _ eq).elim
  · exact (rail_ne_arm _ _ _ _ _ _ eq).elim
  · exact railEdge_eq_railEdge.mpr (rail_succ_eq_rail_succ.mp eq)

theorem guard_edge_spec {e} (he : e∈(G).edges) :
    e.1∈(G).verts ∧ e.2∈(G).verts ∧ (G).side e.1 ≠ (G).side e.2 := by
  rcases mem_guard_edges_iff.mp he with ⟨i,hi,rfl⟩|⟨i,hi,a,ha,j,hj,rfl⟩|⟨i,hi,j,hj,rfl⟩
  · exact ⟨site_mem_guard_verts hi,pin_mem_guard_verts_iff.mpr hi,by simpa using parity_succ_ne (i*k)⟩
  · exact ⟨leg_mem_guard_verts hi ha hj.le,leg_mem_guard_verts hi ha hj,
      by simpa only [guard_side,chainSide_leg,Nat.add_assoc] using parity_succ_ne (i*k+j)⟩
  · exact ⟨rail_mem_guard_verts hi hj.le,rail_mem_guard_verts hi hj,
      by simpa only [guard_side,chainSide_rail,Nat.add_assoc] using parity_succ_ne (i*k+j)⟩

theorem guard_edge_depth {e} (he : e∈(G).edges) : chainDepth k e.2 = chainDepth k e.1+1 := by
  rcases mem_guard_edges_iff.mp he with ⟨_,_,rfl⟩|⟨_,_,_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩ <;> simp [Nat.add_assoc]

theorem guard_no_reverse {x y} (he : (x,y)∈(G).edges) : (y,x)∉(G).edges := by
  intro hr; have h₁ := guard_edge_depth he; have h₂ := guard_edge_depth hr
  dsimp only [Prod.fst,Prod.snd] at h₁ h₂; omega

theorem guard_edges_disjoint_of_inter_subset {K M L H Bl Br v} (hs :
    (G).verts ∩ (guard K M L H Bl Br).verts ⊆ {v}) : Disjoint (G).edges (guard K M L H Bl Br).edges := by
  apply disjoint_left.mpr; intro e he he'
  obtain ⟨hx,hy,hn⟩ := guard_edge_spec he; obtain ⟨hx',hy',_⟩ := guard_edge_spec he'
  have e₁ := mem_singleton.mp (hs (mem_inter.mpr ⟨hx,hx'⟩))
  have e₂ := mem_singleton.mp (hs (mem_inter.mpr ⟨hy,hy'⟩))
  exact hn (congrArg _ (e₁.trans e₂.symm))

theorem guard_valid_of_pos (hk : 0<k) (hh : 0<h) (hl : bl=true → 0<l) : (G).Valid := by
  constructor
  · intro x hx
    rcases mem_guard_roots_raw.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,a,ha,rfl⟩|⟨hb,rfl⟩|⟨hb,rfl⟩
    · exact pin_mem_guard_verts_iff.mpr hi
    · exact leg_mem_guard_verts hi ha le_rfl
    · rw [site_mem_guard_verts_iff hk hh hl,hb]; simp [Bool.toNat]; omega
    · rw [site_mem_guard_verts_iff hk hh hl,hb]; simp [Bool.toNat]; omega
  · exact fun _ ↦ guard_edge_spec

theorem guard_valid (hk : 2≤k) (hh : 0<h) (hl : bl=true → 0<l) : (G).Valid :=
  guard_valid_of_pos (by omega) hh hl

@[simp] theorem mem_path_verts {d x} : x ∈ (pathForm d).verts ↔ x≤d := by simp [pathForm]
@[simp] theorem mem_path_roots {d x} : x ∈ (pathForm d).roots ↔ x=0 ∨ x=d := by simp [pathForm]
@[simp] theorem mem_path_inner {d x} : x ∈ (pathForm d).inner ↔ 0<x ∧ x<d := by
  simp only [Form.inner,mem_sdiff,mem_path_verts,mem_path_roots]; omega
@[simp] theorem mem_path_edges {d x y} : (x,y) ∈ (pathForm d).edges ↔ x<d ∧ y=x+1 := by
  simp [pathForm,eq_comm]
@[simp] theorem path_join_iff {d x y} : (pathForm d).Join x y ↔ (x<d ∧ y=x+1) ∨ (y<d ∧ x=y+1) := by
  simp only [Form.Join,mem_path_edges]
@[simp] theorem path_edges_card (d) : (pathForm d).edges.card = d := by
  change ((range d).image fun x ↦ (x,x+1)).card=d
  rw [card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),card_range]
@[simp] theorem path_verts_card (d) : (pathForm d).verts.card = d+1 := card_range _

theorem path_valid (d) : (pathForm d).Valid := by
  constructor
  · intro x hx; rcases mem_path_roots.mp hx with rfl|rfl <;> simp
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,rfl⟩ := mem_path_edges.mp h
    exact ⟨mem_path_verts.mpr hx.le,mem_path_verts.mpr hx,parity_succ_ne _⟩

end
end SC
