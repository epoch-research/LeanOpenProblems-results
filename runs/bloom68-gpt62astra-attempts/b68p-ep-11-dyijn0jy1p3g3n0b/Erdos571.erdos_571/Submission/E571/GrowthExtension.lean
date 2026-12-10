import Submission.E571.GrowthSide

/-! # Gluing the ordinary side to the old sampling frame

The sole changed side label is the first short, which becomes `predecessor`.
The two copies in `extended` share the *edge* from the cut center to this
predecessor. Deleting the center from the old frame leaves a nonempty tree.
-/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Kernel
variable (K : Kernel) {k : ℕ} {I S : Finset K.A} {σ : K.A → K.A} {v u : K.A}

/-- The role one step from the first new center into the old boundary bond. -/
abbrev predecessor (k : ℕ) (v u : K.A) := K.fromEnd k v u (flagStep k)

/-- Ambient labels of the old frame on which an environment freezes its map. -/
def frameRemainder (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (v : K.A) : Set (K.Role k) :=
  K.frame k I σ \ {K.center k v}

@[simp] theorem mem_frameRemainder {a : K.Role k} :
    a ∈ K.frameRemainder k I σ v ↔ a ∈ K.frame k I σ ∧ a ≠ K.center k v := Iff.rfl

@[simp] theorem sideMap_first (k : ℕ) (v u : K.A) :
    K.sideMap k v u (K.anchor k v) = K.predecessor k v u := if_pos rfl

theorem sideMap_of_ne {a : K.Role k} (h : a ≠ K.anchor k v) (u : K.A) : K.sideMap k v u a = a := if_neg h

theorem sideMap_other_anchor (k : ℕ) (u : K.A) {x v : K.A} (h : x ≠ v) :
    K.sideMap k v u (K.anchor k x) = K.anchor k x := K.sideMap_of_ne ((K.anchor_injective k).ne h) u

theorem sideMap_center (k : ℕ) (u x : K.A) (hc : K.IsCell v) :
    K.sideMap k v u (K.center k x) = K.center k x := K.sideMap_of_ne (by simp [K.anchor_of_cell _ hc]) u

@[simp] theorem sideMap_middle (k : ℕ) (v u : K.A) (e : K.D.edgeSet) (j : PathTools.Cut k) :
    K.sideMap k v u (K.middle k e j) = K.middle k e j := K.sideMap_of_ne (Ne.symm (K.anchor_ne_middle k v e j)) u

theorem fromEnd_cut_mem_frame_iff {x y : K.A} (h : K.D.Adj x y) (j : PathTools.Cut k) :
    K.fromEnd k x y j.val ∈ K.frame k I σ ↔ x ∈ I ∨ y ∈ I := by
  obtain ⟨t,he⟩ := K.fromEnd_cut_middle h j
  rw [he, middle_mem_frame]; constructor
  · rintro ⟨w,hw,hm⟩; rcases Sym2.mem_iff.mp hm with rfl | rfl <;> tauto
  · rintro (hx | hy)
    · exact ⟨x,hx,Sym2.mem_mk_left ..⟩
    · exact ⟨y,hy,Sym2.mem_mk_right ..⟩

theorem frame_subset_extended (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (S : Finset K.A) (v u : K.A) :
    K.frame k I σ ⊆ K.extended k I σ S v u := Set.subset_union_left

def oldFrameCopy (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (S : Finset K.A) (v u : K.A) :
    (K.GraphOn k (K.frame k I σ)).Copy (K.GraphOn k (K.extended k I σ S v u)) :=
  ((K.phys k).induceHomOfLE (K.frame_subset_extended k I σ S v u)).toCopy

@[simp] theorem oldFrameCopy_val (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (S : Finset K.A) (v u : K.A)
    (a : ↥(K.frame k I σ)) : (K.oldFrameCopy k I σ S v u a).val = a.val := rfl

def remainderCopy (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (S : Finset K.A) (v u : K.A) :
    (K.GraphOn k (K.frameRemainder k I σ v)).Copy (K.GraphOn k (K.extended k I σ S v u)) :=
  ((K.phys k).induceHomOfLE (show K.frameRemainder k I σ v ⊆ K.extended k I σ S v u from fun _ h => .inl h.1)).toCopy

@[simp] theorem remainderCopy_val (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (S : Finset K.A) (v u : K.A)
    (a : ↥(K.frameRemainder k I σ v)) : (K.remainderCopy k I σ S v u a).val = a.val := rfl

namespace Growth
variable {K} (g : K.Growth I S v u)
include g

theorem notMem_side_of_mem_old {x : K.A} (h : x ∈ I) : x ∉ S := Finset.disjoint_left.mp g.disj h

theorem notMem_old_of_mem_side {x : K.A} (h : x ∈ S) : x ∉ I := fun hi => g.notMem_side_of_mem_old hi h

theorem first_notMem_old : v ∉ I := g.notMem_old_of_mem_side g.boundary.inside

theorem first_mem_around : v ∈ K.around I := K.mem_around.mpr (.inr ⟨u,g.past,g.boundary.adj.symm⟩)

theorem eq_first_of_mem_around_side {x : K.A} (ha : x ∈ K.around I) (hx : x ∈ S) : x = v := by
  rcases K.mem_around.mp ha with hi | ⟨y,hy,h⟩
  · exact (g.notMem_side_of_mem_old hi hx).elim
  · exact (g.boundary.only_edge hx (g.notMem_side_of_mem_old hy) h.symm).1

theorem predecessor_notMem_side (hk : 2 ≤ k) : K.predecessor k v u ∉ K.side k S := fun h =>
  g.boundary.outer ((K.fromEnd_cut_mem_side_iff g.boundary.adj (flagStepCut hk)).mp h).2

theorem predecessor_mem_frame (hk : 2 ≤ k) (σ : K.A → K.A) : K.predecessor k v u ∈ K.frame k I σ :=
  (K.fromEnd_cut_mem_frame_iff g.boundary.adj (flagStepCut hk)).mpr (.inr g.past)

theorem predecessor_ne_center (hk : 2 ≤ k) : K.predecessor k v u ≠ K.center k v := fun h =>
  g.predecessor_notMem_side hk (h ▸ (show K.center k v ∈ K.side k S from g.boundary.inside))

theorem predecessor_mem_remainder (hk : 2 ≤ k) (σ : K.A → K.A) :
    K.predecessor k v u ∈ K.frameRemainder k I σ v := ⟨g.predecessor_mem_frame hk σ, g.predecessor_ne_center hk⟩

theorem first_mem_frame (k : ℕ) (σ : K.A → K.A) : K.center k v ∈ K.frame k I σ :=
  (K.center_mem_frame ..).mpr g.first_mem_around

theorem sideMap_injOn (hk : 2 ≤ k) : Set.InjOn (K.sideMap k v u) (K.side k S) := by
  intro a ha b hb he
  by_cases h₁ : a = K.anchor k v
  · subst a; by_cases h₂ : b = K.anchor k v
    · exact h₂.symm
    · rw [K.sideMap_first, K.sideMap_of_ne h₂] at he; exact (g.predecessor_notMem_side hk (he ▸ hb)).elim
  · by_cases h₂ : b = K.anchor k v
    · subst b; rw [K.sideMap_first, K.sideMap_of_ne h₁] at he; exact (g.predecessor_notMem_side hk (he ▸ ha)).elim
    · rwa [K.sideMap_of_ne h₁, K.sideMap_of_ne h₂] at he

theorem sideMap_adj (hk : 0 < k) {a b : K.Role k} (h : (K.phys k).Adj a b) :
    (K.phys k).Adj (K.sideMap k v u a) (K.sideMap k v u b) := by
  have atFirst {b : K.Role k} (hb : (K.phys k).Adj (K.anchor k v) b) :
      (K.phys k).Adj (K.sideMap k v u (K.anchor k v)) (K.sideMap k v u b) := by
    rw [K.anchor_of_cell k g.first] at hb
    rw [(K.phys_short_adj_iff ..).mp hb, K.sideMap_first, K.sideMap_center k u _ g.first]
    exact (K.adj_flagStep hk g.boundary.adj).symm
  by_cases ha : a = K.anchor k v
  · subst a; exact atFirst h
  by_cases hb : b = K.anchor k v
  · subst b; exact (atFirst h.symm).symm
  rwa [K.sideMap_of_ne ha, K.sideMap_of_ne hb]

/-- The labelled copy used for all ordinary-side tests on the extended tree. -/
def sideCopy (hk : 2 ≤ k) (σ : K.A → K.A) :
    (K.GraphOn k (K.side k S)).Copy (K.GraphOn k (K.extended k I σ S v u)) where
  toHom := ⟨fun a => ⟨_,Or.inr ⟨a.val,a.prop,rfl⟩⟩, fun h => g.sideMap_adj (by omega : 0 < k) h⟩
  injective' := fun a b he => Subtype.ext (g.sideMap_injOn hk a.prop b.prop (congrArg Subtype.val he))

@[simp] theorem sideCopy_val (hk : 2 ≤ k) (σ : K.A → K.A) (a : ↥(K.side k S)) :
    (g.sideCopy hk σ a).val = K.sideMap k v u a.val := rfl

theorem frame_inter_side (k : ℕ) (σ : K.A → K.A) : K.frame k I σ ∩ K.side k S = {K.center k v} := by
  ext a; constructor
  · rintro ⟨hf,hs⟩; rcases a with x | c | ⟨e,j⟩
    · exact congrArg (K.center k) (g.eq_first_of_mem_around_side ((K.center_mem_frame ..).mp hf) hs)
    · exact (g.notMem_old_of_mem_side hs hf.1).elim
    · obtain ⟨x,hx,hxe⟩ := (K.middle_mem_frame ..).mp hf; exact (g.notMem_side_of_mem_old hx (hs x hxe)).elim
  · rintro rfl; exact ⟨g.first_mem_frame k σ, g.boundary.inside⟩

theorem first_mem_sideImage (k : ℕ) : K.center k v ∈ K.sideMap k v u '' K.side k S :=
  ⟨K.center k v, g.boundary.inside, K.sideMap_center k u v g.first⟩

theorem predecessor_mem_sideImage (k : ℕ) : K.predecessor k v u ∈ K.sideMap k v u '' K.side k S :=
  ⟨K.anchor k v,(K.anchor_mem_side ..).mpr g.boundary.inside,K.sideMap_first ..⟩

/-- In ambient labels the overlap is exactly the two ends of the shared edge. -/
theorem frame_inter_sideImage (hk : 2 ≤ k) (σ : K.A → K.A) :
    K.frame k I σ ∩ (K.sideMap k v u '' K.side k S) = {K.center k v, K.predecessor k v u} := by
  ext a; constructor
  · rintro ⟨hf,b,hb,rfl⟩
    by_cases he : b = K.anchor k v
    · subst b; exact Or.inr (K.sideMap_first ..)
    · rw [K.sideMap_of_ne he] at hf ⊢
      have hm : b ∈ K.frame k I σ ∩ K.side k S := ⟨hf,hb⟩
      rw [g.frame_inter_side] at hm; exact Or.inl hm
  · rintro (rfl | h)
    · exact ⟨g.first_mem_frame k σ,g.first_mem_sideImage k⟩
    · change a = K.predecessor k v u at h; subst a
      exact ⟨g.predecessor_mem_frame hk σ,g.predecessor_mem_sideImage k⟩

theorem extended_eq_remainder_union (k : ℕ) (σ : K.A → K.A) : K.extended k I σ S v u =
    K.frameRemainder k I σ v ∪ K.sideMap k v u '' K.side k S := by
  ext a; constructor
  · rintro (hf | hs)
    · by_cases he : a = K.center k v
      · exact Or.inr (he ▸ g.first_mem_sideImage k)
      · exact Or.inl ⟨hf,he⟩
    · exact Or.inr hs
  · rintro (⟨hf,_⟩ | hs); exact Or.inl hf; exact Or.inr hs

/-- One common position once the old leaf is removed. -/
theorem remainder_inter_sideImage (hk : 2 ≤ k) (σ : K.A → K.A) :
    K.frameRemainder k I σ v ∩ (K.sideMap k v u '' K.side k S) = {K.predecessor k v u} := by
  ext a; constructor
  · rintro ⟨⟨hf,hn⟩,hs⟩
    exact (show a ∈ ({K.center k v,K.predecessor k v u} : Set _) from
      g.frame_inter_sideImage hk σ ▸ (show a ∈ K.frame k I σ ∩ _ from ⟨hf,hs⟩)).resolve_left hn
  · rintro rfl; exact ⟨g.predecessor_mem_remainder hk σ,g.predecessor_mem_sideImage k⟩

/-- The unique neighbor of the boundary center *in the old frame*.
Its predecessor is present even if some internal shorts were projected. -/
theorem first_frame_adj_iff (hk : 2 ≤ k) (a : ↥(K.frame k I σ)) :
    (K.phys k).Adj (K.center k v) a.val ↔ a.val = K.predecessor k v u := by
  have pos : 0 < k := by omega
  refine ⟨fun ha => ?_, fun he => he ▸ K.adj_flagStep pos g.boundary.adj⟩
  rcases (K.phys_center_adj_iff pos v a.val).mp ha with ⟨h,eq⟩ | ⟨y,h,eq⟩
  · exact (g.first_notMem_old ((K.short_mem_frame ..).mp (eq ▸ a.prop)).1).elim
  · have hm := (K.fromEnd_cut_mem_frame_iff (I := I) (σ := σ) h (flagStepCut hk)).mp (eq ▸ a.prop)
    have he := (g.boundary.only_edge g.boundary.inside (g.notMem_side_of_mem_old (hm.resolve_left g.first_notMem_old)) h).2
    subst y; exact eq

def frameFirst (k : ℕ) (σ : K.A → K.A) : ↥(K.frame k I σ) := ⟨_,g.first_mem_frame k σ⟩

theorem first_frame_degree (hk : 2 ≤ k) (σ : K.A → K.A) :
    (K.GraphOn k (K.frame k I σ)).degree (g.frameFirst k σ) = 1 := by
  apply degree_eq_one_iff_existsUnique_adj.mpr
  exact ⟨⟨_,g.predecessor_mem_frame hk σ⟩,K.adj_flagStep (by omega) g.boundary.adj,
    fun b hb => Subtype.ext ((g.first_frame_adj_iff hk b).mp hb)⟩

theorem remainder_isTree (hk : 2 ≤ k) (hI : K.Region I) (σ : K.A → K.A) :
    (K.GraphOn k (K.frameRemainder k I σ v)).IsTree := by
  let F := K.GraphOn k (K.frame k I σ)
  let w := g.frameFirst k σ
  have hc : (F.induce {w}ᶜ).Connected := (K.frame_isTree (by omega : 0 < k) hI σ).connected.induce_compl_singleton_of_degree_eq_one (g.first_frame_degree hk σ)
  let e : F.induce {w}ᶜ ≃g K.GraphOn k (K.frameRemainder k I σ v) := {
    toFun := fun a => ⟨a.val.val,a.val.prop,fun he => a.prop (Subtype.ext he)⟩
    invFun := fun a => ⟨⟨a.val,a.prop.1⟩,fun he => a.prop.2 (congrArg Subtype.val he)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  exact ⟨e.connected_iff.mp hc,(K.phys_isTree (by omega : 0 < k)).isAcyclic.induce _⟩

theorem extended_isTree (hk : 2 ≤ k) (hI : K.Region I) (σ : K.A → K.A) :
    (K.GraphOn k (K.extended k I σ S v u)).IsTree := by
  have hp : 0 < k := by omega
  let f : K.GraphOn k (K.side k S) →g K.GraphOn k (K.sideMap k v u '' K.side k S) :=
    ⟨fun a => ⟨_,a.val,a.prop,rfl⟩, fun h => g.sideMap_adj hp h⟩
  have hf : Surjective f := fun ⟨_,b,hb,eq⟩ => ⟨⟨b,hb⟩,Subtype.ext eq⟩
  have hc := (K.side_isTree hp g.boundary).connected.map f hf
  exact ⟨induce_union_connected (K.frame_isTree hp hI σ).connected.preconnected hc.preconnected
    ⟨_,g.first_mem_frame k σ,g.first_mem_sideImage k⟩, (K.phys_isTree hp).isAcyclic.induce _⟩

theorem card_remainder_add_one (k : ℕ) (σ : K.A → K.A) :
    Nat.card ↥(K.frameRemainder k I σ v) + 1 = Nat.card ↥(K.frame k I σ) :=
  Set.ncard_sdiff_singleton_add_one (g.first_mem_frame k σ)

theorem card_extended (hk : 2 ≤ k) (σ : K.A → K.A) :
    Nat.card ↥(K.extended k I σ S v u) = Nat.card ↥(K.frameRemainder k I σ v) + K.sideEdges k S := by
  have hc := Set.ncard_union_add_ncard_inter (K.frameRemainder k I σ v) (K.sideMap k v u '' K.side k S)
  rw [← g.extended_eq_remainder_union, g.remainder_inter_sideImage hk, Set.ncard_singleton, (g.sideMap_injOn hk).ncard_image] at hc
  rw [show (K.side k S).ncard = _ from K.card_side (by omega : 0 < k) g.boundary, ← Nat.add_assoc] at hc
  exact Nat.add_right_cancel hc

theorem extended_exponent (hk : 2 ≤ k) (σ : K.A → K.A) :
    Nat.card ↥(K.extended k I σ S v u) - 1 = (Nat.card ↥(K.frameRemainder k I σ v) - 1) + K.sideEdges k S := by
  rw [g.card_extended hk σ]
  have := Nat.card_pos_iff.mpr ⟨(show Nonempty ↥(K.frameRemainder k I σ v) from ⟨⟨_,g.predecessor_mem_remainder hk σ⟩⟩),inferInstance⟩
  omega

theorem scale_extended {β : ℝ} (H : HostSeq β) (hk : 2 ≤ k) (σ : K.A → K.A) (i : ℕ) :
    H.scale (Nat.card ↥(K.extended k I σ S v u) - 1) i =
      H.scale (Nat.card ↥(K.frameRemainder k I σ v) - 1) i * (H.d i : ℝ) ^ K.sideEdges k S := by
  rw [g.extended_exponent hk σ, H.scale_add]

end Growth
end Erdos571.Upper.Kernel
