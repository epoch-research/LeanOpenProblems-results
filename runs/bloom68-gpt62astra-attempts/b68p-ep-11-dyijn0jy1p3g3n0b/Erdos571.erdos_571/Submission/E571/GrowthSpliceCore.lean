import Submission.E571.GrowthGeometry

/-! # Pasting an actual flag at a moving boundary center

The old **sampling** frame shares an edge with the image of the side. The old
**actual** body shares only a center with the ordinary, restricted side. A
fresh actual copy has the prescribed old root values, but does not use the
sampling row for its private roles. `Growth.splice_bodyCopy` pastes exactly
these two maps, with separate restriction equations on the two pieces.
-/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Kernel

/-- Paste labelled copies covering an induced graph. The edge cover prevents
an unverified cross-edge; the two directions of `cross` give injectivity and
well-definedness, respectively. -/
private theorem pasteCopies {X V : Type*} {T : SimpleGraph X} {G : SimpleGraph V}
    {A B C : Set X} (cover : C = A ∪ B)
    (edges : ∀ x y : C, T.Adj x y → (x.val ∈ A ∧ y.val ∈ A) ∨ (x.val ∈ B ∧ y.val ∈ B))
    (p : (T.induce A).Copy G) (q : (T.induce B).Copy G)
    (cross : ∀ (x : A) (y : B), p x = q y ↔ x.val = y.val) :
    ∃ f : (T.induce C).Copy G,
      (∀ (x : C) (h : x.val ∈ A), f x = p ⟨x.val,h⟩) ∧
       ∀ (x : C) (h : x.val ∈ B), f x = q ⟨x.val,h⟩ := by
  classical
  have right (x : C) (h : x.val ∉ A) : x.val ∈ B :=
    (show x.val ∈ A ∪ B from cover ▸ x.prop).resolve_left h
  let F (x : C) := if h : x.val ∈ A then p ⟨x.val,h⟩ else q ⟨x.val,right x h⟩
  have ha (x : C) (h : x.val ∈ A) : F x = p ⟨x.val,h⟩ := dif_pos h
  have hb (x : C) (h : x.val ∈ B) : F x = q ⟨x.val,h⟩ := by
    by_cases hx : x.val ∈ A
    · exact (ha x hx).trans ((cross ⟨x.val,hx⟩ ⟨x.val,h⟩).mpr rfl)
    · exact dif_neg hx
  let hom : T.induce C →g G := ⟨F, by
    intro x y h
    rcases edges x y h with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [ha x hx,ha y hy]; exact p.toHom.map_adj h
    · rw [hb x hx,hb y hy]; exact q.toHom.map_adj h⟩
  have inj : Injective F := by
    intro x y he
    apply Subtype.ext
    by_cases hx : x.val ∈ A <;> by_cases hy : y.val ∈ A
    · rw [ha x hx,ha y hy] at he; exact congrArg (Subtype.val : A → X) (p.injective he)
    · rw [ha x hx,hb y (right y hy)] at he; exact (cross ..).mp he
    · rw [hb x (right x hx),ha y hy] at he; exact ((cross ..).mp he.symm).symm
    · rw [hb x (right x hx),hb y (right y hy)] at he; exact congrArg (Subtype.val : B → X) (q.injective he)
  exact ⟨hom.toCopy inj,ha,hb⟩

namespace Growth
variable {K : Kernel} {k : ℕ} {I J S : Finset K.A} {v u : K.A} {σ : K.A → K.A}
variable (g : K.Growth I S v u)
include g
local notation "W" => K.extended k I σ S v u

/-- Incidence of an old *designated* position with the side image. The
predecessor may be a midpoint (`k = 2`), but it is not an old root position. -/
theorem framePos_eq_sideMap_iff (hk : 2 ≤ k) (hσ : K.Decoration I σ)
    (x : ↥(K.around I)) (y : ↥(K.side k S)) :
    K.framePos k I σ x = K.sideMap k v u y ↔ x.val = v ∧ y.val = K.center k v := by
  have first : K.framePos k I σ v = K.center k v := if_neg g.first_notMem_old
  constructor
  · intro he
    by_cases hy : y.val = K.anchor k v
    · rw [hy,K.sideMap_first] at he
      exact (g.predecessor_ne_old_pos hk hσ x he.symm).elim
    · rw [K.sideMap_of_ne hy] at he
      have inter : y.val ∈ K.frame k I σ ∩ K.side k S :=
        ⟨he ▸ K.framePos_mem (by omega) hσ x,y.prop⟩
      rw [g.frame_inter_side] at inter
      have eq : y.val = K.center k v := inter
      exact ⟨K.framePos_injective hk hσ (he.trans (eq.trans first.symm)),eq⟩
  · rintro ⟨hx,hy⟩; rw [hx,hy,first,K.sideMap_center k u v g.first]

/-- The actual successor root is supplied either by an unchanged actual old
root or by the part of the ordinary tile that is *present* on the side. -/
theorem splice_index_cases (sub : J ⊆ S) (hv : v ∈ J) {x : K.A}
    (hx : x ∈ K.around (I ∪ J)) : (x ∈ K.around I ∧ x ≠ v) ∨ (x ∈ K.around J ∧ x ∈ S) := by
  rcases g.successor_index_cases sub hx with old | hs
  · exact .inl old
  · refine .inr ⟨?_,hs⟩
    rw [K.around_union,mem_union] at hx
    exact hx.elim (fun hi => g.eq_first_of_mem_around_side hi hs ▸ K.mem_around.mpr (.inl hv)) id

theorem flagPos_union_old (k : ℕ) (sub : J ⊆ S) {x : K.A} (ha : x ∈ K.around I) (hn : x ≠ v) :
    K.flagPos k (I ∪ J) x = K.flagPos k I x := by
  have h : x ∉ J := fun hj => hn (g.eq_first_of_mem_around_side ha (sub hj))
  simp [flagPos,h]

theorem flagPos_union_side (k : ℕ) (J : Finset K.A) {x : K.A} (hx : x ∈ S) :
    K.flagPos k (I ∪ J) x = K.flagPos k J x := by simp [flagPos,g.notMem_old_of_mem_side hx]

/-- Assemble the actual successor from a single injective extended row and a
fresh old copy **at that row's old tuple**. The right restriction is on the
ordinary physical labels of `sidePiece`; in its values only the first short
is relabelled. The entire inward bond, including its interiors, is furnished
by `old`, whose private images avoid the sampling row. -/
theorem splice_bodyCopy {V : Type*} {G : SimpleGraph V} (hk : 2 ≤ k) (hσ : K.Decoration I σ)
    (sub : J ⊆ S) (hv : v ∈ J) (row : (K.GraphOn k W).Copy G)
    (old : (K.GraphOn k (K.body k I)).Copy G)
    (roots : ∀ r, old (K.flagRoot k I r) = row (K.oldFrameCopy k I σ S v u (K.frameRoot (by omega) hσ r)))
    (fresh : ∀ a, a ∉ Set.range (K.flagRoot k I) → old a ∉ Set.range row) :
    ∃ f : (K.GraphOn k (K.body k (I ∪ J))).Copy G,
      (∀ a (h : a.val ∈ K.body k I), f a = old ⟨a.val,h⟩) ∧
       ∀ a (h : a.val ∈ K.sidePiece k S J), f a = row (g.sideCopy hk σ ⟨a.val,h.2⟩) := by
  let inc := ((K.phys k).induceHomOfLE (show K.sidePiece k S J ⊆ K.side k S from Set.inter_subset_right)).toCopy
  let side := (row.comp (g.sideCopy hk σ)).comp inc
  apply pasteCopies (g.body_union_piece k sub) (fun x y => g.body_edge_cover hk sub x.prop y.prop) old side
  intro a b
  constructor
  · intro he
    by_cases isRoot : a ∈ Set.range (K.flagRoot k I)
    · obtain ⟨r,rfl⟩ := isRoot
      have eq : K.framePos k I σ r = K.sideMap k v u b.val :=
        congrArg Subtype.val (row.injective ((roots r).symm.trans he))
      obtain ⟨hr,hb⟩ := (g.framePos_eq_sideMap_iff hk hσ r ⟨b.val,b.prop.2⟩).mp eq
      change K.flagPos k I r = b.val
      rw [hr,hb,flagPos,if_neg g.first_notMem_old]
    · exact (fresh a isRoot ⟨g.sideCopy hk σ ⟨b.val,b.prop.2⟩,he.symm⟩).elim
  · intro he
    have inter : b.val ∈ K.body k I ∩ K.sidePiece k S J := ⟨he ▸ a.prop,b.prop⟩
    rw [g.body_inter_piece k hv] at inter
    have hb : b.val = K.center k v := inter
    let r : ↥(K.around I) := ⟨v,g.first_mem_around⟩
    have pos : K.flagPos k I r = K.center k v := if_neg g.first_notMem_old
    have eq : a = K.flagRoot k I r := Subtype.ext (he.trans (hb.trans pos.symm))
    rw [eq,roots]
    apply congrArg row
    exact Subtype.ext ((g.framePos_eq_sideMap_iff hk hσ r ⟨b.val,b.prop.2⟩).mpr ⟨rfl,hb⟩)

end Growth
end Erdos571.Upper.Kernel
