import Submission.Trident.Fan

/-!
# The disjoint blue blocks of a fan

A leaf belongs to the block named by its high line. A non-leaf names its own singleton
block. Allowing also the unused (empty) singleton indices gives a simple index type.
Each low line lives in the block containing its unique blue endpoint.
-/

namespace Trident.Place
open Fan Finset

variable {r b p : ℕ} (T : Fan r b p)

abbrev Block (_ : Fan r b p) := Fin p ⊕ Fin b

/-- The `inl` indices name the paired blocks, including their centers. -/
noncomputable def group (j : Fin b) : Block T := by
  classical
  exact if h : ∃ a, T.leaf a = j then .inl h.choose.1 else .inr j

theorem group_leaf (z : Fin p) (t : Fin 2) : group T (T.leaf (z,t)) = .inl z := by
  classical
  have h : ∃ a, T.leaf a = T.leaf (z,t) := ⟨_,rfl⟩
  simp only [group, dif_pos h, T.leaf.injective h.choose_spec]

theorem group_inl {j : Fin b} {z : Fin p} (hj : group T j = .inl z) :
    ∃ t : Fin 2, T.leaf (z,t) = j := by
  classical
  unfold group at hj
  split at hj
  · rename_i h
    cases Sum.inl.inj hj
    exact ⟨h.choose.2,h.choose_spec⟩
  · contradiction

theorem group_inr {j k : Fin b} (hj : group T j = .inr k) : j = k := by
  classical
  unfold group at hj
  split at hj
  · contradiction
  · exact Sum.inr.inj hj

abbrev Blue (q : Block T) := { j : Fin b // group T j = q }
abbrev Center (q : Block T) := { z : Fin p // Sum.inl z = q }
abbrev Row (q : Block T) (i : Fin r) := Σ j : Blue T q, Fin (T.req i j.1)
abbrev Lows (q : Block T) := Σ i : Fin r, Row T q i
abbrev Piece (q : Block T) := Blue T q ⊕ (Center T q ⊕ Lows T q)

noncomputable def leaves (z : Fin p) : Fin 2 ≃ Blue T (.inl z) :=
  Equiv.ofBijective (fun t => ⟨T.leaf (z,t), group_leaf T z t⟩) ⟨by
    intro s t h; exact (Prod.mk.inj (T.leaf.injective (congrArg Subtype.val h))).2, by
    intro j; obtain ⟨t,ht⟩ := group_inl T j.property; exact ⟨t,Subtype.ext ht⟩⟩

@[simp] theorem leaves_val (z : Fin p) (t : Fin 2) : (leaves T z t).1 = T.leaf (z,t) := rfl

theorem blue_single_card (b₀ : Fin b) : Fintype.card (Blue T (.inr b₀)) ≤ 1 :=
  Fintype.card_le_one_iff.mpr fun a b =>
    Subtype.ext ((group_inr T a.property).trans (group_inr T b.property).symm)

theorem blue_card (q : Block T) : Fintype.card (Blue T q) ≤ 2 := by
  cases q with
  | inl z => exact (Fintype.card_congr (leaves T z).symm).le.trans (by simp)
  | inr j => exact (blue_single_card T j).trans (by decide)

theorem center_unique {q : Block T} (a b : Center T q) : a = b :=
  Subtype.ext (Sum.inl.inj (a.property.trans b.property.symm))

theorem center_card (q : Block T) : Fintype.card (Center T q) ≤ 1 :=
  Fintype.card_le_one_iff.mpr (center_unique T)

/-- Reindex all original labels, not just points: reds are kept apart, while every
line (high or low) has exactly one address in exactly one block. -/
noncomputable def address : T.Vertex ≃ Fin r ⊕ (Σ q : Block T, Piece T q) where
  toFun
    | .inl (.inl i) => .inl i
    | .inl (.inr j) => .inr ⟨_, .inl ⟨j,rfl⟩⟩
    | .inr (.inl z) => .inr ⟨_, .inr (.inl ⟨z,rfl⟩)⟩
    | .inr (.inr ⟨i,j,t⟩) => .inr ⟨_, .inr (.inr ⟨i,⟨j,rfl⟩,t⟩)⟩
  invFun
    | .inl i => .inl (.inl i)
    | .inr ⟨_, .inl j⟩ => .inl (.inr j.1)
    | .inr ⟨_, .inr (.inl z)⟩ => .inr (.inl z.1)
    | .inr ⟨_, .inr (.inr ⟨i,j,t⟩)⟩ => .inr (.inr ⟨i,j.1,t⟩)
  left_inv := by rintro ((i|j)|(z|⟨i,j,t⟩)) <;> rfl
  right_inv := by
    rintro (i|⟨q,(⟨j,h⟩|⟨z,h⟩|⟨i,⟨j,h⟩,t⟩)⟩)
    · rfl
    all_goals subst q; rfl

theorem card_address : r + Fintype.card (Σ q, Piece T q) = Fintype.card T.Vertex := by
  simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr (address T).symm

theorem lows_card (q : Block T) : Fintype.card (Lows T q) ≤ Fintype.card T.Vertex := by
  let e : Lows T q ↪ Piece T q := Function.Embedding.inr.trans Function.Embedding.inr
  have h := Fintype.card_le_of_embedding (e.trans (Function.Embedding.sigmaMk q))
  have h' := card_address T
  omega

theorem row_card {k : ℕ} (hcap : T.Capped k) (q : Block T) (i : Fin r) :
    Fintype.card (Row T q i) ≤ k+1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h := sum_le_card_nsmul univ (fun j : Blue T q => T.req i j) ((k+1)/2)
    (fun j _ => hcap.1 i j)
  simp only [card_univ,nsmul_eq_mul] at h
  have hh := h.trans (Nat.mul_le_mul_right _ (blue_card T q))
  omega

theorem owner_row_card {k : ℕ} (hcap : T.Capped k) {q : Block T} (z : Center T q) :
    Fintype.card (Row T q (T.owner z.1)) ≤ k := by
  obtain ⟨z,rfl⟩ := z
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  rw [← (leaves T z).sum_comp]
  simpa only [Fin.sum_univ_two, leaves_val] using hcap.2 z

end Trident.Place
