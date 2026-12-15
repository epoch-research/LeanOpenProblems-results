import Submission.Plane

/-! # Extension of coordinate subspaces and bilinear forms along a field embedding -/

noncomputable section
namespace Erdos1083
open Module

variable {I K L : Type} [Field K] [Field L] [Fintype I]
  {A C : Plane I K} {B : LinearMap.BilinForm K (I → K)}

section
omit [Fintype I]

private def sendVec (φ : K →+* L) : (I → K) →ₛₗ[φ] (I → L) where
  toFun x := φ ∘ x
  map_add' _ _ := funext fun _ ↦ map_add φ _ _
  map_smul' _ _ := funext fun _ ↦ map_mul φ _ _

/-- Scalar extension is left adjoint to taking the preimage under the coordinate map. -/
private theorem send_gc (φ : K →+* L) :
    GaloisConnection (send (I := I) φ) (Submodule.comap (sendVec φ)) := by
  intro A D
  rw [send, Submodule.span_le, Set.image_subset_iff]
  rfl

theorem send_mem (φ : K →+* L) {x : I → K} (h : x ∈ A) : φ ∘ x ∈ send φ A :=
  Submodule.subset_span ⟨x, h, rfl⟩

theorem send_mono (φ : K →+* L) (h : A ≤ C) : send φ A ≤ send φ C :=
  (send_gc φ).monotone_l h

theorem send_sup (φ : K →+* L) (A C : Plane I K) :
    send φ (A ⊔ C) = send φ A ⊔ send φ C :=
  (send_gc φ).l_sup

theorem send_span (φ : K →+* L) (s : Set (I → K)) :
    send φ (Submodule.span K s) = Submodule.span L ((fun x ↦ φ ∘ x) '' s) := by
  refine eq_of_forall_ge_iff fun D ↦ ?_
  rw [send_gc φ _ _, Submodule.span_le, Submodule.span_le, Set.image_subset_iff]
  rfl

end

theorem send_top (φ : K →+* L) : send φ (⊤ : Plane I K) = ⊤ := by
  classical
  apply top_unique
  rw [← (Pi.basisFun L I).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have he : φ ∘ Pi.single i (1 : K) = Pi.single i 1 := by
    funext j
    simp [Pi.single_apply, apply_ite φ]
  rw [Pi.basisFun_apply, ← he]
  exact send_mem φ Submodule.mem_top

private theorem send_finrank_le (φ : K →+* L) (A : Plane I K) :
    finrank L (send φ A) ≤ finrank K A := by
  let b := finBasis K A
  have hb := (Submodule.span_val_image_eq_iff A _).mpr b.span_eq
  conv_lhs => rw [← hb, send_span, ← Set.range_comp, ← Set.range_comp]
  exact (finrank_range_le_card (R := L) _).trans (Fintype.card_fin _).le

/-- A basis bounds the dimension after extension from above. Applying the same bound
to a complement gives the reverse inequality, since their sum still spans. -/
theorem send_finrank (φ : K →+* L) (A : Plane I K) :
    finrank L (send φ A) = finrank K A := by
  refine le_antisymm (send_finrank_le φ A) ?_
  obtain ⟨C, h⟩ := A.exists_isCompl
  have hl := Submodule.finrank_add_le_finrank_add_finrank (send φ A) (send φ C)
  rw [← send_sup, h.sup_eq_top, send_top, finrank_top, finrank_pi] at hl
  have hk := Submodule.finrank_add_finrank_le_of_disjoint h.disjoint
  rw [finrank_pi] at hk
  have hc := send_finrank_le φ C
  omega

theorem send_inf (φ : K →+* L) (A C : Plane I K) :
    send φ (A ⊓ C) = send φ A ⊓ send φ C := by
  refine Submodule.eq_of_le_of_finrank_eq
    (le_inf (send_mono φ inf_le_left) (send_mono φ inf_le_right)) ?_
  have h := Submodule.finrank_sup_add_finrank_inf_eq (send φ A) (send φ C)
  rw [← send_sup, send_finrank, send_finrank, send_finrank] at h
  rw [send_finrank]
  exact Nat.add_left_cancel ((Submodule.finrank_sup_add_finrank_inf_eq A C).trans h.symm)

theorem send_le_send (φ : K →+* L) : send φ A ≤ send φ C ↔ A ≤ C := by
  refine ⟨fun h ↦ ?_, send_mono φ⟩
  rw [← inf_eq_left]
  refine Submodule.eq_of_le_of_finrank_eq inf_le_left ?_
  rw [← send_finrank φ (A ⊓ C), ← send_finrank φ A, send_inf, inf_eq_left.mpr h]

theorem sendB_apply (φ : K →+* L) (B : LinearMap.BilinForm K (I → K)) (x y : I → K) :
    sendB φ B (φ ∘ x) (φ ∘ y) = φ (B x y) := by
  classical
  rw [sendB, Matrix.toBilin'_apply]
  conv_rhs => rw [← Matrix.toBilin'_toMatrix' B, Matrix.toBilin'_apply]
  simp only [Function.comp_apply, Matrix.map_apply, map_sum, map_mul]

theorem sendB_symm (φ : K →+* L) (h : B.IsSymm) : (sendB φ B).IsSymm := by
  classical
  rw [sendB, Matrix.isSymm_toBilin'_iff_isSymm]
  exact (LinearMap.BilinForm.isSymm_toMatrix'_iff_isSymm.mpr h).map φ

theorem sendB_nd (φ : K →+* L) (h : B.Nondegenerate) : (sendB φ B).Nondegenerate := by
  classical
  rw [sendB, LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, map_ne_zero]
  exact h.toMatrix'.det_ne_zero

theorem sendB_fixed {F : Subfield K} {σ : K →+* K}
    (hs : ∀ x ∈ F, σ x = x) (hb : BOver F B) : sendB σ B = B := by
  classical
  have he (i : I) : Over F (Pi.single i 1) := by
    intro j
    rw [Pi.single_apply]
    split <;> simp
  apply LinearMap.BilinForm.toMatrix'.injective
  rw [sendB, LinearMap.BilinForm.toMatrix'_toBilin']
  ext i j
  rw [Matrix.map_apply, LinearMap.BilinForm.toMatrix'_apply]
  exact hs _ (hb _ _ (he i) (he j))

theorem send_perp (φ : K →+* L) :
    Perp (sendB φ B) (send φ A) (send φ C) ↔ Perp B A C := by
  constructor
  · intro h x hx y hy
    simpa only [sendB_apply, map_eq_zero] using h _ (send_mem φ hx) _ (send_mem φ hy)
  · intro h
    change send φ A ≤ ann (sendB φ B) (send φ C)
    rw [send_gc φ _ _]
    intro x hx
    change send φ C ≤ LinearMap.ker (sendB φ B (φ ∘ x))
    rw [send_gc φ _ _]
    intro y hy
    change sendB φ B (φ ∘ x) (φ ∘ y) = 0
    rw [sendB_apply, h x hx y hy, map_zero]

omit [Fintype I] in
theorem ann_anti (B : LinearMap.BilinForm K (I → K)) (h : A ≤ C) : ann B C ≤ ann B A :=
  fun _ hx y hy ↦ hx y (h hy)

omit [Fintype I] in
theorem ann_sup (B : LinearMap.BilinForm K (I → K)) (A C : Plane I K) :
    ann B (A ⊔ C) = ann B A ⊓ ann B C := by
  refine le_antisymm (le_inf (ann_anti B le_sup_left) (ann_anti B le_sup_right)) ?_
  intro x hx
  change A ⊔ C ≤ LinearMap.ker (B x)
  exact sup_le hx.1 hx.2

/-- The left annihilator is the right orthogonal for the flipped form.
In particular this dimension identity does not require symmetry. -/
theorem ann_finrank (h : B.Nondegenerate) (A : Plane I K) :
    finrank K (ann B A) + finrank K A = Fintype.card I := by
  have hd := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B.flip) A
  rw [h.flip.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero, finrank_pi] at hd
  rw [add_comm]
  exact hd

theorem ann_ann (h : B.Nondegenerate) (hs : B.IsSymm) (A : Plane I K) :
    ann B (ann B A) = A :=
  LinearMap.BilinForm.orthogonal_orthogonal h.flip (fun x y ↦ hs.isRefl y x) A

theorem send_ann (φ : K →+* L) (h : B.Nondegenerate) (A : Plane I K) :
    send φ (ann B A) = ann (sendB φ B) (send φ A) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · change Perp (sendB φ B) (send φ (ann B A)) (send φ A)
    rw [send_perp]
    exact fun _ hx ↦ hx
  · rw [send_finrank]
    have hd := ann_finrank (sendB_nd φ h) (send φ A)
    rw [send_finrank] at hd
    exact Nat.add_right_cancel ((ann_finrank h A).trans hd.symm)

end Erdos1083
