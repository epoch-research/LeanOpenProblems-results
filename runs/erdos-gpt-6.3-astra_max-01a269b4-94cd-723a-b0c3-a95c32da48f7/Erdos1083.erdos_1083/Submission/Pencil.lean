import Submission.Orbit

/-! # Pencils of subspaces in a uniform orbit -/

noncomputable section
namespace Erdos1083
open Module

variable {I K L : Type} [Fintype I] [Field K] [Field L]
  {F : Subfield K} {A : Plane I K} {σ : K →+* K}

private theorem pencil_fixes_comp {τ : K →+* K} (hτ : Fixes F τ) (hσ : Fixes F σ) :
    Fixes F (τ.comp σ) := by
  intro x hx
  rw [RingHom.comp_apply, hσ x hx, hτ x hx]

/-- If the two chosen images span the whole orbit, their sum is fixed. -/
private theorem defOver_sup_of_orbit_le (hσ : Fixes F σ)
    (hc : ∀ x : K, (∀ τ, Fixes F τ → τ x = x) → x ∈ F)
    (hall : ∀ τ, Fixes F τ → send τ A ≤ A ⊔ send σ A) : DefOver F (A ⊔ send σ A) := by
  refine DefOver.of_fixed ?_ hc
  intro τ hτ
  refine Submodule.eq_of_le_of_finrank_eq ?_ (send_finrank τ _)
  rw [send_sup, ← send_comp]
  exact sup_le (hall τ hτ) (hall _ (pencil_fixes_comp hτ hσ))

/-- An image outside `U = A ⊔ send σ A` meets `U` in a proper subspace, but
its intersection with any image inside `U` already has codimension at most one. -/
private theorem UniformOrbit.slice (o : UniformOrbit F A σ)
    (hd : finrank K (A ⊔ send σ A : Plane I K) = finrank K A + 1)
    {τ υ : K →+* K} (hτ : Fixes F τ) (hυ : Fixes F υ)
    (hout : ¬ send τ A ≤ A ⊔ send σ A) (hin : send υ A ≤ A ⊔ send σ A) :
    send τ A ⊓ (A ⊔ send σ A) = send τ A ⊓ send υ A := by
  symm
  refine Submodule.eq_of_le_of_finrank_le (inf_le_inf_left _ hin) ?_
  have hlt := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.mpr hout)
  have he := Submodule.finrank_sup_add_finrank_inf_eq (send τ A) (send υ A)
  have hb := o.bound τ υ hτ hυ
  rw [send_finrank υ A] at he
  omega

/-- The slice of each outside image is exactly the common hyperplane of the two
chosen images: it lies in both, and has at least the dimension of their intersection. -/
private theorem UniformOrbit.slice_eq_inf (o : UniformOrbit F A σ)
    (hd : finrank K (A ⊔ send σ A : Plane I K) = finrank K A + 1)
    {τ : K →+* K} (hτ : Fixes F τ) (hout : ¬ send τ A ≤ A ⊔ send σ A) :
    send τ A ⊓ (A ⊔ send σ A) = A ⊓ send σ A := by
  have e₁ := o.slice hd hτ (υ := RingHom.id K) (fun _ _ ↦ rfl) hout
    (by rw [send_id]; exact le_sup_left)
  rw [send_id] at e₁
  have e₂ := o.slice hd hτ o.fix hout le_sup_right
  refine Submodule.eq_of_le_of_finrank_le
    (le_inf (e₁.le.trans inf_le_right) (e₂.le.trans inf_le_right)) ?_
  rw [e₂]
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq A (send σ A)
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (send τ A) (send σ A)
  have hb := o.bound τ σ hτ o.fix
  rw [send_finrank τ A] at h₂
  omega

/-- Adjacent images in a uniform orbit give either a common hyperplane or
an ambient plane for the whole orbit. In either case this plane descends to `F`. -/
theorem UniformOrbit.pencil (o : UniformOrbit F A σ)
    (hd : finrank K (A ⊔ send σ A : Plane I K) = finrank K A + 1) :
    DefOver F (A ⊓ send σ A) ∨ DefOver F (A ⊔ send σ A) := by
  by_cases h : ∀ τ, Fixes F τ → send τ A ≤ A ⊔ send σ A
  · exact Or.inr (defOver_sup_of_orbit_le o.fix o.closure h)
  push Not at h
  obtain ⟨τ, hτ, hout⟩ := h
  have hall (υ) (hυ : Fixes F υ) : A ⊓ send σ A ≤ send υ A := by
    by_cases hin : send υ A ≤ A ⊔ send σ A
    · rw [← o.slice_eq_inf hd hτ hout, o.slice hd hτ hυ hout hin]
      exact inf_le_right
    · rw [← o.slice_eq_inf hd hυ hin]
      exact inf_le_left
  left
  refine DefOver.of_fixed ?_ o.closure
  intro υ hυ
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ (send_finrank υ _).symm
  rw [send_inf, ← send_comp]
  exact le_inf (hall υ hυ) (hall _ (pencil_fixes_comp hυ o.fix))

/-- If all orbit images are mutually orthogonal, their sum cannot grow beyond
half the ambient dimension. At equality it is its own annihilator. -/
theorem UniformOrbit.orthogonal {B : LinearMap.BilinForm K (I → K)} (oFix : Fixes F σ)
    (oClosure : ∀ x : K, (∀ τ, Fixes F τ → τ x = x) → x ∈ F)
    (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hp : ∀ τ υ, Fixes F τ → Fixes F υ → Perp B (send τ A) (send υ A))
    (hd : 2 * finrank K (A ⊔ send σ A : Plane I K) = Fintype.card I) :
    DefOver F (A ⊔ send σ A) := by
  have hperp (τ υ) (hτ : Fixes F τ) (hυ : Fixes F υ) : send τ A ≤ ann B (send υ A) := by
    intro x hx
    exact mem_ann.mpr fun y hy ↦ (hs.eq x y).trans (hp υ τ hυ hτ y hy x hx)
  have hle (τ) (hτ : Fixes F τ) : send τ A ≤ ann B (A ⊔ send σ A) := by
    rw [ann_sup]
    have h := hperp τ (RingHom.id K) hτ (fun _ _ ↦ rfl)
    rw [send_id] at h
    exact le_inf h (hperp τ σ hτ oFix)
  have hself : A ⊔ send σ A = ann B (A ⊔ send σ A) := by
    have h := hle (RingHom.id K) (fun _ _ ↦ rfl)
    rw [send_id] at h
    refine Submodule.eq_of_le_of_finrank_eq (sup_le h (hle σ oFix)) ?_
    have hr := ann_finrank hn (A ⊔ send σ A)
    omega
  exact defOver_sup_of_orbit_le oFix oClosure fun τ hτ ↦ (hle τ hτ).trans hself.ge

/-- Lift the coefficients of a normalized basis through `φ` and take their span. -/
theorem DefOver.descend {φ : K →+* L} {C : Plane I L} (hc : DefOver (F.map φ) C) :
    ∃ D : Plane I K, DefOver F D ∧ send φ D = C := by
  obtain ⟨p⟩ := exists_chart C (Fintype.card_fin (finrank L C))
  have hpre (j i) : ∃ x ∈ F, φ x = p.vec j i :=
    Subfield.mem_map.mp (p.def_iff.mp hc j i)
  choose v hv he using hpre
  refine ⟨Submodule.span K (Set.range v), ?_, ?_⟩
  · unfold DefOver
    refine le_antisymm (Submodule.span_le.mpr fun _ hx ↦ hx.1) (Submodule.span_mono ?_)
    rintro _ ⟨j, rfl⟩
    exact ⟨Submodule.subset_span ⟨j, rfl⟩, hv j⟩
  · have e : (fun x ↦ φ ∘ x) ∘ v = p.vec := funext fun j ↦ funext (he j)
    rw [send_span, ← Set.range_comp, e, p.span]

end Erdos1083
