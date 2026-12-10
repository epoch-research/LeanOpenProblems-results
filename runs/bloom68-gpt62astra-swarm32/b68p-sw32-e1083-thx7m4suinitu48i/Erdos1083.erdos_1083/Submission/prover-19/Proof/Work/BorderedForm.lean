import FormalConjecturesUtil

/-!
# Bordered bilinear forms

Bordering `B` by a linear map `h : W →ₗ[K] T` pairs the new summand `T*` with `W`
via `h`. The bordered form is nondegenerate exactly when `h` is onto and the restriction
of `B` to `ker h` is nondegenerate. This holds in every characteristic.
-/

namespace Erdos1083.BorderedForm

variable {K T W : Type*} [Field K] [AddCommGroup T] [Module K T] [AddCommGroup W] [Module K W]
variable (B : LinearMap.BilinForm K W) (h : W →ₗ[K] T)

/-- The form on `T* × W` with diagonal blocks `0` and `B` and cross pairing `l (h w)`. -/
def border : LinearMap.BilinForm K (Module.Dual K T × W) :=
  let p := LinearMap.fst K (Module.Dual K T) W
  let q := LinearMap.snd K (Module.Dual K T) W
  let cross := h.dualMap.compl₁₂ p q
  cross + cross.flip + B.compl₁₂ q q

@[simp] theorem border_apply (x y : Module.Dual K T × W) :
    border B h x y = x.1 (h y.2) + y.1 (h x.2) + B x.2 y.2 := rfl

/-- Transposing the bordered form transposes just the `B` block. -/
theorem border_flip : LinearMap.flip (border B h) = border (LinearMap.flip B) h := by
  apply LinearMap.BilinForm.ext
  intro x y
  exact congrArg (· + B y.2 x.2) (add_comm _ _)

/-- Bordering preserves symmetry. -/
theorem border_isSymm (hB : B.IsSymm) : (border B h).IsSymm :=
  ⟨fun x y ↦ congrArg₂ (· + ·) (add_comm _ _) (hB.eq x.2 y.2)⟩

/-- The left radical of the bordered form is trivial precisely when `h` is onto
and the left radical of `B` restricted to `ker h` is trivial. -/
theorem border_separatingLeft_iff : (border B h).SeparatingLeft ↔
    Function.Surjective h ∧ (B.restrict (LinearMap.ker h)).SeparatingLeft := by
  constructor
  · intro hsep
    constructor
    · apply LinearMap.dualMap_injective_iff.mp
      refine (injective_iff_map_eq_zero _).mpr fun l hl ↦ ?_
      exact congrArg Prod.fst (hsep (l, 0) fun y ↦ by simpa using LinearMap.congr_fun hl y.2)
    · intro w hw
      -- `B w` vanishes on `ker h`, so it comes from a functional on `T`.
      have hm : B (w : W) ∈ LinearMap.range h.dualMap := by
        rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
        exact fun y hy ↦ hw ⟨y, hy⟩
      obtain ⟨l, hl⟩ := hm
      have hz := hsep (-l, (w : W)) fun y ↦ by
        have hy : l (h y.2) = B w y.2 := LinearMap.congr_fun hl y.2
        simp [hy]
      exact Subtype.ext (congrArg Prod.snd hz)
  · rintro ⟨hsurj, hsep⟩ ⟨l, w⟩ hzero
    -- Test against `(l', 0)` to put `w` in the kernel, then against `(0, y)` there.
    have hw : h w = 0 := (Module.forall_dual_apply_eq_zero_iff K _).mp fun l' ↦ by
      simpa using hzero (l', 0)
    have hz : (⟨w, hw⟩ : LinearMap.ker h) = 0 := hsep _ fun y ↦ by
      simpa using hzero (0, (y : W))
    have hw' : w = 0 := congrArg Subtype.val hz
    subst w
    refine Prod.ext ?_ rfl
    ext t
    obtain ⟨y, rfl⟩ := hsurj t
    simpa using hzero (0, y)

/-- Nondegeneracy of a bordered form is equivalent to surjectivity of the border map
and nondegeneracy on its kernel. Neither symmetry nor finite dimension is needed. -/
theorem border_nondegenerate_iff : (border B h).Nondegenerate ↔
    Function.Surjective h ∧ (B.restrict (LinearMap.ker h)).Nondegenerate := by
  change (border B h).SeparatingLeft ∧ (LinearMap.flip (border B h)).SeparatingLeft ↔
    Function.Surjective h ∧ (B.restrict (LinearMap.ker h)).SeparatingLeft ∧
      (LinearMap.BilinForm.restrict (LinearMap.flip B) (LinearMap.ker h)).SeparatingLeft
  rw [border_flip, border_separatingLeft_iff, border_separatingLeft_iff]
  tauto

end Erdos1083.BorderedForm
