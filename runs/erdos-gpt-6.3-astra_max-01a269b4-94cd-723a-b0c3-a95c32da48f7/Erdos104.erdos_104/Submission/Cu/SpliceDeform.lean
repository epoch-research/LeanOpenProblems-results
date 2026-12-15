import Submission.Cu.SpliceTensor

/-! At a separated point of the diagonal the discriminant has a simple zero. We use
the discriminant with denominators cleared, so orders of power series suffice. -/

noncomputable section
namespace Erdos104.Cu.Splice
open scoped TensorProduct

variable {K : Type} [Field K] {k : Subfield K} {a b : Pt K}

/-- Non-square even after allowing denominators. -/
def Nonsquare {R : Type} [CommRing R] (r : R) : Prop :=
  ∀ u v : R, v ≠ 0 → u ^ 2 ≠ v ^ 2 * r

private def gap {x y z w : K} (hz : z ∈ acl k x) (hw : w ∈ acl k y) : Joint k x y :=
  (⟨w, hw⟩ ⊗ₜ[k] (1 : acl k x)) - ((1 : acl k y) ⊗ₜ[k] ⟨z, hz⟩)

def jointDelta (ha : Arc k a) (hb : Arc k b) : Joint k a.1 b.1 :=
  gap (self_mem_acl k a.1) (self_mem_acl k b.1) * gap (mem_acl.mpr ha.dep) (mem_acl.mpr hb.dep)

def disc (ha : Arc k a) (hb : Arc k b) : Joint k a.1 b.1 :=
  jointDelta ha hb ^ 2 - 4 * jointDelta ha hb

section
variable {S : Type} [CommRing S] [Algebra k S]

theorem pair_right {x y : K} (f g : K →ₐ[k] S) (c : acl k x) :
    pair x y f g (1 ⊗ₜ[k] c) = f c := by
  rw [pair_tmul, IntermediateField.coe_one, map_one, one_mul]

theorem pair_left {x y : K} (f g : K →ₐ[k] S) (c : acl k y) :
    pair x y f g (c ⊗ₜ[k] 1) = g c := by
  rw [pair_tmul, IntermediateField.coe_one, map_one, mul_one]

private theorem pair_gap {x y z w : K} (hz : z ∈ acl k x) (hw : w ∈ acl k y)
    (f g : K →ₐ[k] S) : pair x y f g (gap hz hw) = g w - f z := by
  rw [gap, map_sub, pair_left, pair_right]

theorem pair_delta (ha : Arc k a) (hb : Arc k b) (f g : K →ₐ[k] S) :
    pair a.1 b.1 f g (jointDelta ha hb) = (g b.1 - f a.1) * (g b.2 - f a.2) := by
  rw [jointDelta, map_mul, pair_gap, pair_gap]

end

variable [IsAlgClosed K]

/-- Two embedded copies of K certainly give independent parameters if the moving
one is outside even the entire constant copy of K. -/
private theorem apart_maps {L : Type} [Field L] [CharZero L] [Algebra k L]
    (f g : K →ₐ[k] L) (x y : K) (h : ∀ z, f z ≠ g y) : Apart k (f x) (g y) := by
  let : Algebra K L := f.toRingHom.toAlgebra
  by_contra hn
  apply (not_exists.mpr h)
  apply fixed_mem (F := K) (z := g y)
  intro D hD
  have hd : Kills k D := by
    intro c
    rw [← f.commutes]
    exact hD _
  by_contra hy
  exact hn (apart_of_ne D hd (hD x) hy)

open PowerSeries
variable [CharZero K]

private theorem deform_injective [IsAlgClosed k] {x y : K} (f g : K →ₐ[k] PowerSeries K)
    (hf : ∀ z, f z = C z) (hg : g y = C x + X) : Function.Injective (pair x y f g) := by
  let L := FractionRing (PowerSeries K)
  let i := IsScalarTower.toAlgHom k (PowerSeries K) L
  have hi : Function.Injective i := IsFractionRing.injective _ _
  have : CharZero L := charZero_of_injective_ringHom (i.comp f).toRingHom.injective
  have ha : Apart k (i (f x)) (i (g y)) := by
    apply apart_maps (i.comp f) (i.comp g) x y
    intro z e
    have e' : f z = g y := hi e
    rw [hf, hg] at e'
    have h := congrArg constantCoeff e'
    rw [map_add, constantCoeff_C, constantCoeff_C, constantCoeff_X, add_zero] at h
    rw [h] at e'
    exact X_ne_zero (add_left_cancel (a := C x) (e'.symm.trans (add_zero _).symm))
  have hinj : Function.Injective (i.comp (pair x y f g)) := by
    refine tensor_injective ha ((i.comp f).comp (acl k x).val) ((i.comp g).comp (acl k y).val)
      (fun c ↦ map_over (i.comp f) (mem_acl.mp c.2))
      (fun c ↦ map_over (i.comp g) (mem_acl.mp c.2)) _ ?_
    intro c d
    rw [AlgHom.comp_apply, pair_tmul, map_mul]
    rfl
  exact fun _ _ e ↦ hinj (congrArg i e)

omit [IsAlgClosed K] in
private theorem order_disc {w : PowerSeries K} (h : constantCoeff w ≠ 0) :
    order ((X * w) ^ 2 - 4 * (X * w)) = 1 := by
  have hw : order w = 0 := by
    by_contra hn
    exact h (order_ne_zero_iff_constCoeff_eq_zero.mp hn)
  have h4 : order (X * w - 4) = 0 := by
    by_contra hn
    have e := order_ne_zero_iff_constCoeff_eq_zero.mp hn
    rw [map_sub, map_mul, constantCoeff_X, zero_mul, map_ofNat, zero_sub, neg_eq_zero] at e
    exact (by norm_num : (4 : K) ≠ 0) e
  rw [show (X * w) ^ 2 - 4 * (X * w) = X * w * (X * w - 4) by ring,
    order_mul, order_mul, h4, hw, order_X, add_zero, add_zero]

omit [CharZero K] [IsAlgClosed K] in
private theorem order_nonsquare {r : PowerSeries K} (hr : order r = 1) : Nonsquare r := by
  intro u v hv e
  have hn : (v ^ 2).order ≠ ⊤ := order_eq_top.not.mpr (pow_ne_zero 2 hv)
  have h := congrArg (fun z : PowerSeries K ↦ z.order.toNat) e
  change (u ^ 2).order.toNat = (v ^ 2 * r).order.toNat at h
  rw [order_mul, hr, ENat.toNat_add hn ENat.one_ne_top, order_pow, order_pow,
    nsmul_eq_mul, nsmul_eq_mul, ENat.toNat_mul, ENat.toNat_mul] at h
  simp only [ENat.toNat_natCast, ENat.toNat_one] at h
  omega

/-- Embed the joint ring into power series by taking one field to constants and moving
the other one from the separated diagonal. The two factors of the distance have orders
one and zero, respectively, while the distance minus four is a unit. -/
theorem disc_nonsquare [IsAlgClosed k] (ha : Arc k a) (hb : Arc k b)
    (hsep : ∃ σ : Aut k, σ b.1 = a.1 ∧ σ b.2 ≠ a.2) : Nonsquare (disc ha hb) := by
  obtain ⟨σ, h1, h2⟩ := hsep
  obtain ⟨d, hd, hk, hx⟩ := exists_deform k a.1 ha.fst
  let f : K →ₐ[k] PowerSeries K :=
    { toRingHom := C, commutes' := fun _ ↦ PowerSeries.algebraMap_apply.symm }
  let g : K →ₐ[k] PowerSeries K :=
    { toRingHom := d.comp σ.toRingEquiv.toRingHom
      commutes' := by
        intro c
        change d (σ (algebraMap k K c)) = _
        rw [σ.commutes, PowerSeries.algebraMap_apply]
        exact hk _ c.2 }
  have hg : g b.1 = C a.1 + X := by change d (σ b.1) = _; rw [h1, hx]
  let φ := pair a.1 b.1 f g
  have hi : Function.Injective φ := deform_injective f g (fun _ ↦ rfl) hg
  have hw : constantCoeff (g b.2 - f a.2) ≠ 0 := by
    change constantCoeff (d (σ b.2) - C a.2) ≠ 0
    rw [map_sub, hd, constantCoeff_C]
    exact sub_ne_zero.mpr h2
  have hδ : φ (jointDelta ha hb) = X * (g b.2 - f a.2) := by
    rw [show φ = pair a.1 b.1 f g from rfl, pair_delta, hg,
      show f a.1 = C a.1 from rfl, add_sub_cancel_left]
  have ho : order (φ (disc ha hb)) = 1 := by
    rw [disc, map_sub, map_pow, map_mul, map_ofNat, hδ]
    exact order_disc hw
  intro u v hv he
  apply order_nonsquare ho (φ u) (φ v) (fun h ↦ hv (hi (h.trans (map_zero φ).symm)))
  rw [← map_pow, ← map_pow, ← map_mul, he]

end Erdos104.Cu.Splice
