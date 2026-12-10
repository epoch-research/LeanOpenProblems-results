import Submission.Proof.LocalDerivResidue

/-!
# The local ramification index of a parameter

Use `some u` for the finite base value `u` and `none` for infinity. The actual
pullback of a generator of the base maximal ideal generates `𝔪_P ^ e` in the
valuation ring; the index in the derivative inequalities is not an external bound.
-/

namespace Audit104.LocalDeriv
noncomputable section
open Audit104.Height
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Pullback of a base uniformizer (`t-u` at `some u`, `1/t` at `none`). -/
def baseUniformizer (t : F) : Option k → F
  | some u => t - algebraMap k F u
  | none => t⁻¹

variable (P : Place k F)

/-- `P` lies over this base value of `t`. -/
def Above (t : F) (b : Option k) : Prop := 0 < P.ord (baseUniformizer t b)

@[simp] theorem above_finite_iff (t : F) (u : k) :
    Above P t (some u) ↔ 0 < P.ord (t - algebraMap k F u) := Iff.rfl

@[simp] theorem above_infinity_iff (t : F) : Above P t none ↔ P.ord t < 0 := by
  simp [Above, baseUniformizer]

/-- Ramification index at `P` over `b` (zero off the indicated fiber). -/
def ramificationIdx (t : F) (b : Option k) : ℕ := P.zeroOrder (baseUniformizer t b)

@[simp] theorem ramificationIdx_finite (t : F) (u : k) :
    ramificationIdx P t (some u) = P.zeroOrder (t - algebraMap k F u) := rfl

@[simp] theorem ramificationIdx_infinity (t : F) : ramificationIdx P t none = P.pole t :=
  P.zeroOrder_inv t

theorem cast_ramificationIdx {t : F} {b : Option k} (h : Above P t b) :
    (ramificationIdx P t b : ℤ) = P.ord (baseUniformizer t b) := Int.toNat_of_nonneg h.le

theorem ramificationIdx_pos {t : F} {b : Option k} (h : Above P t b) :
    0 < ramificationIdx P t b := by
  have := cast_ramificationIdx P h
  change 0 < P.ord (baseUniformizer t b) at h
  omega

/-- The defining ideal identity for the ramification index, in `P.integers`. -/
theorem span_baseUniformizer_eq_pow {t : F} {b : Option k} (h : Above P t b) :
    Ideal.span {(⟨baseUniformizer t b, P.mem_integers_iff_ord_nonneg.mpr h.le⟩ : P.integers)} =
      IsLocalRing.maximalIdeal P.integers ^ ramificationIdx P t b := by
  let z := baseUniformizer t b
  have hzpos : 0 < P.ord z := h
  have hz : z ≠ 0 := fun he ↦ by simp [he] at hzpos
  rw [← P.precisionIdeal_eq_pow]
  ext a
  rcases eq_or_ne (a : F) 0 with ha | ha
  · rw [show a = 0 from Subtype.ext ha]; simp
  rw [Ideal.mem_span_singleton, P.mem_precisionIdeal ha, cast_ramificationIdx P h]
  constructor
  · rintro ⟨g, rfl⟩
    have hg : (g : F) ≠ 0 := fun he ↦ ha (show z * (g : F) = 0 by rw [he, mul_zero])
    change P.ord z ≤ P.ord (z * (g : F))
    rw [P.ord_mul hz hg]
    exact le_add_of_nonneg_right (P.mem_integers_iff_ord_nonneg.mp g.2)
  · intro ha'
    have hm : (a : F) / z ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by
      rw [P.ord_div ha hz]; exact sub_nonneg.mpr ha')
    exact ⟨⟨_, hm⟩, Subtype.ext (show (a : F) = z * ((a : F) / z) by field_simp)⟩

private theorem integral_of_above_finite {t : F} {u : k} (h : Above P t (some u)) :
    t ∈ P.integers := by
  have := add_mem (P.mem_integers_iff_ord_nonneg.mpr ((above_finite_iff P t u).1 h).le)
    (P.algebraMap_mem_integers u)
  simpa only [sub_add_cancel] using this

/-- Every place belongs to exactly one of the finite fibers or the infinity fiber.
In particular the case split makes no unramified-reading assumption. -/
theorem existsUnique_above [IsAlgClosed k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FunctionField k F] {t : F} (ht : Transcendental k t) : ∃! b : Option k, Above P t b := by
  have htne (u : k) : t - algebraMap k F u ≠ 0 := sub_ne_zero.mpr (fun he ↦
    ht (he ▸ isAlgebraic_algebraMap u))
  by_cases hi : t ∈ P.integers
  · obtain ⟨u, hu⟩ := exists_residue P hi
    refine ⟨some u, (P.valuation_lt_one_iff_ord_pos (htne u)).1 hu, ?_⟩
    rintro (_ | v) hv
    · exact ((not_lt_of_ge (P.mem_integers_iff_ord_nonneg.mp hi)) ((above_infinity_iff P t).1 hv)).elim
    · congr 1
      by_contra he
      have hv' := (P.valuation_lt_one_iff_ord_pos (htne v)).2 hv
      have hd : algebraMap k F (v - u) = (t - algebraMap k F u) - (t - algebraMap k F v) := by
        rw [map_sub]; abel
      have hle := P.valuation.map_sub (t - algebraMap k F u) (t - algebraMap k F v)
      rw [← hd, P.isTrivialOn.eq_one _ (sub_ne_zero.mpr he)] at hle
      exact (not_lt_of_ge hle) (max_lt hu hv')
  · refine ⟨none, (above_infinity_iff P t).2 (lt_of_not_ge (hi ∘ P.mem_integers_iff_ord_nonneg.mpr)), ?_⟩
    rintro (_ | u) hu
    · rfl
    · exact (hi (integral_of_above_finite P hu)).elim

end
end Audit104.LocalDeriv
