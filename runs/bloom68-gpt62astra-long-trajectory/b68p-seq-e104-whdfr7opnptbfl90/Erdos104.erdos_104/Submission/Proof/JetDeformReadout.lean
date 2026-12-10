import Submission.Proof.JetDeformLift

/-! # Rational observations and first jets at the last place

Only denominators nonzero at the physical input are inverted. Vanishing
or nonvanishing tests are made at one simultaneous reading.
-/
namespace Audit104.JetDeform
noncomputable section
open MvPolynomial Audit104.Height Audit104.LayerWall

section Reading
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed K]
  [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L] [FunctionField K L] (P : Place K L)

omit [IsAlgClosed K] [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L] [FunctionField K L] in
theorem ne_zero_of_read {x : L} {a : K} (hx : Reads P x a) (ha : a ≠ 0) : x ≠ 0 := by
  rintro rfl
  rw [Reads,zero_sub,P.valuation.map_neg,P.isTrivialOn.eq_one a ha] at hx
  exact lt_irrefl _ hx

/-- Reading a nonzero value makes the denominator a unit in the DVR. -/
theorem inv_read {x : L} {a : K} (hx : Reads P x a) (ha : a ≠ 0) : Reads P x⁻¹ a⁻¹ := by
  let y : P.integers := ⟨x,integral_of_reads P hx⟩
  have hy : read P y = a := (read_eq_iff P y a).mpr hx
  have hu : IsUnit y := (IsLocalRing.residue_ne_zero_iff_isUnit y).mp fun h ↦ ha (by
    rw [← hy, LayerWall.read, RingHom.comp_apply,h,map_zero])
  obtain ⟨u,hu'⟩ := hu
  let z : P.integers := ↑u⁻¹
  have yz : y * z = 1 := (congrArg (· * z) hu').symm.trans u.mul_inv
  have he : x * (z : L) = 1 := congrArg Subtype.val yz
  have he' : a * read P z = 1 := by rw [← hy,← map_mul,yz,map_one]
  have hz : (z : L) = x⁻¹ := by calc
    _ = x⁻¹ * (x * (z : L)) := (inv_mul_cancel_left₀ (ne_zero_of_read P hx ha) _).symm
    _ = _ := by rw [he,mul_one]
  rw [← hz]; exact (read_eq_iff P z _).mp (by calc
    _ = a⁻¹ * (a * read P z) := (inv_mul_cancel_left₀ ha _).symm
    _ = _ := by rw [he',mul_one])

theorem mul_read {x y : L} {a b : K} (hx : Reads P x a) (hy : Reads P y b) : Reads P (x*y) (a*b) := by
  let x' : P.integers := ⟨x,integral_of_reads P hx⟩
  let y' : P.integers := ⟨y,integral_of_reads P hy⟩
  exact (read_eq_iff P (x'*y') _).mp (by rw [map_mul,(read_eq_iff P x' _).mpr hx,(read_eq_iff P y' _).mpr hy])
end Reading

namespace Lift
variable {k E K σ : Type*} [Field k] [Field E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
  [IsAlgClosed K] {s : σ → E} {D : Derivation k E E} {P : Ideal (MvPolynomial σ k)} (S : Lift K s D P)

/-- The centre on the component algebra is exactly the old kernel. -/
theorem center_iff (p : MvPolynomial σ k) :
    S.place.valuation (aeval S.point p) < 1 ↔ aeval s p = 0 := by
  have hx := (S.reads_polynomial p).1
  let x : S.place.integers := ⟨aeval S.point p,integral_of_reads S.place hx⟩
  have he := (read_eq_iff S.place x _).mpr hx
  constructor
  · intro h
    have h' : Reads S.place (x : S.field) 0 := by simpa [Reads,x] using h
    exact (map_eq_zero_iff _ (algebraMap E K).injective).mp (he.symm.trans ((read_eq_iff S.place x 0).mpr h'))
  · intro h; simpa [Reads,h] using hx

/-- A relation gained strictly at the physical point is genuinely nonzero
with positive order on the chosen generic sheet. -/
theorem positive_order {p : MvPolynomial σ k} (h : p ∉ P) (hs : aeval s p = 0) :
    0 < S.place.ord (aeval S.point p) := by
  have hn : aeval S.point p ≠ 0 := fun h0 ↦ h (S.generic ▸ (show p ∈ relations k S.point from h0))
  exact (S.place.valuation_lt_one_iff_ord_pos hn).mp ((S.center_iff p).mpr hs)

theorem regular_denominator (q : MvPolynomial σ k) (hq : aeval s q ≠ 0) :
    aeval S.point q ≠ 0 ∧ Reads S.place (aeval S.point q)⁻¹ (algebraMap E K (aeval s q))⁻¹ := by
  have h := (S.reads_polynomial q).1
  have ha := (map_ne_zero (algebraMap E K)).mpr hq
  exact ⟨ne_zero_of_read S.place h ha,inv_read S.place h ha⟩

/-- The quotient and its derivative have the prescribed ordinary residues.
Valid also when the old point lies on the singular locus of the component. -/
theorem reads_fraction (p q : MvPolynomial σ k) (hq : aeval s q ≠ 0) :
    Reads S.place (aeval S.point p / aeval S.point q) (algebraMap E K (aeval s p / aeval s q)) ∧
    Reads S.place (S.deriv (aeval S.point p / aeval S.point q)) (algebraMap E K (D (aeval s p / aeval s q))) := by
  have h : Reads S.place (aeval S.point p / aeval S.point q) (algebraMap E K (aeval s p / aeval s q)) := by
    rw [map_div₀,div_eq_mul_inv,div_eq_mul_inv]; exact mul_read S.place (S.reads_polynomial p).1 (S.regular_denominator q hq).2
  exact ⟨h,S.model.base_extends _ ▸ S.model.specializes h⟩

theorem moves_fraction (p q : MvPolynomial σ k) (hq : aeval s q ≠ 0) (hm : D (aeval s p / aeval s q) ≠ 0) :
    S.deriv (aeval S.point p / aeval S.point q) ≠ 0 :=
  ne_zero_of_read S.place (S.reads_fraction p q hq).2 ((map_ne_zero _).mpr hm)
end Lift
end
end Audit104.JetDeform
