import Submission.E101.Analysis.RidgeDifference

/-!
# Elimination of transverse measurable ridges

A profile in direction `(1,v)` is `f(H_v(q)) + t*g(H_v(q))`. A difference in
any direction is again a profile in direction `(1,v)`; two differences in its
own direction kill it. In a relation between three profiles, kill the other
two, then undo each transverse difference by `aePoly_of_differences`.
-/

namespace E101.Ridge
open MeasureTheory Measure Filter Polynomial
noncomputable section

abbrev Plane := ℝ × ℝ

/-- Both the transverse coordinate and the normal reading use this covector. -/
def normal (v : ℝ) (q : Plane) : ℝ := q.2 - v*q.1

/-- Pullbacks of offset-null sets are plane-null (including for completed
Lebesgue measurability). This is Fubini with a translation on each time slice. -/
theorem quasiMeasurePreserving_normal (v : ℝ) : QuasiMeasurePreserving (normal v) volume volume := by
  apply QuasiMeasurePreserving.prod_of_right (by unfold normal; fun_prop)
  apply ae_of_all
  intro t
  simpa only [normal, sub_eq_add_neg] using (measurePreserving_add_right volume (-(v*t))).quasiMeasurePreserving

/-- Finite measurable intercept and slope as functions of the offset. -/
@[ext] structure Profile where
  f : ℝ → ℝ
  g : ℝ → ℝ
  mf : Measurable f
  mg : Measurable g

namespace Profile

def value (P : Profile) (v : ℝ) (q : Plane) : ℝ := P.f (normal v q) + q.1 * P.g (normal v q)

def Regular (P : Profile) : Prop := AEPoly P.f ∧ AEPoly P.g

private def nil : Profile := ⟨fun _ ↦ 0, fun _ ↦ 0, measurable_const, measurable_const⟩

/-- Coefficient pair after a translation by `s*(1,w)` minus the original pair. -/
def diff (P : Profile) (v w s : ℝ) : Profile where
  f x := P.f (x+(w-v)*s) - P.f x + s * P.g (x+(w-v)*s)
  g x := P.g (x+(w-v)*s) - P.g x
  mf := by have := P.mf; have := P.mg; fun_prop
  mg := by have := P.mg; fun_prop

private theorem value_diff (P : Profile) (v w s : ℝ) (q : Plane) :
    (P.diff v w s).value v q = P.value v (q+(s,w*s)) - P.value v q := by
  have ht : normal v (q+(s,w*s)) = normal v q+(w-v)*s := by simp [normal]; ring
  simp only [value, diff, ht, Prod.fst_add]
  ring

private theorem diff_nil (v w s : ℝ) : nil.diff v w s = nil := by ext x <;> simp [diff,nil]

private theorem diff_twice (P : Profile) (v a b : ℝ) : (P.diff v v a).diff v v b = nil := by
  ext x <;> simp [diff,nil]

/-- Both coefficients are determined modulo null sets by the plane profile. -/
private theorem regular_of_zero {P : Profile} {v : ℝ} (hz : ∀ᵐ q, P.value v q = 0) : P.Regular := by
  have hh : ∀ᵐ t : ℝ, ∀ᵐ x : ℝ, P.f x + t*P.g x = 0 := by
    filter_upwards [ae_ae_of_ae_prod hz] with t ht
    filter_upwards [aeShift ht (v*t)] with x hx
    simpa [value,normal] using hx
  obtain ⟨a,ha⟩ := hh.exists
  obtain ⟨b,hb,hab⟩ := (hh.and (ae_ne volume a)).exists
  have H : ∀ᵐ x, P.f x = 0 ∧ P.g x = 0 := by
    filter_upwards [ha,hb] with x h1 h2
    have e : (b-a)*P.g x = 0 := by linear_combination h2-h1
    have eg := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hab)
    exact ⟨by simpa [eg] using h1,eg⟩
  exact ⟨⟨0, H.mono fun _ h ↦ by simpa using h.1⟩, ⟨0,H.mono fun _ h ↦ by simpa using h.2⟩⟩

private theorem regular_of_diffs {P : Profile} {v w : ℝ} (h : w ≠ v)
    (hd : ∀ s, (P.diff v w s).Regular) : P.Regular := by
  have eqStep (k : ℝ) : (w-v)*(k/(w-v)) = k := by field_simp [sub_ne_zero.mpr h]
  have hg : AEPoly P.g := by
    apply aePoly_of_differences P.mg
    intro k
    simpa only [diff,eqStep] using (hd (k/(w-v))).2
  refine ⟨aePoly_of_differences P.mf (fun k ↦ ?_), hg⟩
  have h₁ := (hd (k/(w-v))).1
  simp only [diff,eqStep] at h₁
  simpa only [add_sub_cancel_right] using h₁.sub ((hg.shift k).const_mul (k/(w-v)))

private def Rel (P Q R : Profile) (v w u a b : ℝ) : Prop :=
  ∀ᵐ q, P.value v q = a * Q.value w q + b * R.value u q

private theorem Rel.diff {P Q R : Profile} {v w u a b : ℝ} (H : Rel P Q R v w u a b) (k s : ℝ) :
    Rel (P.diff v k s) (Q.diff w k s) (R.diff u k s) v w u a b := by
  filter_upwards [H,aeShift H (s,k*s)] with q hq hq'
  simp only [value_diff, hq', hq]
  ring

/-- In a linear relation of three ridges, a profile transverse to both other
profiles has polynomial coefficients a.e. -/
theorem regular_of_relation {P Q R : Profile} {v w u a b : ℝ} (hw : w ≠ v) (hu : u ≠ v)
    (h : ∀ᵐ q, P.value v q = a * Q.value w q + b * R.value u q) : P.Regular := by
  apply regular_of_diffs hw; intro s
  apply regular_of_diffs hw; intro t
  apply regular_of_diffs hu; intro j
  apply regular_of_diffs hu; intro k
  apply regular_of_zero (v := v)
  have H : Rel P Q R v w u a b := h
  have H' := (((H.diff w s).diff w t).diff u j).diff u k
  simp only [diff_twice, diff_nil] at H'
  simpa only [Rel, value, nil, mul_zero, add_zero] using H'

/-- A pair of transverse tests on the very same field supplies the scalar relation. -/
theorem regular_of_three {P Q R : Profile} {Z : Plane → Plane} {v w u : ℝ}
    (hw : w ≠ v) (hu : u ≠ v) (huw : u ≠ w)
    (hvZ : ∀ᵐ q, normal v (Z q) = P.value v q)
    (hwZ : ∀ᵐ q, normal w (Z q) = Q.value w q)
    (huZ : ∀ᵐ q, normal u (Z q) = R.value u q) : P.Regular := by
  apply regular_of_relation (Q := Q) (R := R) (a := (u-v)/(u-w)) (b := (v-w)/(u-w)) hw hu
  filter_upwards [hvZ,hwZ,huZ] with q h1 h2 h3
  rw [← h1, ← h2, ← h3]
  unfold normal
  field_simp [sub_ne_zero.mpr huw]
  ring

theorem Regular.polynomial_value {P : Profile} (h : P.Regular) (v : ℝ) :
    ∃ a b : ℝ[X], ∀ᵐ q, P.value v q = a.eval (normal v q) + q.1 * b.eval (normal v q) := by
  obtain ⟨⟨a,ha⟩,b,hb⟩ := h
  refine ⟨a,b,?_⟩
  filter_upwards [(quasiMeasurePreserving_normal v).ae ha, (quasiMeasurePreserving_normal v).ae hb] with q h1 h2
  simp [value,h1,h2]

end Profile
end
end E101.Ridge
