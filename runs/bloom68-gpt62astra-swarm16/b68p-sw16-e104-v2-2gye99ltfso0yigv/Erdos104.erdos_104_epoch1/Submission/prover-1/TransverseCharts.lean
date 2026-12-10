import Submission.CircleRadChart
noncomputable section
open Filter Topology CircleRadChart
namespace TransverseCharts
def dot (x y : CP) : ℂ := x.1*y.1 + x.2*y.2
def bracket (x y : CP) : ℂ := x.1*y.2 - x.2*y.1
theorem bilinear_discriminant {u v : CP} (hu : quad u = 1) (hv : quad v = 1) :
    4 * bracket u v ^ 2 = (4 - quad (u-v)) * quad (u-v) := by
  have hdot : quad (u-v) = 2-2*dot u v := by
    simp only [quad, dot, Prod.fst_sub, Prod.snd_sub] at *; linear_combination hu + hv
  have hd : bracket u v ^ 2 + dot u v ^ 2 = quad u * quad v := by
    unfold bracket dot quad; ring
  rw [hu, hv] at hd; rw [hdot]; linear_combination 4 * hd
theorem eq_or_neg_of_bracket_zero {u v : CP} (hu : quad u = 1) (hv : quad v = 1)
    (h : bracket u v = 0) : v = u ∨ v = -u := by
  have h₁ : v.1 = dot u v * u.1 := by
    simp only [quad, dot, bracket] at *; linear_combination -u.2*h - v.1*hu
  have h₂ : v.2 = dot u v * u.2 := by
    simp only [quad, dot, bracket] at *; linear_combination u.1*h - v.2*hu
  have hsq : (dot u v)^2 = 1 := by
    have := hv
    rw [quad, h₁, h₂] at this
    unfold quad at hu
    linear_combination this - (dot u v)^2*hu
  obtain hD | hD := sq_eq_one_iff.mp hsq
  · left; exact Prod.ext (by simpa [hD] using h₁) (by simpa [hD] using h₂)
  · right; exact Prod.ext (by simpa [hD] using h₁) (by simpa [hD] using h₂)
private theorem zero_of_dots {u r w : CP} (h : bracket u r ≠ 0) (hu : dot u w = 0)
    (hr : dot r w = 0) : w = 0 := by
  apply Prod.ext
  · change w.1 = 0
    apply (mul_eq_zero.mp (show bracket u r * w.1 = 0 by
      simp only [bracket, dot] at *; linear_combination r.2 * hu - u.2 * hr)).resolve_left h
  · change w.2 = 0
    apply (mul_eq_zero.mp (show bracket u r * w.2 = 0 by
      simp only [bracket, dot] at *; linear_combination u.1 * hr - r.1 * hu)).resolve_left h
private lemma dot_zero_of_unit_germ {H : RP → CP} {a : RP} {A : RP →L[ℝ] CP}
    (ha : HasFDerivAt H A a) (hq : ∀ᶠ x in 𝓝 a, quad (H x) = 1) (v : RP) : dot (H a) (A v) = 0 := by
  let l : ℝ → RP := fun t => a + t • v
  have hl : HasDerivAt l v 0 := by
    simpa [l] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a)
  have hl₀ : l 0 = a := by simp [l]
  have hg := (hl₀ ▸ ha : HasFDerivAt H A (l 0))
  have hf₁ := hg.fst.comp_hasDerivAt 0 hl
  have hf₂ := hg.snd.comp_hasDerivAt 0 hl
  have hder := ((hf₁.pow 2).add (hf₂.pow 2))
  change HasDerivAt (fun t => quad (H (l t))) (_+_) _ at hder
  have hc : ∀ᶠ t in 𝓝 (0:ℝ), quad (H (l t)) = 1 := hl.continuousAt.tendsto (hl₀ ▸ hq)
  have he := hder.unique ((hasDerivAt_const 0 (1 : ℂ)).congr_of_eventuallyEq hc)
  change _ * _ ^ (2-1) * (A v).1 + _ * _ ^ (2-1) * (A v).2 = 0 at he
  simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one, Function.comp_apply, hl₀] at he
  unfold dot
  linear_combination he/2
structure Paired (a : RP) (q b c : CP) where
  B : RP → CP
  C : RP → CP
  anaB : AnalyticAt ℝ B a
  anaC : AnalyticAt ℝ C a
  atB : B a = q
  atC : C a = q
  uB : ∀ᶠ x in 𝓝 a, quad (B x - inc x) = 1 ∧ quad (B x - b) = 1
  uC : ∀ᶠ x in 𝓝 a, quad (C x - inc x) = 1 ∧ quad (C x - c) = 1
  goodAB : bracket (q-inc a) (q-b) ≠ 0
  goodAC : bracket (q-inc a) (q-c) ≠ 0
  goodBC : bracket (q-b) (q-c) ≠ 0
private def incl : RP →L[ℝ] CP :=
  (Complex.ofRealCLM.comp (.fst ℝ ℝ ℝ)).prod (Complex.ofRealCLM.comp (.snd ℝ ℝ ℝ))
private lemma radial_velocity {a : RP} {q b : CP} {F : RP → CP} {A : RP →L[ℝ] CP}
    (hF : HasFDerivAt F A a) (he : F a = q)
    (hU : ∀ᶠ x in 𝓝 a, quad (F x - inc x) = 1 ∧ quad (F x - b) = 1) (v : RP) :
    dot (q-inc a) (A v) = dot (q-inc a) (inc v) ∧ dot (q-b) (A v) = 0 := by
  have h₁ := dot_zero_of_unit_germ (hF.sub incl.hasFDerivAt) (hU.mono fun _ h => h.1) v
  have h₂ := dot_zero_of_unit_germ (hF.sub (hasFDerivAt_const b a)) (hU.mono fun _ h => h.2) v
  change dot (F a-inc a) (A v-inc v) = 0 at h₁
  change dot (F a-b) (A v-0) = 0 at h₂
  rw [he] at h₁ h₂; rw [sub_zero] at h₂
  refine ⟨?_, h₂⟩
  simp only [dot, Prod.fst_sub, Prod.snd_sub] at h₁ ⊢
  linear_combination h₁
namespace Paired
variable {a : RP} {q b c : CP}
def speed (s : Paired a q b c) : RP →L[ℝ] CP := fderiv ℝ s.B a - fderiv ℝ s.C a
theorem speed_eq_zero_iff (s : Paired a q b c) (v : RP) :
    s.speed v = 0 ↔ dot (q-inc a) (inc v) = 0 := by
  have hB := radial_velocity s.anaB.hasStrictFDerivAt.hasFDerivAt s.atB s.uB v
  have hC := radial_velocity s.anaC.hasStrictFDerivAt.hasFDerivAt s.atC s.uC v
  change (fderiv ℝ s.B a) v - (fderiv ℝ s.C a) v = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    rw [← h] at hC
    have hb0 := zero_of_dots s.goodBC hB.2 hC.2
    simpa [hb0, dot] using hB.1.symm
  · intro h
    rw [h] at hB hC
    rw [zero_of_dots s.goodAB hB.1 hB.2, zero_of_dots s.goodAC hC.1 hC.2]
end Paired
private lemma bracket_ne_of_side {u v : CP} (hu : quad u = 1) (hv : quad v = 1)
    (hn : quad (u-v) ≠ 0) (h4 : quad (u-v) ≠ 4) : bracket u v ≠ 0 := by
  intro he
  have hh := bilinear_discriminant hu hv
  rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero] at hh
  exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm h4)) hn) hh.symm
structure Regular (a : RP) (q b c : CP) : Prop where
  uA : quad (q-inc a) = 1
  uB : quad (q-b) = 1
  uC : quad (q-c) = 1
  AB0 : disc b a ≠ 0
  AC0 : disc c a ≠ 0
  BC0 : quad (c-b) ≠ 0
  AB4 : disc b a ≠ 4
  AC4 : disc c a ≠ 4
  BC4 : quad (c-b) ≠ 4
theorem Regular.branches {a : RP} {q b c : CP} (s : Regular a q b c) :
    ∃ kb kc : Branch, ∃ p : Paired a q b c, p.B = G b kb ∧ p.C = G c kc := by
  obtain ⟨kb, hb, eqb⟩ := exists_good_branch s.uA s.uB s.AB0 s.AB4
  obtain ⟨kc, hc, eqc⟩ := exists_good_branch s.uA s.uC s.AC0 s.AC4
  exact ⟨kb, kc, ⟨G b kb, G c kc, analyticAt_G hb, analyticAt_G hc, eqb, eqc,
    eventually_units hb, eventually_units hc,
    bracket_ne_of_side s.uA s.uB (by simpa [disc] using s.AB0) (by simpa [disc] using s.AB4),
    bracket_ne_of_side s.uA s.uC (by simpa [disc] using s.AC0) (by simpa [disc] using s.AC4),
    bracket_ne_of_side s.uB s.uC (by simpa using s.BC0) (by simpa using s.BC4)⟩, rfl, rfl⟩
structure Frame where
  a : RP
  q : RP
  q' : CP
  b : CP
  c : CP
  b' : CP
  c' : CP
  first : Paired a (inc q) b c
  other : Paired a q' b' c'
  moved : q' ≠ inc q
  nonanti : q' ≠ inc a + (inc a - inc q)
namespace Frame
def normal (f : Frame) : RP := f.q-f.a
def tangent (f : Frame) : RP := (-(f.normal.2), f.normal.1)
private lemma norm_one (f : Frame) : f.normal.1 ^ 2 + f.normal.2 ^ 2 = 1 := by
  have he := (f.first.uB.self_of_nhds).1
  rw [f.first.atB] at he
  apply Complex.ofReal_injective
  simpa [normal, quad, inc] using he
private lemma normal_bracket (f : Frame) : bracket (inc f.q-inc f.a) (f.q'-inc f.a) ≠ 0 := by
  have h1 := (f.first.uB.self_of_nhds).1; rw [f.first.atB] at h1
  have h2 := (f.other.uB.self_of_nhds).1; rw [f.other.atB] at h2
  intro he
  obtain h | h := eq_or_neg_of_bracket_zero h1 h2 he
  · exact f.moved (sub_left_inj.mp h)
  · apply f.nonanti
    rw [neg_sub] at h
    calc
      f.q' = (f.q' - inc f.a) + inc f.a := (sub_add_cancel _ _).symm
      _ = inc f.a + (inc f.a - inc f.q) := by rw [h, add_comm]
private lemma first_normal_ne (f : Frame) : f.first.speed f.normal ≠ 0 := by
  rw [ne_eq, f.first.speed_eq_zero_iff]
  have h := f.norm_one
  have he : dot (inc f.q - inc f.a) (inc f.normal) = 1 := by
    apply Eq.trans _ (show ((1:ℝ):ℂ) = 1 by simp)
    rw [← h]
    simp [dot, inc, normal, pow_two]
  rw [he]; exact one_ne_zero
private lemma first_tangent (f : Frame) : f.first.speed f.tangent = 0 := by
  rw [f.first.speed_eq_zero_iff]; simp [dot, tangent, normal, inc]; ring
private lemma other_tangent_ne (f : Frame) : f.other.speed f.tangent ≠ 0 := by
  rw [ne_eq, f.other.speed_eq_zero_iff]
  have he : dot (f.q'-inc f.a) (inc f.tangent) = bracket (inc f.q-inc f.a) (f.q'-inc f.a) := by
    simp [dot, tangent, normal, inc, bracket]; ring
  rw [he]; exact f.normal_bracket
def row (f : Frame) (P Q : CP →L[ℝ] ℝ) (x : RP) : RP := (P (f.first.B x), Q (f.other.B x))
def col (f : Frame) (P Q : CP →L[ℝ] ℝ) (x : RP) : RP := (P (f.first.C x), Q (f.other.C x))
def gap (f : Frame) (P Q : CP →L[ℝ] ℝ) : RP → RP := f.row P Q - f.col P Q
private def gapD (f : Frame) (P Q : CP →L[ℝ] ℝ) : RP →L[ℝ] RP :=
  (P.comp f.first.speed).prod (Q.comp f.other.speed)
private lemma hasStrict_gap (f : Frame) (P Q : CP →L[ℝ] ℝ) :
    HasStrictFDerivAt (f.gap P Q) (f.gapD P Q) f.a := by
  have h₁ := (P.hasStrictFDerivAt.comp f.a
    (f.first.anaB.hasStrictFDerivAt.sub f.first.anaC.hasStrictFDerivAt))
  have h₂ := (Q.hasStrictFDerivAt.comp f.a
    (f.other.anaB.hasStrictFDerivAt.sub f.other.anaC.hasStrictFDerivAt))
  have hh : f.gap P Q = fun x => (P ((f.first.B - f.first.C) x), Q ((f.other.B - f.other.C) x)) := by
    ext x <;> simp [gap, row, col]
  rw [hh]; exact h₁.prodMk h₂
private lemma basis_decomp (f : Frame) (w : RP) :
    w = (w.1*f.normal.1 + w.2*f.normal.2) • f.normal +
      (w.1*f.tangent.1 + w.2*f.tangent.2) • f.tangent := by
  apply Prod.ext
  · simp [tangent]
    linear_combination -w.1*f.norm_one
  · simp [tangent]
    linear_combination -w.2*f.norm_one
private lemma gapD_injective (f : Frame) (P Q : CP →L[ℝ] ℝ)
    (hp : P (f.first.speed f.normal) ≠ 0) (hq : Q (f.other.speed f.tangent) ≠ 0) :
    Function.Injective (f.gapD P Q) := by
  suffices hh : ∀ w, f.gapD P Q w = 0 → w = 0 by
    intro x y he; exact sub_eq_zero.mp (hh _ (by rw [map_sub, he, sub_self]))
  intro w hw
  let s := w.1*f.normal.1 + w.2*f.normal.2
  let t := w.1*f.tangent.1 + w.2*f.tangent.2
  have hdec : w = s • f.normal + t • f.tangent := f.basis_decomp w
  have hD := congrArg (f.gapD P Q) hdec; rw [hw, map_add, map_smul, map_smul] at hD
  have hfst := congrArg Prod.fst hD
  change 0 = s * P (f.first.speed f.normal) + t * P (f.first.speed f.tangent) at hfst
  rw [f.first_tangent, map_zero, mul_zero, add_zero] at hfst
  have hs := (mul_eq_zero.mp hfst.symm).resolve_right hp
  rw [hs, zero_smul, zero_add] at hD
  have hsnd := congrArg Prod.snd hD
  change 0 = t * Q (f.other.speed f.tangent) at hsnd
  have ht := (mul_eq_zero.mp hsnd.symm).resolve_right hq
  rw [hdec, hs, ht, zero_smul, zero_smul, zero_add]
theorem common_transverse {ι : Type*} [Finite ι] (F : ι → Frame) :
    ∃ P Q : CP →L[ℝ] ℝ, ∀ i, ∃ A : RP ≃L[ℝ] RP,
      HasStrictFDerivAt ((F i).gap P Q) (A : RP →L[ℝ] RP) (F i).a := by
  obtain ⟨p, hp⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun i => (F i).first.speed (F i).normal) (fun i => (F i).first_normal_ne)
  obtain ⟨q, hq⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun i => (F i).other.speed (F i).tangent) (fun i => (F i).other_tangent_ne)
  let P := LinearMap.toContinuousLinearMap p; let Q := LinearMap.toContinuousLinearMap q
  refine ⟨P,Q, fun i => ?_⟩
  let L := (F i).gapD P Q
  have hi : Function.Injective L := (F i).gapD_injective P Q (hp i) (hq i)
  have hs := LinearMap.injective_iff_surjective.mp (show Function.Injective L.toLinearMap from hi)
  let A := (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  exact ⟨A, (F i).hasStrict_gap P Q⟩
end Frame
end TransverseCharts
