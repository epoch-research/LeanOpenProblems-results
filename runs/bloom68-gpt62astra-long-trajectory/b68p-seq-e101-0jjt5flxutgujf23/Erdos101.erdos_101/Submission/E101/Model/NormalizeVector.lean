import Submission.E101.Model.NormalizeRadial
import Submission.E101.Process.MarkedPorts

/-! # Readback on the real-line extension

The synthetic vector, not just its projectivization, now commutes with
rebasing. Its time-zero intercept is a static mark on each named wire. -/
namespace E101.Model.Normalize
open Process E101.Bundle Stationary Radial MeasureTheory Function
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}

/-- Exact coefficient vector in the supplied frame (zero padding on the
exceptional boundary, which has zero mass in the selected law). -/
def vector (c : Ω → Vec r) (u : Ω × Fiber ℝ) : Vec r := unscale u.2 • c u.1

theorem measurable_vector {c : Ω → Vec r} (hc : Measurable c) : Measurable (vector c) :=
  (measurable_scalar.comp measurable_snd).smul (hc.comp measurable_fst)

variable [AddAction Cell Ω] {μ : Measure Ω} {X : Ω → Code} {gap : ℝ} {F : ProfileFrame Ω r}
  {c : Ω → Vec r} {L : LineScale μ F c} {ν : Measure (Ω × Fiber ℝ)}

abbrev profile (F : ProfileFrame Ω r) (c : Ω → Vec r) (u : Ω × Fiber ℝ) := F.synth u.1 (vector c u)

abbrev value (F : ProfileFrame Ω r) (c : Ω → Vec r) (u : Ω × Fiber ℝ) (i : Flag) := profile F c u (i,0)

/-- All conclusions concern the original drawing factor. In particular,
the ratio mask used in the calibration is not an output thinning. -/
structure Normalized (X : Ω → Code) (gap : ℝ) (L : LineScale μ F c) (ν : Measure (Ω × Fiber ℝ)) : Prop
    extends FiniteLaw L ν where
  drawing : let _ := L.action; IsDrawing ν gap (X ∘ Prod.fst)
  measurable_vector : Measurable (vector c)
  measurable_value : ∀ i, Measurable fun u => value F c u i
  profile_nonzero : ∀ᵐ u ∂ν, profile F c u ≠ 0
  transport : ∀ᵐ u ∂ν, ∀ g : Cell, vector c (L.radial.shift g u) = F.T g u.1 (vector c u)
  parallel : ∀ᵐ u ∂ν, ∀ i : Flag, profile F c u (i,1) = 0
  named : ∀ᵐ u ∂ν, ∀ i j, (X u.1).same i j = true → value F c u i = value F c u j
  compatible : ∀ᵐ u ∂ν, ∀ p, (X u.1).live p = true → ∃ B A : ℝ, ∀ k : Role, value F c u (p,k) = B+A*(X u.1).vel (p,k)

theorem FiniteLaw.normalized [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] (h : FiniteLaw L ν)
    (D : IsDrawing μ gap X) (phys : F.Physical μ X) (hc : Measurable c) (nz : ∀ᵐ z ∂μ, c z ≠ 0)
    (inj : ∀ᵐ z ∂μ, Injective (F.synth z)) : Normalized X gap L ν := by
  let _ := L.action
  have π := h.base.quasiMeasurePreserving
  have sl : ∀ᵐ u ∂ν, ∀ i : Flag, profile F c u (i,1) = 0 := by
    filter_upwards [π.ae (L.slopes D phys hc)] with u hu i
    simp only [profile,vector,map_smul,Pi.smul_apply,smul_eq_mul,hu,mul_zero]
  refine ⟨h,D.comap h.base h.erg (fun _ => .of_forall fun _ => rfl),measurable_vector hc,?_,?_,?_,sl,?_,?_⟩
  · intro i
    simp only [value,profile,vector,map_smul,Pi.smul_apply,smul_eq_mul]
    exact (measurable_scalar.comp measurable_snd).mul ((measurable_slot hc F _).comp measurable_fst)
  · filter_upwards [h.nonzero,π.ae nz,π.ae inj] with u ht hc hi
    exact fun e => smul_ne_zero ht hc (hi (e.trans (map_zero _).symm))
  · filter_upwards [π.ae L.carries] with u hu g
    change unscale (L.radial.transport g u.1 u.2) • c (g +ᵥ u.1) = F.T g u.1 (unscale u.2 • c u.1)
    rw [L.unscale_transport,map_smul,hu,smul_smul,mul_comm]
  · filter_upwards [π.ae phys.named] with u hu i j e using hu _ i j e 0
  · filter_upwards [sl,π.ae phys.compatible] with u hs hu p hl
    obtain ⟨B,A,hh⟩ := hu (vector c u) p hl
    change ∀ i : Flag, F.synth u.1 (vector c u) (i,1) = 0 at hs
    exact ⟨B,A,fun k => by simpa only [hs,mul_zero,add_zero] using hh k⟩

/-- Read old static marks over a strict factor map. This can be iterated, for
example along the direction and scalar projections. -/
def pullMarks {Λ : Type*} [MeasurableSpace Λ] [AddAction Cell Λ] {η : Measure Λ} {π : Λ → Ω}
    {A : Role → Type*} [∀ k, MeasurableSpace (A k)] (M : StaticMarks μ X A)
    (hπ : MeasurePreserving π η μ) (comm : ∀ (g : Cell) u, π (g +ᵥ u) = g +ᵥ π u) : StaticMarks η (X ∘ π) A where
  mark u := M.mark (π u)
  measurable_mark p k := (M.measurable_mark p k).comp hπ.measurable
  named := hπ.quasiMeasurePreserving.ae M.named
  covariant g := (hπ.quasiMeasurePreserving.ae (M.covariant g)).mono fun u h p k hl => by rw [comm]; exact h p k hl
  speed := M.speed
  measurable_speed := M.measurable_speed
  speed_bound := M.speed_bound
  speed_eq := hπ.quasiMeasurePreserving.ae M.speed_eq
  transverse := M.transverse

namespace Normalized
variable (N : Normalized X gap L ν)

include N in
/-- The exceptional zero/boundary states have zero law. The exact synthesized
profile on the survivor need not have unit norm or any moment. -/
theorem on_line : ∀ᵐ u ∂ν, ∃ t : ℝ, t ≠ 0 ∧ finite t = u.2 ∧ vector c u = t • c u.1 := by
  filter_upwards [N.nonzero] with u hu
  obtain ⟨t,ht,eq⟩ := (finite_nonzero_iff u.2).mp hu
  exact ⟨t,ht,eq,by simp [vector,← eq]⟩

include N in
theorem profile_transport : ∀ᵐ u ∂ν, ∀ g : Cell, profile F c (L.radial.shift g u) = lab g (profile F c u) := by
  filter_upwards [N.transport] with u hu g
  change F.synth (g +ᵥ u.1) _ = _; rw [hu,F.shift]

include N in
theorem value_transport : ∀ᵐ u ∂ν, ∀ g i, value F c (L.radial.shift g u) i = value F c u (Code.moveFlag g i) := by
  filter_upwards [N.profile_transport,N.parallel] with u he hs g i
  simpa only [lab_apply,labMap_k,hs,mul_zero,add_zero] using congrFun (he g) (i,0)

include N in
/-- Works even for an arbitrary base-dependent subspace: no new null-set or
measurability test in a space of submodules is needed. -/
theorem outside (G : Ω → Submodule ℝ Profile) (out : ∀ᵐ z ∂μ, F.synth z (c z) ∉ G z) :
    ∀ᵐ u ∂ν, profile F c u ∉ G u.1 := by
  filter_upwards [N.base.quasiMeasurePreserving.ae out,N.nonzero] with u ho ht
  simpa only [profile,vector,map_smul,(G u.1).smul_mem_iff ht] using ho

/-- Add the scalar to the original (possibly random) marks, on the same
extension. Neither the speed projection nor its transverse ports change. -/
def appendMarks {A : Role → Type*} [∀ k, MeasurableSpace (A k)] (M : StaticMarks μ X A) :
    let _ := L.action; StaticMarks ν (X ∘ Prod.fst) (fun k => A k × ℝ) := by
  let _ := L.action
  let old := pullMarks M N.base (fun _ _ => rfl)
  exact old.withPayload (fun u p k => value F c u (p,k)) (fun p k => N.measurable_value (p,k))
    (N.named.mono fun _ h p q k => h (p,k) (q,k)) (fun g => N.value_transport.mono fun _ h p k _ => h g (p,k))

@[simp] theorem appendMarks_mark {A : Role → Type*} [∀ k, MeasurableSpace (A k)] (M : StaticMarks μ X A)
    (u : Ω × Fiber ℝ) (p : Cell) (k : Role) :
    let _ := L.action; (N.appendMarks M).mark u p k = (M.mark u.1 p k,value F c u (p,k)) := rfl

include N in
/-- If pointwise lab laws are required, take a Borel version which is zero
off a common invariant conull set. No change of law or new base is needed. -/
theorem exists_strict_vector [MeasurableConstVAdd Cell Ω] : ∃ b : Ω × Fiber ℝ → Vec r, Measurable b ∧ b =ᵐ[ν] vector c ∧
    (∀ g u, b (L.radial.shift g u) = F.T g u.1 (b u)) ∧ (∀ u (i : Flag), F.synth u.1 (b u) (i,1) = 0) ∧
    ∀ u i j, (X u.1).same i j = true → F.synth u.1 (b u) (i,0) = F.synth u.1 (b u) (j,0) := by
  classical
  let _ := L.action
  let _ := L.measurable_action
  obtain ⟨s,ms,full,inv,ok⟩ := exists_invariant_good (μ := ν) N.drawing.erg (N.transport.and (N.parallel.and N.named))
  refine ⟨s.indicator (vector c),N.measurable_vector.indicator ms,full.mono fun u hu => Set.indicator_of_mem hu _,?_,?_,?_⟩
  · intro g u
    have e : L.radial.shift g u ∈ s ↔ u ∈ s := inv g u
    by_cases h : u ∈ s
    · simpa only [Set.indicator_of_mem h,Set.indicator_of_mem (e.mpr h)] using (ok u h).1 g
    · simp only [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt e.mp h),map_zero]
  · intro u i; by_cases h : u ∈ s
    · simpa only [Set.indicator_of_mem h] using (ok u h).2.1 i
    · simp [h]
  · intro u i j bit; by_cases h : u ∈ s
    · simpa only [Set.indicator_of_mem h] using (ok u h).2.2 i j bit
    · simp [h]

end Normalized
end
end E101.Model.Normalize
