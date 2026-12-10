import Submission.E101.Topology.RadialCocycle
import Submission.E101.Linear.BundleFull
import Submission.E101.Process.Parallel

/-! # The real line of representatives of a transported direction

The coordinate `t` stands for `t • c z`. Its multiplier is signed. Extract it
from the two vectors, then totalize on the complement of one invariant Borel
conull set; no pointwise cocycle law is required of the input ray. -/
namespace E101.Model.Normalize
open Process E101.Bundle Stationary MeasureTheory Function Matrix Radial
open scoped Classical
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {r : ℕ} {μ : Measure Ω}
  {F : ProfileFrame Ω r} {c : Ω → Vec r}

abbrev reading (F : ProfileFrame Ω r) (c : Ω → Vec r) (z : Ω) (i : Flag) := F.synth z (c z) (i,0)

theorem measurable_slot (hc : Measurable c) (F : ProfileFrame Ω r) (s : Motion.FlagSlot) :
    Measurable fun z => F.synth z (c z) s := by
  simp_rw [F.read_eq_sum]
  exact Finset.measurable_fun_sum _ fun j _ => ((measurable_pi_apply j).comp hc).mul (F.measurable_eval s j)

structure LineScale (μ : Measure Ω) (F : ProfileFrame Ω r) (c : Ω → Vec r) where
  mult : Cell → Ω → ℝ
  measurable : ∀ g, Measurable (mult g)
  nz : ∀ g z, mult g z ≠ 0
  zero : ∀ z, mult 0 z = 1
  add : ∀ g h z, mult (g+h) z = mult g (h +ᵥ z) * mult h z
  carries : ∀ᵐ z ∂μ, ∀ g : Cell, F.T g z (c z) = mult g z • c (g +ᵥ z)

theorem exists_lineScale [MeasurableConstVAdd Cell Ω] (erg : ErgodicLaw μ) (hc : Measurable c)
    (nz : ∀ᵐ z ∂μ, c z ≠ 0)
    (line : ∀ g : Cell, ∀ᵐ z ∂μ, ∃ u : ℝ, u ≠ 0 ∧ F.T g z (c z) = u • c (g +ᵥ z)) :
    Nonempty (LineScale μ F c) := by
  obtain ⟨s,ms,full,inv,good⟩ := exists_invariant_good erg (nz.and (ae_all_iff.mpr line))
  let a (g : Cell) (z : Ω) := (F.T g z (c z) ⬝ᵥ c (g +ᵥ z)) / (c (g +ᵥ z) ⬝ᵥ c (g +ᵥ z))
  have mT (g : Cell) : Measurable fun z => F.T g z (c z) :=
    (measurable_uncurry_of_continuous_of_measurable (fun z => (F.T g z).toLinearMap.continuous_of_finiteDimensional)
      (fun v => measurable_pi_lambda _ (F.measurable_T g v))).comp (hc.prodMk measurable_id)
  have ma (g : Cell) : Measurable (a g) := by
    have m := hc.comp (measurable_const_vadd g)
    exact ((continuous_fst.dotProduct continuous_snd).measurable.comp ((mT g).prodMk m)).div
      ((continuous_fst.dotProduct continuous_snd).measurable.comp (m.prodMk m))
  have ok g z (hz : z ∈ s) : a g z ≠ 0 ∧ F.T g z (c z) = a g z • c (g +ᵥ z) := by
    obtain ⟨u,hu,e⟩ := (good z hz).2 g
    have hd := not_imp_not.mpr (dotProduct_self_eq_zero (v := c (g +ᵥ z))).mp ((good _ ((inv g z).2 hz)).1)
    have ea : a g z = u := by simp [a,e,smul_dotProduct,hd]
    exact ea ▸ ⟨hu,e⟩
  let b g z := if z ∈ s then a g z else 1
  refine ⟨⟨b,fun g => Measurable.ite ms (ma g) measurable_const,fun g z => ?_,fun z => ?_,fun g h z => ?_,
    full.mono fun z hz g => by simpa only [b,if_pos hz] using (ok g z hz).2⟩⟩
  · by_cases hz : z ∈ s <;> simp [b,hz,(fun h => (ok g z h).1)]
  · by_cases hz : z ∈ s
    · apply smul_left_injective ℝ (good z hz).1
      simpa only [b,if_pos hz,F.zero,zero_vadd,one_smul] using (ok 0 z hz).2.symm
    · simp [b,hz]
  · by_cases hz : z ∈ s
    · have hh := (inv h z).2 hz
      apply smul_left_injective ℝ (good _ ((inv (g+h) z).2 hz)).1
      simp only [b,if_pos hz,if_pos hh,← (ok (g+h) z hz).2,F.add,(ok h z hz).2,map_smul,(ok g _ hh).2,
        ← add_vadd,smul_smul,mul_comm (a h z)]
    · simp [b,hz,mt (inv h z).1 hz]

namespace LineScale
variable (L : LineScale μ F c)

def equiv (g : Cell) (z : Ω) : ℝ ≃ₗ[ℝ] ℝ := LinearEquiv.smulOfUnit (Units.mk0 _ (L.nz g z))

@[simp] theorem equiv_apply (g : Cell) (z : Ω) (t : ℝ) : L.equiv g z t = L.mult g z * t := rfl

def radial : Scenery.Cocycle Ω (Fiber ℝ) := linearCocycle L.equiv
  (fun g _ => (L.measurable g).mul measurable_const) (fun z t => by simp [L.zero])
  (fun g h z t => by simp [L.add,mul_assoc])

@[simp] theorem radial_finite (g : Cell) (z : Ω) (t : ℝ) :
    L.radial.transport g z (finite t) = finite (L.mult g z * t) := transport_finite ..

@[instance_reducible] def action : AddAction Cell (Ω × Fiber ℝ) where
  vadd := L.radial.shift
  zero_vadd u := Prod.ext (zero_vadd _ u.1) (L.radial.zero u.1 u.2)
  add_vadd g h u := Prod.ext (add_vadd g h u.1) (L.radial.add g h u.1 u.2)

theorem measurable_action [MeasurableConstVAdd Cell Ω] : let _ := L.action; MeasurableConstVAdd Cell (Ω × Fiber ℝ) :=
  let _ := L.action; ⟨L.radial.measurable_shift⟩

variable {X : Ω → Code} {gap : ℝ}

include L in
theorem slopes [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] (D : IsDrawing μ gap X)
    (phys : F.Physical μ X) (hc : Measurable c) : ∀ᵐ z ∂μ, ∀ i : Flag, F.synth z (c z) (i,1) = 0 := by
  have h := Pin.parallel_of_stationary_ray D (measurable_slot hc F)
    (phys.named.mono fun z h => h (c z)) (fun g => L.carries.mono fun z hz => by
      refine ⟨(L.mult g z)⁻¹,inv_ne_zero (L.nz g z),?_⟩
      rw [← F.shift,hz,map_smul,inv_smul_smul₀ (L.nz g z)])
  filter_upwards [h,phys.padded] with z hz hp i
  cases e : (X z).live i.1 with
  | true => exact hz i e
  | false => exact hp _ i e 1

theorem read_shift (sl : ∀ᵐ z ∂μ, ∀ i : Flag, F.synth z (c z) (i,1) = 0) :
    ∀ᵐ z ∂μ, ∀ g i, L.mult g z * reading F c (g +ᵥ z) i = reading F c z (Code.moveFlag g i) := by
  filter_upwards [L.carries,sl] with z hz hs g i
  simpa only [hz g,map_smul,Pi.smul_apply,smul_eq_mul,hs,mul_zero,add_zero] using F.shift_k g z (c z) i

end LineScale
end
end E101.Model.Normalize
