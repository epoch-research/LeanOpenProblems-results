import Submission.E101OrdinaryPull23

/-!
# A.e. factor maps and a.e. observer skews

For countably many observers, restrict to an actual invariant conull standard Borel
subtype. Its measure pushes forward to precisely the original law, not a conditionally
biased law. `Core.model` reads every line, event, mass and finite cap stencil of an
ordinary model there via an a.e. factor, without padding the original sample.
-/

namespace Erdos101.Ordinary29
namespace ObserverFactor
open Set Function Filter MeasureTheory
noncomputable section
variable {G Γ X Y : Type*} [AddGroup G] [MeasurableSpace Y]

/-- A common conull component on which the action is strict and a chosen collection of
samplewise identities holds. The component need not be ergodic (and has full measure). -/
structure Core (S : G → Y → Y) (Q : Measure Y) (H : Y → Prop) where
  carrier : Set Y
  isMeas : MeasurableSet carrier
  conull : ∀ᵐ y ∂Q, y ∈ carrier
  good : ∀ y ∈ carrier, H y
  mapsTo : ∀ g, MapsTo (S g) carrier carrier
  zero : ∀ y ∈ carrier, S 0 y = y
  add : ∀ g h y, y ∈ carrier → S g (S h y) = S (g+h) y

/-- A.e. laws may have a separate null exception for every translate. `H` need not be
explicitly measurable: any a.e.-true property contains a measurable conull subset. -/
theorem nonempty_core [Countable G] (S : G → Y → Y) (Q : Measure Y) (H : Y → Prop)
    (hS : ∀ g, MeasurePreserving (S g) Q Q) (hH : ∀ᵐ y ∂Q, H y)
    (h0 : S 0 =ᵐ[Q] id) (hadd : ∀ g h, S g ∘ S h =ᵐ[Q] S (g+h)) :
    Nonempty (Core S Q H) := by
  have hplus : ∀ᵐ y ∂Q, ∀ g h, S g (S h y) = S (g+h) y :=
    ae_all_iff.2 fun g ↦ ae_all_iff.2 (hadd g)
  obtain ⟨B,hB,hBm,h⟩ := (hH.and (h0.and hplus)).exists_measurable_mem
  let C := B ∩ ⋂ g, S g ⁻¹' B
  have hc y : y ∈ C ↔ y ∈ B ∧ ∀ g, S g y ∈ B := by simp [C]
  refine ⟨⟨C, hBm.inter (MeasurableSet.iInter fun g ↦ (hS g).measurable hBm), ?_,
    fun y hy ↦ (h y ((hc y).mp hy).1).1, ?_, fun y hy ↦ (h y ((hc y).mp hy).1).2.1,
    fun g h' y hy ↦ (h y ((hc y).mp hy).1).2.2 g h'⟩⟩
  · filter_upwards [hB, ae_all_iff.2 (fun g ↦ (hS g).quasiMeasurePreserving.ae hB)] with y hy hsy
    exact (hc _).2 ⟨hy, hsy⟩
  · intro g y hy
    obtain ⟨hy,hw⟩ := (hc y).1 hy
    exact (hc _).2 ⟨hw g, fun f ↦ (h y hy).2.2 f g ▸ hw (f+g)⟩

variable {S : G → Y → Y} {Q : Measure Y} {H : Y → Prop} (C : Core S Q H)

abbrev Core.Space := C.carrier

def Core.law : Measure C.Space := Q.comap Subtype.val

@[instance_reducible] def Core.action : AddAction G C.Space where
  vadd g y := ⟨S g y,C.mapsTo g y.2⟩
  zero_vadd y := Subtype.ext (C.zero y y.2)
  add_vadd g h y := Subtype.ext (C.add g h y y.2).symm

instance Core.instAction : AddAction G C.Space := C.action
instance Core.instStandardBorel [StandardBorelSpace Y] : StandardBorelSpace C.Space :=
  C.isMeas.standardBorel

theorem Core.projection : MeasurePreserving (Subtype.val : C.Space → Y) C.law Q :=
  ⟨measurable_subtype_coe,(map_comap_subtype_coe C.isMeas Q).trans (Measure.restrict_eq_self_of_ae_mem C.conull)⟩

instance Core.instProbability [IsProbabilityMeasure Q] : IsProbabilityMeasure C.law :=
  (Measure.isProbabilityMeasure_map_iff C.projection.aemeasurable).1 (C.projection.map_eq.symm ▸ inferInstance)

@[simp] theorem Core.val_move (g : G) (y : C.Space) : (↑(g +ᵥ y) : Y) = S g y := rfl

theorem Core.measurable_move (g : G) (hg : Measurable (S g)) :
    Measurable (fun y : C.Space ↦ g +ᵥ y) := (hg.comp measurable_subtype_coe).subtype_mk

theorem Core.preserving (g : G) (hg : MeasurePreserving (S g) Q Q) :
    MeasurePreserving (fun y : C.Space ↦ g +ᵥ y) C.law C.law := by
  have hp := C.projection
  have hm := C.measurable_move g hg.measurable
  refine ⟨hm, (MeasurableEmbedding.subtype_coe C.isMeas).map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe hm, hp.map_eq]
  change C.law.map (S g ∘ Subtype.val) = Q
  rw [← Measure.map_map hg.measurable measurable_subtype_coe, hp.map_eq, hg.map_eq]

theorem Core.joint [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G] (hS : ∀ g, Measurable (S g)) :
    Measurable fun z : G × C.Space ↦ z.1 +ᵥ z.2 :=
  measurable_from_prod_countable_right fun g ↦ C.measurable_move g (hS g)

variable [AddGroup Γ] [MeasurableSpace Γ] [MeasurableSpace X] [StandardBorelSpace X] [AddAction Γ X]
variable {v : Γ →+ Plane} {P : Measure X} [IsProbabilityMeasure P]

/-- Supply action/equivariance only on the chosen core. The result is on the actual measurable
subtype of the original state (no enlarged coding space). All masks and names are literally
obtained by evaluation at `p ↑y`. -/
def Core.model [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G] [StandardBorelSpace Y]
    [IsProbabilityMeasure Q] (D : OrdinaryModel v P) (χ : G →+ Γ) (hχ : Measurable χ)
    (p : Y → X) (hp : MeasurePreserving p Q P) (hS : ∀ g, MeasurePreserving (S g) Q Q)
    (hcov : ∀ y ∈ C.carrier, ∀ g, p (S g y) = χ g +ᵥ p y) : OrdinaryModel (v.comp χ) C.law :=
  D.pullbackAlong χ hχ (p ∘ Subtype.val) (hp.comp C.projection) (fun g y ↦ hcov y y.2 g)
    (C.joint fun g ↦ (hS g).measurable) (fun g ↦ C.preserving g (hS g))

omit [MeasurableSpace Γ] [MeasurableSpace X] [StandardBorelSpace X] in
/-- Choose a conull core simultaneously for any a.e. samplewise property (no measurability
or covariance required of `H`) and all the factor identities. Then `C.model` is available.
This accepts the a.e. laws native to random compact-pack extensions. -/
theorem nonempty_factor_core [Countable G] (S : G → Y → Y) (Q : Measure Y) (H : Y → Prop)
    (χ : G →+ Γ) (p : Y → X) (hS : ∀ g, MeasurePreserving (S g) Q Q) (hH : ∀ᵐ y ∂Q, H y)
    (h0 : S 0 =ᵐ[Q] id) (hadd : ∀ g h, S g ∘ S h =ᵐ[Q] S (g+h))
    (hcov : ∀ g, ∀ᵐ y ∂Q, p (S g y) = χ g +ᵥ p y) :
    Nonempty (Core S Q (fun y ↦ H y ∧ ∀ g, p (S g y) = χ g +ᵥ p y)) :=
  nonempty_core S Q _ hS (hH.and (ae_all_iff.2 hcov)) h0 hadd

end
end ObserverFactor
end Erdos101.Ordinary29
