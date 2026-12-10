import Submission.OrdinaryParameter
import Submission.TCPlaceChart
import Submission.NormalizedDerivative
import Submission.LocalCoordinateLoss
import Submission.FunctionFieldBudget

/-! # A global derivation with prescribed contact loss at ordinary fibres -/

open TauCeti
open scoped IntermediateField
namespace Erdos104.PlaceBudget

variable {k F K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field K]
  [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] [FiniteDimensional F K]

/-- The local assertions do not require any presentation of the extension as a
plane curve: a normalized absolute derivative is a scalar ordinary derivative
in every local chart. -/
structure Loss (D : Derivation k K K) (tests : Finset (Place k K)) : Prop where
  poles : ∀w : Place k K, ∀f:K, max (-w.ord (D f)) 0 ≤
    2 * max (-w.ord f) 0 + ((Place.ramificationIdx F w:ℤ)-1)
  regular : ∀w ∈ tests, ∀f:K, 0≤w.ord f →
    -((Place.ramificationIdx F w:ℤ)-1) ≤ w.ord (D f)
  contact : ∀w ∈ tests, ∀f:K, w.ord f≠0 →
    D f ≠ 0 ∧ w.ord (D f) = w.ord f - (Place.ramificationIdx F w:ℤ)

/-- One normalization on a rational base, valid simultaneously on any
prescribed finite set of places upstairs. -/
theorem exists_loss (hF : IsFunctionField k F) (hK : IsFunctionField k K) (x : F)
    (hx : Transcendental k x) (hxg : k⟮x⟯ = ⊤) (tests : Finset (Place k K)) :
    ∃D : Derivation k K K, Loss (F:=F) D tests := by
  classical
  let down (w : Place k K) := Place.restrict k F w
  obtain ⟨t,_,ht,htg,hreg,hcase⟩ := OrdinaryParameter.exists_ordinary_parameter hF hx hxg
    (tests.image down)
  let u := algebraMap F K t
  have hu : Transcendental k u := (transcendental_algebraMap_iff (algebraMap F K).injective).mpr ht
  obtain ⟨D,hDu⟩ := NormalizedDerivative.exists_normalized hK hu
  let := hK.finiteDimensional_adjoin hu
  have hdim (f : K) : IsAlgebraic k⟮u⟯ f := Algebra.IsAlgebraic.isAlgebraic f
  let e (w : Place k K) : ℤ := Place.ramificationIdx F w
  have hu' (w) (c : k) : w.ord (u-algebraMap k K c) = e w * (down w).ord (t-algebraMap k F c) := by
    change w.ord (algebraMap F K t - algebraMap k K c) = _
    rw [IsScalarTower.algebraMap_apply k F K c, ← map_sub]
    exact Place.ord_algebraMap_restrict k F w _
  have alt (w : Place k K) : ∃c : k,
      let m := w.ord (u - algebraMap k K c)
      (m=e w ∨ m= - e w) ∧ (w∈tests → m=e w) := by
    rcases hcase (down w) with hp|⟨c,hc⟩
    · have h0 := hu' w 0
      simp only [map_zero,sub_zero,hp,mul_neg,mul_one] at h0
      refine ⟨0,Or.inr (by simpa only [map_zero,sub_zero] using h0),?_⟩
      intro h
      have hr := hreg _ (Finset.mem_image_of_mem down h)
      omega
    · exact ⟨c, by simp [hu',hc]⟩
  have place (w : Place k K) : ∃(φ : K →ₐ[k] LaurentSeries k) (m:ℤ) (γ:LaurentSeries k),
      (∀f, (φ f).order=w.ord f) ∧ (m=e w ∨ m= - e w) ∧ (w∈tests→m=e w) ∧
      LocalCoordinateLoss.IsScalar φ D m γ := by
    obtain ⟨_,_,φ,ho,_⟩ := TCPlaceChart.exists_uniformizer_chart hK w
    obtain ⟨c,hs,hgood⟩ := alt w
    have hp : 0<e w := by dsimp only [e]; exact_mod_cast Place.ramificationIdx_pos F w
    have nz : (φ (u-algebraMap k K c)).order ≠ 0 := by rw [ho]; rcases hs with h|h <;> omega
    have hl := LocalCoordinateLoss.scalar_shift φ D u hDu hdim c nz
    rw [ho] at hl
    exact ⟨φ,_,_,ho,hs,hgood,hl⟩
  refine ⟨D,?_,?_,?_⟩
  · intro w f
    obtain ⟨φ,m,γ,ho,hs,_,h⟩ := place w
    simpa only [ho] using h.pole_loss (Place.ramificationIdx_pos F w) hs f
  · intro w hw f hf
    obtain ⟨φ,m,γ,ho,_,hgood,h⟩ := place w
    have him := h.order_regular (f:=f) (by rwa [ho])
    rw [ho, hgood hw] at him
    have hp : 0 < e w := by dsimp only [e]; exact_mod_cast Place.ramificationIdx_pos F w
    change -(e w-1) ≤ _; omega
  · intro w hw f hf
    obtain ⟨φ,m,γ,ho,_,hgood,h⟩ := place w
    obtain ⟨hn,he⟩ := h.relative_jet (f:=f) (by rwa [ho])
    exact ⟨fun hz ↦ hn (hz ▸ map_zero φ), by simpa only [ho,hgood hw] using he⟩

end Erdos104.PlaceBudget
