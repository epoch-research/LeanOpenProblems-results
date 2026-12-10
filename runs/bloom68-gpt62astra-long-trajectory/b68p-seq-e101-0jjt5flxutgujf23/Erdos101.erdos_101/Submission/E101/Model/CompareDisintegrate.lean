import Submission.E101.Model.CompareKernel

/-! # Disintegrating two projections of the same finite measure

The base of `exists_conditional_pair` can be the pair of static marks at a
fixed macro site. It can also include the macro site itself. `exists_spatial_pairKernel`
uses the latter version: it works over the *product* a.e. filter without a
measurability assertion about the existence of couplings. The static mark
spaces need not be standard Borel; only the output spaces are disintegrated.
-/
namespace E101.Model
open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
noncomputable section
variable {B U V : Type*} [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace V]
  [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]

/-- Identification by *mixed* base+output marginals. `J` is not assumed to
be a coupling or a probability measure. Its finiteness and first marginal
are recovered before calling `condKernel`. -/
theorem exists_conditional_pair (d : Measure B) [IsFiniteMeasure d] (J : Measure (B × U × V))
    (K : Kernel B U) [IsMarkovKernel K] (S : Kernel B V) [IsFiniteKernel S]
    (hc : J.map (Prod.map id Prod.fst) = d ⊗ₘ K) (ht : J.map (Prod.map id Prod.snd) = d ⊗ₘ S)
    {ok : B × U × V → Prop} (hs : ∀ᵐ t ∂J, ok t) :
    ∃ ξ : Kernel B (U × V), IsMarkovKernel ξ ∧ d ⊗ₘ ξ = J ∧ ∀ᵐ x ∂d,
      (ξ x).fst = K x ∧ (ξ x).snd = S x ∧ ∀ᵐ t ∂ξ x, ok (x,t) := by
  have hf : J.fst = d := by
    calc J.fst = (J.map (Prod.map id Prod.fst)).fst := (Measure.fst_map_prodMk measurable_snd.fst).symm
         _ = d := by rw [hc,Measure.fst_compProd]
  have : IsFiniteMeasure J := ⟨by rw [← Measure.fst_univ,hf]; exact measure_lt_top _ _⟩
  have he : d ⊗ₘ J.condKernel = J := hf ▸ J.disintegrate J.condKernel
  have hk : J.condKernel.fst =ᵐ[d] K := Kernel.ae_eq_of_compProd_eq <| by
    rw [Kernel.fst_eq,Measure.compProd_map measurable_fst,he,hc]
  have ht' : J.condKernel.snd =ᵐ[d] S := Kernel.ae_eq_of_compProd_eq <| by
    rw [Kernel.snd_eq,Measure.compProd_map measurable_snd,he,ht]
  refine ⟨J.condKernel,inferInstance,he,?_⟩
  filter_upwards [hk,ht',Measure.ae_ae_of_ae_compProd (he ▸ hs)] with x hx hy hz using ⟨hx,hy,hz⟩

section Spatial
variable {Q Y T : Type*} [MeasurableSpace Q] [MeasurableSpace Y] [MeasurableSpace T]

/-- Replace a kernel only on the sites where its mass is not one. This is
useful when a marginal identity controls probabilities only a.e. -/
theorem exists_markov_version (π : Measure Q) (K : Kernel Q Y) (fallback : Measure Y)
    [IsProbabilityMeasure fallback] (h : ∀ᵐ q ∂π, IsProbabilityMeasure (K q)) :
    ∃ H : Kernel Q Y, IsMarkovKernel H ∧ H =ᵐ[π] K := by
  classical
  let s := {q | K q univ = 1}
  have ms : MeasurableSet s := measurableSet_eq_fun (K.measurable_coe MeasurableSet.univ) measurable_const
  refine ⟨Kernel.piecewise ms K (Kernel.const Q fallback),⟨fun q => ⟨?_⟩⟩,?_⟩
  · rw [Kernel.piecewise_apply']; split_ifs with hq
    · exact hq
    · exact measure_univ
  · filter_upwards [h] with q hq
    exact if_pos (show q ∈ s from hq.measure_univ)

/-- Keep the macro site together with the static marks as the conditioning
variable, instead of reattaching it after disintegration. -/
def spatialJoint (π : Measure Q) (J : Kernel Q (B × Y)) : Measure ((Q × B) × Y) :=
  (π ⊗ₘ J).map MeasurableEquiv.prodAssoc.symm

theorem spatialJoint_map (π : Measure Q) [SFinite π] (d : Measure B) [SFinite d]
    (J : Kernel Q (B × Y)) [IsSFiniteKernel J] (f : Y → T) (mf : Measurable f)
    (G : Kernel (Q × B) T) [IsSFiniteKernel G]
    (h : ∀ᵐ q ∂π, (J q).map (Prod.map id f) = d ⊗ₘ G.sectR q) :
    (spatialJoint π J).map (Prod.map id f) = (π.prod d) ⊗ₘ G := by
  have mf' : Measurable (Prod.map (id : B → B) f) := measurable_id.prodMap mf
  have hG : J.map (Prod.map id f) =ᵐ[π] Kernel.const Q d ⊗ₖ G := by
    filter_upwards [h] with q hq
    rw [Kernel.map_apply _ mf',hq,Kernel.compProd_apply_eq_compProd_sectR,Kernel.const_apply]
  calc _ = (π ⊗ₘ J.map (Prod.map id f)).map MeasurableEquiv.prodAssoc.symm := by
         rw [spatialJoint,Measure.compProd_map mf',Measure.map_map (measurable_id.prodMap mf) MeasurableEquiv.prodAssoc.symm.measurable,
           Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap mf')]; rfl
       _ = _ := by rw [Measure.compProd_congr hG,Measure.compProd_assoc,Measure.compProd_const]

/-- Fiberwise joint projections identify a single kernel on `(q, marks)`.
Use an equivalent finite measure on the macro base to disintegrate just
once. In particular we do not require `J` uniformly finite for exceptional
sites, or choose a pointwise disintegration measurably in `q`. -/
theorem exists_spatial_pairKernel (π : Measure Q) [SFinite π] (d : Measure B) [IsFiniteMeasure d]
    (J : Kernel Q (B × U × V)) [IsSFiniteKernel J] (K : Kernel (Q × B) U) [IsMarkovKernel K]
    (S : Kernel (Q × B) V) [IsFiniteKernel S]
    (hc : ∀ᵐ q ∂π, (J q).map (Prod.map id Prod.fst) = d ⊗ₘ K.sectR q)
    (ht : ∀ᵐ q ∂π, (J q).map (Prod.map id Prod.snd) = d ⊗ₘ S.sectR q)
    {ok : (Q × B) × (U × V) → Prop} (mok : MeasurableSet {t | ok t})
    (hs : ∀ᵐ q ∂π, ∀ᵐ t ∂J q, ok ((q,t.1),t.2)) :
    ∃ ξ : Kernel (Q × B) (U × V), IsMarkovKernel ξ ∧ ∀ᵐ x ∂π.prod d,
      (ξ x).fst = K x ∧ (ξ x).snd = S x ∧ ∀ᵐ t ∂ξ x, ok (x,t) := by
  have hπ := (toFinite_absolutelyContinuous π).ae_le
  have read : ∀ᵐ t ∂spatialJoint π.toFinite J, ok t := by
    rw [spatialJoint,ae_map_iff MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable mok]
    exact Measure.ae_compProd_of_ae_ae (MeasurableEquiv.prodAssoc.symm.measurable mok) (hπ hs)
  obtain ⟨ξ,hξ,_,hh⟩ := exists_conditional_pair (π.toFinite.prod d) (spatialJoint π.toFinite J) K S
    (spatialJoint_map _ d J _ measurable_fst K (hπ hc)) (spatialJoint_map _ d J _ measurable_snd S (hπ ht)) read
  exact ⟨ξ,hξ,((absolutelyContinuous_toFinite π).prod Measure.AbsolutelyContinuous.rfl).ae_le hh⟩

end Spatial
end
end E101.Model
