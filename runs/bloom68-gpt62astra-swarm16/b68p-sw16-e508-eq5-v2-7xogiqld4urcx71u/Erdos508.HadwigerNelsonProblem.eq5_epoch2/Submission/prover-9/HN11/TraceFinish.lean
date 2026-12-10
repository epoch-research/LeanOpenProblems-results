import Submission.HN.HN12.QuadCenters
import Submission.HN11.C4Final
import Submission.HN.R16Palette

namespace HN11
open Set Metric Filter MeasureTheory Function
open scoped Real Topology
noncomputable section
/-- Compact nonforest trace sequences and the no-five-germ property force a binary rim. -/
theorem binary_of_traces [MeasurableSpace Circle] [BorelSpace Circle] (μ : Measure Circle)
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {c : ℂ → Fin 5} (hc : AEMeasurable c volume)
    (hp : ∀ x y, ‖x-y‖=1 → c x ≠ c y) {K : Set ℂ} (hK : IsCompact K)
    {P : ℕ → ℝ → Finset (Fin 5)} {G : ℕ → SimpleGraph (Fin 5)} {a : ℕ → ℂ} {δ : ℕ → ℝ}
    (ha : ∀ n, a n ∈ K) (hT : ∀ n, HNShape.Trace R16Radian.m (G n) (P n) (δ n))
    (hG : ∀ n, ¬(G n).IsAcyclic) (hδ : Tendsto δ atTop (𝓝 0))
    (hinc : ∀ n i j, (G n).Adj i j → a n ∈ (volume.restrict (c ⁻¹' {i})).support)
    (hmiss : ∀ x ∈ K, ∃ i, ∃ r>0, volume ((c ⁻¹' {i}) ∩ ball x r)=0)
    (hP : ∀ n, AEMeasurable (P n) R16Radian.m) (hper : ∀ n, Periodic (P n) (2*π))
    (hR : ∀ n, ∀ᵐ z ∂ R16Radian.m, Disjoint (P n z) (P n (z+π/3)))
    (hF : ∀ n, ∀ᵐ p ∂ R16Radian.m.prod R16Radian.m, c (a n+(Circle.exp p.1:ℂ)+(Circle.exp p.2:ℂ)) ∉ P n p.1) :
    ∃ (hue : Bool → Fin 5), Injective hue ∧ ∃ x ∈ K, ∃ g b, R16Mask.BinaryRim μ g c hue x b := by
  obtain ⟨σ,φ,_,x,hx,hconv,ht | ⟨hq,r,hr,hh⟩⟩ := HNShape.compact_alternative hK ha hT hG hδ hinc hmiss
  · have hhits : Tendsto (fun n => R16Radian.m.real {t | (σ ∘ HNC4Shape.triRep) false ∉ P (φ n) t ∧
          (σ ∘ HNC4Shape.triRep) true ∉ P (φ n) t}) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, HNC4Shape.triRep, HNC4Shape.tri_misses] using ht
    exact ⟨σ ∘ HNC4Shape.triRep, HNC4Shape.triHue_injective _, R16Radian.binary_of_hit μ (fun n => hP (φ n))
      (fun n => hper (φ n)) hhits (fun n => hR (φ n)) hK (fun n => ha (φ n)) hc (fun n => hF (φ n))⟩
  · obtain ⟨j,hj,g,b,H⟩ := HN11.C4.quad_binary μ (fun n => hP (φ n)) (fun n => hper (φ n))
      hq (fun n => hR (φ n)) hconv hc (fun n => hF (φ n)) hp hr hh
    exact ⟨_,hj,x,hx,g,b,H⟩
end
end HN11
