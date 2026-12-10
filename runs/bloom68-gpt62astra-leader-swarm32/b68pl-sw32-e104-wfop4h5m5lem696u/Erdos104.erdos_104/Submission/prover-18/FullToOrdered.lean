import Submission.DiagramRestrict
import Submission.MixedPieces
import Submission.GaugeSnapshot

/-! Present each mixed-place quota test as a whole proper sorted diagram in the actual
algebraically closed overfield, over a valuation with residue field the original constants. -/
noncomputable section
namespace Erdos104.GaugeLayer.Diagram
open Finset TauCeti Erdos104.PlaceOver
attribute [local instance] Classical.decEq Classical.propDecidable
universe u w t
variable {F : Type u} {I : Type w} {E : Type t} [Field F] [CharZero F] [Algebra ℂ F]
  [Fintype I] [Fintype E] (D : Diagram F I E)

theorem full_to_ordered (hF : IsFunctionField ℂ F) (s : D.Snapshot) {K d T : ℕ}
    (hc : D.PairCap K) (hh : FiniteSortedQuota.{u,u,w,t} K d T) : D.OrderedQuota ℂ d T := by
  intro v S hs b i j l f B hS hf hsort
  rcases B.eq_empty_or_nonempty with rfl | ⟨e₀,he₀⟩
  · simp
  let P := D.geom.oriented b
  have hp : P.site = D.site := by cases b <;> rfl
  have hhS : ∀ e ∈ B, ∀ a, P.site e a ∈ S := hp.symm ▸ hS
  have hPcap : P.PairCap K := by simpa only [PairCap,hp] using hc
  have hz : Function.Injective P.Z := by
    cases b
    · exact (algebraMap F (AlgebraicClosure F)).injective.comp s.Z_inj
    · exact (algebraMap F (AlgebraicClosure F)).injective.comp s.W_inj
  have hw : Function.Injective P.W := by
    cases b
    · exact (algebraMap F (AlgebraicClosure F)).injective.comp s.W_inj
    · exact (algebraMap F (AlgebraicClosure F)).injective.comp s.Z_inj
  have hcP (e) (he : e ∈ B) : P.ProperColor f e := by
    simpa only [ProperColor,hp] using hf e he
  let realP : P.Ordinary := ⟨s.p,s.q,s.p_inj,s.q_inj,fun e a => hp ▸ s.dist_eq_one e a⟩
  obtain ⟨hij,hil,hjl,_⟩ := hsort e₀ he₀
  let σ := orderPerm i j l hij hil hjl
  let P' := P.restrictTo S B hhS σ
  have hs' (e : B) : P'.Sorted (geometric v).O.valuation e 0 1 2 := by
    obtain ⟨_,_,_,h₁,h₂⟩ := hsort e.val e.prop
    exact ⟨by decide,by decide,by decide,h₁,h₂⟩
  have H := hh (geometric v).O.valuation (geometricResidue hF v) P'
    (Ordinary.restrictTo P S B hhS σ realP) (hz.comp Subtype.val_injective) (hw.comp Subtype.val_injective)
    (P.restrict_cap S B hhS σ hPcap) ⟨_, P.restrict_color S B hhS σ f hcP⟩ hs' (by simpa only [Fintype.card_coe] using hs)
  simpa only [Fintype.card_coe] using H

end Erdos104.GaugeLayer.Diagram
