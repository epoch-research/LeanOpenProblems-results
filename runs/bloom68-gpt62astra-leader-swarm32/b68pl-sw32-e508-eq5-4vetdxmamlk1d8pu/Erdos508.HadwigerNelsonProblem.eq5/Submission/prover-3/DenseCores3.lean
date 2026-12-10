import Submission.DensityBridge
import Submission.DensityColor
import Submission.Stable11
import Submission.SafeBinary19
import Submission.Trinary22
import Submission.Moser25
import Submission.Angular22
import Submission.Rigid1

/-! # Measurable-to-open regularization for proper five-colorings. -/
open Set Filter MeasureTheory Metric
open scoped Topology
namespace HN

/-- A residual property on a nonempty open set holds at a point with a whole neighborhood
in the closure of the points at which it holds. -/
private lemma residual_witness3 {U : Set ℂ} (hU : IsOpen U) (hn : U.Nonempty)
    {P : ℂ → Prop} (hP : {z : U | P z.val} ∈ residual U) :
    ∃ z : ℂ, P z ∧ closure {x | P x} ∈ 𝓝 z := by
  have := hU.baireSpace
  have := hn.to_subtype
  have hd := dense_of_mem_residual hP
  obtain ⟨z,hz⟩ := hd.nonempty
  refine ⟨z,hz,Filter.mem_of_superset (hU.mem_nhds z.property) ?_⟩
  intro x hx
  let y : U := ⟨x,hx⟩
  have hy := closure_subtype.mp (hd y)
  have hsub : ((↑) : U → ℂ) '' {w : U | P w.val} ⊆ {v | P v} := by
    rintro v ⟨w,hw,rfl⟩; exact hw
  exact closure_mono hsub hy

/-- Every Borel five-coloring with no collisions almost everywhere at each fixed unit shift
can be replaced by a pointwise proper coloring with dense open monochrome cores. -/
theorem denseCores_of_AE (c : ℂ → Fin 5) (hm : Measurable c)
    (hp : ∀ v : ℂ, ‖v‖=1 → ∀ᵐ z ∂volume, c z ≠ c (z+v)) :
    ∃ (U : Fin 5 → Set ℂ) (d : ℂ → Fin 5),
      (∀ i, IsOpen (U i)) ∧ Dense (⋃ i, U i) ∧
      (∀ x y : ℂ, ‖x-y‖=1 → d x ≠ d y) ∧
      (∀ i x, x∈U i → d x=i) ∧ (∀ x, x∈closure (U (d x))) := by
  classical
  obtain ⟨d, hd, hdprop, hmem⟩ := exactify_coloring c hm hp
  obtain ⟨S, hS, hI, hpart, hμ⟩ := DensityShell.extract_classes hm hd hdprop
  let F (i : Fin 5) := (volume.restrict (S i)).support
  have hin (x : ℂ) : x∈F (d x) := by simpa only [F,hμ] using hmem x
  have hcl (i : Fin 5) : F i ⊆ closure {z | d z=i} := by
    simpa only [F,hμ] using support_color_subset_closure11 hd i
  have h3 ⦃i j k : Fin 5⦄ (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
      interior (F i) ∩ interior (F j) ∩ interior (F k) = ∅ := by
    by_contra ne
    obtain ⟨a,b,W,hab,hW,hn,hg⟩ :=
      DensityShell.aeGood_of_triple S hS hI i j k ij jk ki (Set.nonempty_iff_ne_empty.2 ne)
    let G := Trinary22.good S a b
    let m := Trinary22.mark S a b
    have hr : {w : W | AngleShell1.GoodAt G w.val} ∈ residual W := by
      filter_upwards [hg] with p he
      exact (ae_toCircle_iff_circleExp (fun v : Circle ↦ G (p.val+(v:ℂ)))).mp he
    obtain ⟨p, hgp, hdn⟩ := residual_witness3 hW hn hr
    have hedge : AngleShell1.EdgeNeg G m := fun x y hx hy hxy ↦ Trinary22.mark_edge S d hS hI hpart hx hy hxy
    have hval : ∀ x, m x=1 ∨ m x= -1 ∨ m x=0 := by
      intro x; dsimp only [m,Trinary22.mark]; split_ifs <;> simp
    have hz := AngleShell1.forced_zero (Trinary22.measurable_mark S a b) hval hedge hgp hdn
    exact Moser25.not_omit_two p d hdprop hab (Trinary22.omit_of_zero S d hS hI hpart p hgp hz)
  obtain ⟨G,L,ho,hD,hlo,hb,hm',hcl'⟩ := stableLists11 d F (fun _ ↦ Measure.isClosed_support) hin hcl h3
  exact safeBinary d hdprop G L ho hD hlo hm' hb hcl'

end HN
