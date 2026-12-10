import Submission.HN.HN13Join
import Submission.HN.HNDraft.RadonContact
import Submission.HN.HN5.PanelAdapters
import Submission.HN.HN8.Window

/-! A single cyclic contact root with all the required physical/angular properties. -/
noncomputable section
namespace HN13PerErr
open Set Filter Function MeasureTheory
open HNPhysical HN5.Palette
open scoped Real Topology

/-- All fields refer to the same center, graph, and measurable periodic list. -/
structure Admissible (c : ℂ → Fin 5) (δ : ℝ) where
  x : ℂ
  G : SimpleGraph (Fin 5)
  P : ℝ → Finset (Fin 5)
  x_in : x ∈ HNMesh.Q
  cyclic : ¬ G.IsAcyclic
  trace : HNShape.Trace HN13Limit.ang G P δ
  measurable : Measurable P
  periodic : Periodic P (2 * Real.pi)
  turn : ∀ᵐ t ∂HN13Limit.ang, Disjoint (P t) (P (t + Real.pi/3))
  avoids : ∀ᵐ p ∂HN13Limit.ang.prod HN13Limit.ang,
    c (x + HN13Physical.cis p.1 + HN13Physical.cis p.2) ∉ P p.1
  incident : ∀ i j, G.Adj i j → x ∈ (volume.restrict (c ⁻¹' {i})).support

/-- Fill the `trace` fields on the actual palette, not an independently chosen weak limit. -/
theorem of_contact {c : ℂ → Fin 5} {δ : ℝ} {R : Regions c} (D : ContactRoot R δ)
    (hc : ∀ x y, ‖x-y‖=1 → c x ≠ c y) : Nonempty (Admissible c δ) := by
  have h0 := tendsto_nhds_of_tendsto_nhdsWithin D.r_zero
  obtain ⟨φ,hφ,A,hL,hb,he,_,_⟩ := exists_panel_subseq (w := bits R.S) 2 D.a_lim h0
    (fun n ↦ (D.r_pos n).ne') (fun i ↦ measurable_bit (R.meas i)) (fun i ↦ bit_range (R.S i))
  have hInd : IndependentRegions R.S := u_independent R hc
  have hsum := A.sum_eq_one_regions R.meas R.aeClass
  have ha := A.avoids_regions R.meas hInd (covers_of_ae_classes R.aeClass)
  have hcap := HN8.window_rim_card_le_two D.x c hc (make A.mass) (measurable_make A.mass).aemeasurable ha
  have hturn := A.cross (fun i ↦ measurable_bit (R.meas i)) (fun i ↦ bit_range (R.S i))
    (bits_independent hInd) A
  refine ⟨⟨D.x,D.graph,make A.mass,D.x_in,D.cyclic,?_,measurable_make _,periodic_make _,hturn,ha,
    fun i j hij ↦ D.mem_class_support hij⟩⟩
  have hmem := make_ae_radialList A.mass
  have hMass := A.mass
  rw [hL] at hsum hMass
  have heq : make A.mass =ᵐ[HN13Limit.ang] HN13Limit.palette HN13Limit.rad A.h :=
    (show make A.mass =ᵐ[HN5.Slices.angles] radialList 2 A.h from by
      calc _ =ᵐ[HN5.Slices.angles] radialList A.L A.h := hmem
           _ = _ := by rw [hL])
  apply D.trace_of_orth heq hcap hMass hsum
  intro i
  have ht := A.tests i
  rw [hL,hb,he] at ht
  exact HN13Join.ae_mul_flat_eq_zero (R.meas i) (hInd i) (D.r_zero.comp hφ.tendsto_atTop)
    (D.diskProfile i) (D.u_subseq hφ i) ht (hMass i)

/-- Every positive tolerance has an admissible root for the given single coloring. -/
theorem exists_admissible {c : ℂ → Fin 5} (hm : AEMeasurable c volume)
    (hc : ∀ x y, ‖x-y‖ = 1 → c x ≠ c y) {δ : ℝ} (hδ : 0 < δ) : Nonempty (Admissible c δ) := by
  obtain ⟨R⟩ := regions_of_ae hm
  obtain ⟨D⟩ := measurable_contact R hc hδ
  exact of_contact D hc

end HN13PerErr
