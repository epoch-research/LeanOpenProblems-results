import Submission.LaneCov16

/-! # Return from the canonical type/offset disintegrations to the native screen
-/
open MeasureTheory ProbabilityTheory Set Function Filter
open FW16.PerSiteCov Erdos101.FlexCollapse E101FlexCoeffs E101FlexProfile
namespace FW16.LaneCov
noncomputable section

variable {X B Z : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Z]

theorem native_iff_cond [StandardBorelSpace B] [Nonempty B] (μ : Measure X) [SFinite μ]
    (N : Measure Z) [IsFiniteMeasure N] {read : Z → (X×ℝ)×B} (hr : Measurable read)
    (hfst : (N.map read).fst = μ.prod (volume.restrict (Icc (-1:ℝ) 1)))
    {p : (X×ℝ)×B → Prop} (hp : MeasurableSet {x | p x}) :
    (∀ᵐ z ∂N, p (read z)) ↔ ∀ᵐ a ∂μ, ∀ᵐ s ∂band, ∀ᵐ k ∂(N.map read).condKernel (a,s), p ((a,s),k) := by
  let M := N.map read
  let K := M.condKernel
  have hd : μ.prod band ⊗ₘ K = M := by
    rw [show μ.prod band=M.fst by rw [hfst]; simp [band,restrict_Ioo_eq_restrict_Icc]]
    exact M.disintegrate K
  have hp' : MeasurableSet {w:X×ℝ | ∀ᵐ k ∂K w, p (w,k)} :=
    measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ:=K) hp.compl) measurable_const
  rw [← ae_map_iff hr.aemeasurable hp]
  exact (show (∀ᵐ z ∂M, p z) ↔ ∀ᵐ w ∂μ.prod band, ∀ᵐ k ∂K w, p (w,k) by
    rw [← hd]; exact Measure.ae_compProd_iff hp).trans (Measure.ae_prod_iff_ae_ae hp')

namespace Table
variable {A : Fin 4 → Type*} [∀ j, MeasurableSpace (A j)] {T ι : Type*} [MeasurableSpace T] [Fintype ι]
variable {B : Type*} [MeasurableSpace B] [Nonempty B] [StandardBorelSpace B]
variable {Z : Fin 4 → Type*} [∀ j, MeasurableSpace (Z j)]

private theorem model_measurable {Y : Type*} [MeasurableSpace Y] {m s : Y → ℝ} {g : Y → ι → ℝ}
    (hm : Measurable m) (hs : Measurable s) (hg : Measurable g) (θ : FlexResidual.Coeff (ι→ℝ)) :
    Measurable fun y => FlexResidual.projectiveAt (m y) (g y) (s y) θ := by
  obtain ⟨L,N,H,a,b⟩ := θ
  simp only [FlexResidual.projectiveAt_mk]
  have hL := L.continuous_of_finiteDimensional.measurable.comp hg
  have hN := N.continuous_of_finiteDimensional.measurable.comp hg
  have hH := H.continuous_of_finiteDimensional.measurable.comp hg
  fun_prop

theorem joint_mode_native (L : Table A T ι)
    (N : (j : Fin 4) → Measure (Z j)) [∀ j, IsFiniteMeasure (N j)]
    (read : (j : Fin 4) → Z j → (A j × ℝ) × B) (hread : ∀ j, Measurable (read j))
    (hfst : ∀ j, ((N j).map (read j)).fst = (L.μ j).prod (volume.restrict (Icc (-1:ℝ) 1)))
    {u v : B → ℝ} {C : ℝ} (hu : Measurable u) (hv : Measurable v)
    (ub : ∀ k, |u k| ≤ C) (vb : ∀ k, |v k| ≤ C)
    (hl : AESpans (L.groupLaw (Fin.castAdd 2)) L.row) (hr : AESpans (L.groupLaw (Fin.natAdd 2)) L.row)
    {Λ : Measure (Fin 4 → T)} [SFinite Λ] (frame : IntrinsicFrame L.unary Λ L.m L.row)
    (haf : ∀ᵐ e ∂Λ, ∃ x y : ι→ℝ, ∀ i, L.row (e i) = x + L.m (e i) • y)
    (hslot : ∀ i, Λ.map (fun e => e i) ≪ L.unary)
    (hcover : L.unary ≪ Measure.sum (fun i : Fin 4 => Λ.map (fun e => e i)))
    (hinj : ∀ᵐ e ∂Λ, Injective fun i => L.m (e i))
    (h : ∀ᵐ z ∂volume.restrict (webDiamond L.M), ∃ P : Measure (ι → ℝ), IsProbabilityMeasure P ∧
      (∀ i, MemLp (fun c => c i) 2 P) ∧ ∀ i j : Fin 2,
        L.PairTest (fun b => ((N b).map (read b)).condKernel) u v z P (i.castAdd 2) (j.natAdd 2)) :
    ∃ θ : FlexResidual.Coeff (ι→ℝ), ∀ j, ∀ᵐ p ∂N j,
      let w := read j p; let a := L.tag j w.1.1
      (u w.2,v w.2) = FlexResidual.projectiveAt (L.m a) (L.row a) w.1.2 θ := by
  let K (j : Fin 4) := ((N j).map (read j)).condKernel
  obtain ⟨θ,hθ⟩ := L.joint_mode_four_lanes K hu hv ub vb hl hr frame haf hslot hcover hinj h
  refine ⟨θ,fun j => ?_⟩
  apply (native_iff_cond (L.μ j) (N j) (hread j) (hfst j) (p:=fun w =>
    (u w.2,v w.2) = FlexResidual.projectiveAt (L.m (L.tag j w.1.1)) (L.row (L.tag j w.1.1)) w.1.2 θ) ?_).2 (hθ j)
  have ht : Measurable (fun w : (A j×ℝ)×B => L.tag j w.1.1) := (L.emb j).measurable.comp measurable_fst.fst
  apply measurableSet_eq_fun ((hu.prodMk hv).comp measurable_snd)
  exact model_measurable (L.hm.comp ht) measurable_fst.snd ((measurable_pi_iff.2 L.hr).comp ht) θ

theorem no_native_fit {Θ : Type*} (N : (j : Fin 4) → Measure (Z j))
    (velocity : (j : Fin 4) → Z j → ℝ×ℝ) (model : Θ → (j:Fin 4) → Z j → ℝ×ℝ)
    (hE : ∑ j, ∫ p, FlexResidual.energy (velocity j p) ∂N j = 1)
    (hO : ∀ θ, ∑ j, ∫ p, FlexResidual.dot (velocity j p) (model θ j p) ∂N j = 0)
    (hfit : ∃ θ, ∀ j, velocity j =ᵐ[N j] model θ j) : False := by
  obtain ⟨θ,hθ⟩ := hfit
  have hi (j : Fin 4) : (∫ p, FlexResidual.energy (velocity j p) ∂N j) =
      ∫ p, FlexResidual.dot (velocity j p) (model θ j p) ∂N j := by
    apply integral_congr_ae
    filter_upwards [hθ j] with z hz
    rw [← hz]; simp [FlexResidual.dot,FlexResidual.energy,sq]
  simp_rw [hi] at hE
  linarith only [hE,hO θ]
end Table
end
end FW16.LaneCov
