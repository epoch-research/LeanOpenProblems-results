import Submission.NativeCov16

/-! # The actual interval-product lane descriptors and a fixed-spectator contradiction -/
open MeasureTheory ProbabilityTheory Set Function
open FW16.PerSiteCov Erdos101.FlexCollapse E101FlexCoeffs E101FlexProfile
open scoped ProbabilityTheory
namespace FW16.LaneCov
noncomputable section
variable (ι : Type*) [Fintype ι]

abbrev Tag (lo hi : Fin 4 → ℝ) (j : Fin 4) := Icc (lo j) (hi j) × (ι → Icc (-1:ℝ) 1)
abbrev NativePayload (lo hi : Fin 4 → ℝ) (D : ℝ) (j : Fin 4) :=
  (Tag ι lo hi j × Icc (-1:ℝ) 1) × (Icc (-D) D × Icc (-D) D)

def forget {lo hi : Fin 4 → ℝ} (j : Fin 4) (a : Tag ι lo hi j) : ℝ × (ι → ℝ) := (a.1.1,fun i => (a.2 i).1)

theorem forget_emb {lo hi : Fin 4 → ℝ} (j : Fin 4) : MeasurableEmbedding (forget ι (lo:=lo) (hi:=hi) j) := by
  apply Continuous.measurableEmbedding (by unfold forget; fun_prop)
  intro a b h
  refine Prod.ext (Subtype.ext (congrArg Prod.fst h)) (funext fun i => Subtype.ext ?_)
  exact congrFun (congrArg Prod.snd h) i

def boxTable {lo hi : Fin 4 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hband : ∀ j, -M ≤ lo j ∧ hi j ≤ M) (gap : ∀ i j, i < j → hi i < lo j)
    (μ : (j:Fin 4) → Measure (Tag ι lo hi j)) [∀ j, IsFiniteMeasure (μ j)] [∀ j, NeZero (μ j)] :
    Table (Tag ι lo hi) (ℝ × (ι → ℝ)) ι where
  tag := forget ι
  emb := forget_emb ι
  apart := by
    intro i j hij a b h
    have e : (a.1:ℝ) = (b.1:ℝ) := congrArg Prod.fst h
    rcases lt_or_gt_of_ne hij with hh|hh
    · exact (a.1.2.2.trans_lt ((gap i j hh).trans_le b.1.2.1)).ne e
    · exact (b.1.2.2.trans_lt ((gap j i hh).trans_le a.1.2.1)).ne e.symm
  μ := μ
  finite _ := inferInstance
  live _ := inferInstance
  m := Prod.fst
  hm := measurable_fst
  row := Prod.snd
  hr i := (measurable_pi_apply i).comp measurable_snd
  M := M
  mnonneg := hM
  bounded j a := abs_le.2 ⟨(hband j).1.trans a.1.2.1,a.1.2.2.trans (hband j).2⟩
  sep := by
    intro i j a b
    have h : i.castAdd 2 < j.natAdd 2 := by fin_cases i <;> fin_cases j <;> decide
    exact (a.1.2.2.trans_lt ((gap _ _ h).trans_le b.1.2.1)).ne

abbrev liftRead {lo hi : Fin 4 → ℝ} {D:ℝ} (j : Fin 4) (p : NativePayload ι lo hi D j) :
    (Tag ι lo hi j × ℝ) × (Icc (-D) D × Icc (-D) D) := ((p.1.1,p.1.2.1), p.2)

abbrev velo {D:ℝ} (p : Icc (-D) D × Icc (-D) D) : ℝ×ℝ := (p.1.1,p.2.1)


theorem box_no_frozen {lo hi : Fin 4 → ℝ} {M D : ℝ} [Nonempty (Icc (-D) D × Icc (-D) D)] (hM : 0 ≤ M)
    (hband : ∀ j, -M ≤ lo j ∧ hi j ≤ M) (gap : ∀ i j, i < j → hi i < lo j)
    (μ : (j:Fin 4) → Measure (Tag ι lo hi j)) [∀ j, IsFiniteMeasure (μ j)] [∀ j, NeZero (μ j)]
    (N : (j:Fin 4) → Measure (NativePayload ι lo hi D j)) [∀ j, IsFiniteMeasure (N j)]
    (hfst : ∀ j, (N j).map (fun p => (p.1.1,(p.1.2:ℝ))) = (μ j).prod (volume.restrict (Icc (-1:ℝ) 1)))
    (hl : AESpans ((boxTable ι hM hband gap μ).groupLaw (Fin.castAdd 2)) Prod.snd)
    (hr : AESpans ((boxTable ι hM hband gap μ).groupLaw (Fin.natAdd 2)) Prod.snd)
    {Λ : Measure (Fin 4 → ℝ × (ι → ℝ))} [SFinite Λ]
    (frame : IntrinsicFrame (boxTable ι hM hband gap μ).unary Λ Prod.fst Prod.snd)
    (haf : ∀ᵐ e ∂Λ, ∃ x y : ι→ℝ, ∀ i, (e i).2 = x + (e i).1 • y)
    (hslot : ∀ i, Λ.map (fun e => e i) ≪ (boxTable ι hM hband gap μ).unary)
    (hcover : (boxTable ι hM hband gap μ).unary ≪ Measure.sum (fun i : Fin 4 => Λ.map (fun e => e i)))
    (hinj : ∀ᵐ e ∂Λ, Injective fun i => (e i).1)
    (hE : ∑ j, ∫ p, FlexResidual.energy (velo p.2) ∂N j = 1)
    (hO : ∀ θ, ∑ j, ∫ p, FlexResidual.dot (velo p.2)
      (FlexResidual.projectiveAt (p.1.1.1:ℝ) (fun i => (p.1.1.2 i:ℝ)) (p.1.2:ℝ) θ) ∂N j = 0)
    (h : ∀ᵐ z ∂volume.restrict (webDiamond M), ∃ P : Measure (ι → ℝ), IsProbabilityMeasure P ∧
      (∀ i, MemLp (fun c => c i) 2 P) ∧ ∀ i j : Fin 2,
        (boxTable ι hM hband gap μ).PairTest (fun r => ((N r).map (liftRead ι r)).condKernel)
          (fun k => (k.1:ℝ)) (fun k => (k.2:ℝ)) z P (i.castAdd 2) (j.natAdd 2)) : False := by
  have hmread (j : Fin 4) : Measurable (liftRead ι (lo:=lo) (hi:=hi) (D:=D) j) := by fun_prop
  let L := boxTable ι hM hband gap μ
  obtain ⟨θ,hθ⟩ := L.joint_mode_native N (liftRead ι) hmread (fun j => by
    rw [Measure.fst,Measure.map_map measurable_fst (hmread j)]; exact hfst j) (u:=fun k => (k.1:ℝ)) (v:=fun k => (k.2:ℝ))
    (by fun_prop) (by fun_prop) (fun k => abs_le.2 k.1.2) (fun k => abs_le.2 k.2.2) hl hr frame haf hslot hcover hinj h
  exact Table.no_native_fit N _ _ hE hO ⟨θ,hθ⟩
end
end FW16.LaneCov
