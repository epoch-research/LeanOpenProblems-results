import Submission.E101OrdinaryCore23
import Submission.E101PackBridge23

/-!
# Strict ordinary observer model over the positive recharted quotient norm pack
-/
namespace Erdos101.PackModel
open Set Filter Function MeasureTheory Erdos101.Ordinary29 ObserverFactor Erdos101.PackBridge
open E101Minimal24 E101Kernel24 E101QuotChart24 E101Fiber24
open scoped E101Minimal24 MatrixGroups
noncomputable section
variable {K W ι X Y : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable [AddAction Site X] [MeasurableSpace Y] {d : ℕ}

abbrev T (g : Site) (x : X) := g +ᵥ x

structure Extension (a : W → AbsoluteValue K ℝ) (ν : ProbabilityMeasure Y) (S : Site → Y → Y)
    (M : Site → X → PGL(ι,K)) (loc : Y → X × Flat K ι d) (frame : Y → PGL(d,K))
    (H : Y → Prop) where
  law : ProbabilityMeasure (Y × NormPack a (Fin d))
  marginal : law.map measurable_fst.aemeasurable = ν
  preserving : ∀ g, MeasurePreserving (packSkew a S (rechartChange S M loc frame) g) (law : Measure _) law
  core : Core (packSkew a S (rechartChange S M loc frame)) (law : Measure _) fun z ↦
    H z.1 ∧ (∀ p v, v ≠ 0 → 0 < (z.2 p).val v) ∧ ∀ g, loc (S g z.1) = qStep T M d g (loc z.1)

variable {a : W → AbsoluteValue K ℝ} {ν : ProbabilityMeasure Y} {S : Site → Y → Y}
variable {M : Site → X → PGL(ι,K)} {loc : Y → X × Flat K ι d} {frame : Y → PGL(d,K)} {H : Y → Prop}
variable (E : Extension a ν S M loc frame H)

abbrev Extension.State := E.core.Space

theorem Extension.projects : MeasurePreserving (fun z : E.State ↦ z.val.1) E.core.law ν :=
  (show MeasurePreserving Prod.fst (E.law : Measure (Y × NormPack a (Fin d))) (ν : Measure Y) from
    ⟨measurable_fst,congrArg ProbabilityMeasure.toMeasure E.marginal⟩).comp E.core.projection


theorem Extension.positive (z : E.State) (p : W) (v : Fin d → K) (hv : v ≠ 0) :
    0 < (z.val.2 p).val v := (E.core.good _ z.property).2.1 p v hv

theorem Extension.loc_cov (g : Site) (z : E.State) :
    loc (g +ᵥ z).val.1 = qStep T M d g (loc z.val.1) := (E.core.good _ z.property).2.2 g


variable [Countable W] [Countable K] [MeasurableSpace X] [StandardBorelSpace X] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]

def Extension.model (D : OrdinaryModel lattice μ)
    (hp : MeasurePreserving (fun y ↦ (loc y).1) (ν : Measure Y) μ) : OrdinaryModel lattice E.core.law :=
  D.pullback (fun z : E.State ↦ (loc z.val.1).1) (hp.comp E.projects)
    (fun g z ↦ congrArg Prod.fst (E.loc_cov g z))
    (E.core.joint fun g ↦ (E.preserving g).measurable) (fun g ↦ E.core.preserving g (E.preserving g))

theorem exists_extension (D : OrdinaryModel lattice μ) (a : W → AbsoluteValue K ℝ)
    (hd : 0 < d) (ν : ProbabilityMeasure Y) (S : Site → Y → Y) (M : Site → X → PGL(ι,K))
    (loc : Y → X × Flat K ι d) (frame : Y → PGL(d,K)) (H : Y → Prop)
    (hN : NoFlat T M μ d) (hM : ∀ g, Measurable (M g))
    (hS : ∀ g, MeasurePreserving (S g) (ν : Measure Y) ν) (hl : Measurable loc)
    (hμ : (ν : Measure Y).map (fun y ↦ (loc y).1) = μ)
    (hpos : ∀ g, loc ∘ S g =ᵐ[(ν : Measure Y)] qStep T M d g ∘ loc) (hf : Measurable frame)
    (hH : ∀ᵐ y ∂(ν : Measure Y), H y) (h0 : S 0 =ᵐ[(ν : Measure Y)] id)
    (hadd : ∀ g h, S g ∘ S h =ᵐ[(ν : Measure Y)] S (g+h))
    (hMadd : ∀ g h, ∀ᵐ x ∂μ, M (g+h) x = M g (T h x) * M h x) :
    Nonempty (Extension a ν S M loc frame H) := by
  obtain ⟨Q,hm,hp,hn⟩ := exists_positive_pack_lift a hd ν hN (fun g ↦ (D.preserving g).measurable)
    hM hS hl hμ hpos hf h0 hadd hMadd
  have hπ : MeasurePreserving Prod.fst (Q : Measure (Y × NormPack a (Fin d))) (ν : Measure Y) :=
    ⟨measurable_fst,congrArg ProbabilityMeasure.toMeasure hm⟩
  let B := rechartChange S M loc frame
  have hB := rechartChange_add (frame := frame) hl hμ hpos hadd hMadd
  let F := packSkew a S B
  have hF0 : F 0 =ᵐ[(Q : Measure _)] id := by
    filter_upwards [hπ.quasiMeasurePreserving.ae h0, hπ.quasiMeasurePreserving.ae (hB 0 0)] with z h1 h2
    change S 0 z.1 = z.1 at h1
    change B (0+0) z.1 = B 0 (S 0 z.1) * B 0 z.1 at h2
    have e : B 0 z.1 * B 0 z.1 = 1 * B 0 z.1 := by simpa [h1] using h2.symm
    change (S 0 z.1,packAction a (B 0 z.1) z.2) = z
    rw [h1, mul_right_cancel e, map_one]; rfl
  have hFa (g h : Site) : F g ∘ F h =ᵐ[(Q : Measure _)] F (g+h) := by
    filter_upwards [hπ.quasiMeasurePreserving.ae (hadd g h),hπ.quasiMeasurePreserving.ae (hB g h)] with z h1 h2
    change S g (S h z.1) = S (g+h) z.1 at h1
    change B (g+h) z.1 = B g (S h z.1) * B h z.1 at h2
    change (S g (S h z.1),packAction a (B g (S h z.1)) (packAction a (B h z.1) z.2)) =
      (S (g+h) z.1, packAction a (B (g+h) z.1) z.2)
    rw [h1, h2, map_mul]; rfl
  obtain ⟨C⟩ := nonempty_core F (Q : Measure _) _ hp
    ((hπ.quasiMeasurePreserving.ae hH).and (hn.and (hπ.quasiMeasurePreserving.ae (ae_all_iff.2 hpos)))) hF0 hFa
  exact ⟨⟨Q,hm,hp,C⟩⟩

end
end Erdos101.PackModel
