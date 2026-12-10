import Submission.Scratch.StageResult20
import Submission.Scratch.StageRows20
/-! # Raw row solution to the native calibrated all-pair and norm certificates
-/
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Erdos101.StageNative20
open StageScreen20 StageResult20 PairAperture.Ordinary StablePair20 SitePalm
open E101RosterSelect1 (Mark Fits)
open E101MacroReroot1 (Window Source)
open E101OrdinaryMacro1 (IsRowLimit)
set_option synthInstance.maxSize 4096
set_option maxRecDepth 12000
variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
  [AddAction Plane Ω] {P : ProbabilityMeasure Ω} {O : Ordinary29.OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω)}
  {lo hi : Fin 4 → ℝ} [∀ j, Nonempty (Icc (lo j) (hi j))] {k : ℕ} {D : ℝ} [Nonempty (Vel D)]
  {cap : ℝ≥0} {R : ℕ → ℝ} {W : Window}
abbrev A (lo hi : Fin 4 → ℝ) (k : ℕ) (j : Fin 4) := StageRows20.Tag (lo j) (hi j) k
private instance bandInhabited : Nonempty B := ⟨⟨0,by norm_num,by norm_num⟩⟩
variable (L : ∀ j, Lane O j (StageRows20.laneSlope (lo j) (hi j) k))
  {keep : ℕ → Ω → Finset ℕ} {S : ℕ → Source Ω (H (A lo hi k) (Vel D) cap) (Mark ℕ D)}
  (q : Raw (R:=R) L S keep)
  {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Root W Ω (H (A lo hi k) (Vel D) cap) D)}
abbrev energy := FrozenIdent.scoreNorm (StageRows20.velU lo hi k D) (StageRows20.velV lo hi k D)
abbrev test := FrozenIdent.scoreDot (StageRows20.velU lo hi k D) (StageRows20.velV lo hi k D)
  (StageRows20.modelU lo hi k D) (StageRows20.modelV lo hi k D)
omit [∀ j, Nonempty (Icc (lo j) (hi j))] [Nonempty (Vel D)] in
theorem scores_iff (n : ℕ) (x : Ω) : q.sourceScores energy test n x ↔
    StageRows20.ScoresAt O L x (keep n x) (R n) ((S n).w x) := Iff.rfl
omit [∀ j, Nonempty (Icc (lo j) (hi j))] [Nonempty (Vel D)] in
theorem scores {g : Ω → ℕ → StageRows20.Coord k}
    (hg : ∀ x i, i ∈ O.layout.line x → StageRows20.actualPlug O L x i = g x i)
    (hs : ∀ n x, keep n x ⊆ O.layout.slab x (R n))
    (hf : ∀ n, ∀ᵐ x ∂(P : Measure Ω), ((S n).h x).1 = true →
      Fits (keep n) (OrdinaryRows25.row O.layout (keep n) (fun y i ↦ Fin.snoc (g y i) (O.layout.b y i)) (fun _ ↦ R n))
        (fun _ ↦ R n) x ((S n).w x)) :
    ∀ n, ∀ᵐ x ∂(P : Measure Ω), ((S n).h x).1 = true → q.sourceScores energy test n x := by
  intro n; filter_upwards [hf n] with x h hh
  apply (scores_iff L q n x).mpr
  apply StageRows20.scores_of_fit O L (h hh) (q.hr n) (hs n x)
    (LinearMap.funLeft ℝ ℝ Fin.castSucc) (LinearMap.proj (Fin.last k))
  · intro i hi
    rw [hg _ _ (((Ordinary29.Layout.mem_slab _).mp (hs _ _ hi)).1)]
    ext j; exact Fin.snoc_castSucc (α:=fun _ ↦ ℝ) (O.layout.b x i) (g x i) j
  · intro i _; exact Fin.snoc_last (α:=fun _ ↦ ℝ) (O.layout.b x i) (g x i)
include q in
theorem certified_of_fits (row : IsRowLimit O W S R φ μ) (htop : Tendsto R atTop atTop)
    (hin : W.domain ⊆ FrozenPair.diamond O.M) (hb : volume (frontier W.domain) = 0)
    (target : ∀ j, FiniteMeasure (A lo hi k j × B))
    (hfull : ∀ᵐ x ∂(P : Measure Ω), ∀ j, Tendsto (fun n ↦ Data.fullLaw (L:=L) (R:=R) j n x) atTop (𝓝 (target j)))
    (ν : ∀ j, FiniteMeasure (A lo hi k j)) (ht : ∀ j, (target j).toMeasure.map (forgetBox j) =
      (ν j).toMeasure.prod (volume.restrict (Icc (-1:ℝ) 1)))
    {g : Ω → ℕ → StageRows20.Coord k} (hg : ∀ x i, i ∈ O.layout.line x → StageRows20.actualPlug O L x i = g x i)
    (hs : ∀ n x, keep n x ⊆ O.layout.slab x (R n))
    (hf : ∀ n, ∀ᵐ x ∂(P : Measure Ω), ((S n).h x).1 = true →
      Fits (keep n) (OrdinaryRows25.row O.layout (keep n) (fun y i ↦ Fin.snoc (g y i) (O.layout.b y i)) (fun _ ↦ R n))
        (fun _ ↦ R n) x ((S n).w x)) : Certified (L:=L) μ ν energy test :=
  ofRow q row htop hin hb target hfull ν ht energy test (scores L q hg hs hf)
end Erdos101.StageNative20
