import Submission.Scratch.StageSource25
import Submission.Scratch.GatedResult20

/-! # The author's actual f1038 finite producer, consumed on its literal f854 row
No selector, `AtGate`, empirical-read, fit, cap, `rows` or `detect` hypothesis. -/
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
namespace Erdos101.GatedStage20
open Ordinary29 (Plane OrdinaryModel)
open E101WindowSignal1 (Windows)
open E101MacroReroot1 (Window)
open E101OrdinaryMacro1 (IsRowLimit)
open PairAperture.Ordinary (Lane)
open StageScreen20 (B Data forgetBox)
open StageNative20 (A energy test)
open StageSource25 (stage)
open FiniteWindow25 (D D_nonneg GateStrip selected)
set_option synthInstance.maxSize 4096
set_option maxRecDepth 12000
private instance : Nonempty B := ⟨⟨0,by norm_num,by norm_num⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
  [AddAction Plane Ω] {P : ProbabilityMeasure Ω} {O : OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω)}
  {R : ℕ → ℝ} {a ρ : ℝ}

section Agreement
variable {T : Fin 4 → Type*} [∀ j, MeasurableSpace (T j)] [∀ j, TopologicalSpace (T j)]
  [∀ j, BorelSpace (T j)] [∀ j, CompactSpace (T j)] [∀ j, MetrizableSpace (T j)] [∀ j, Nonempty (T j)]
  {m : ∀ j, C(T j,ℝ)} (L : ∀ j, Lane O j (m j)) {J : Type*} [Countable J] (q : Ω → ℕ → J → ℝ)
  (V : Windows O.layout R) (b : ℝ) (hr : ∀ n, 0 < R n) (ha : 0 < a) (hρ : 0 < ρ)
  (hcut : 4*a*(2*|O.M|) ≤ 1) (hstrip : GateStrip O V a ρ) (hq : ∀ i j, Measurable fun x ↦ q x i j)

/-- The producer, not a user hypothesis, fixes the selector and all its projections. -/
theorem agreement (C : ℕ) (δ : ℕ → ℝ) :
    GatedResult20.AtGate L (stage L q V b hr ha hρ hcut hstrip hq) (selected O q V ha hρ hq C) hr δ :=
  ⟨rfl, fun _ _ ↦ ⟨rfl,rfl⟩⟩
end Agreement

section Native
variable {lo hi : Fin 4 → ℝ} [∀ j, Nonempty (Icc (lo j) (hi j))] {k : ℕ}
  (L : ∀ j, Lane O j (StageRows20.laneSlope (lo j) (hi j) k)) (g : Ω → ℕ → StageRows20.Coord k)

/-- Last coordinate is the physical intercept before scaling by the stage radius. -/
abbrev registers (U : Ordinary29.Layout Ω) (g : Ω → ℕ → StageRows20.Coord k) (x : Ω) (i : ℕ) : Fin (k+1) → ℝ :=
  Fin.snoc (g x i) (U.b x i)

variable (V : Windows O.layout R) (b : ℝ) (hr : ∀ n, 0 < R n) (ha : 0 < a) (hρ : 0 < ρ)
  (hcut : 4*a*(2*|O.M|) ≤ 1) (hstrip : GateStrip O V a ρ) (hq : ∀ i j, Measurable fun x ↦ registers O.layout g x i j)
  {W : Window} {C : ℕ} {δ : ℕ → ℝ} {φ : ℕ → ℕ}
  {μ : ProbabilityMeasure (StablePair20.Root W Ω (GateScreen25.Screen (A lo hi k) (D O a ρ C) C) (D O a ρ C))}

/-- `C,δ,φ,μ,row` are unchanged. Both `raw` and the final `hfits` are read from
this `stage`; the proof below calls the native terminal directly. -/
theorem certified (hsmall : ∀ᵐ x ∂(P : Measure Ω), Tendsto (fun n ↦ ((V.bad n x).card : ℝ) / R n) atTop (𝓝 0))
    (row : letI : Nonempty (StablePair20.Vel (D O a ρ C)) := ⟨E101RosterSelect1.zeroMark ℕ (D_nonneg O ha hρ C) 0⟩
           IsRowLimit O W ((stage L (registers O.layout g) V b hr ha hρ hcut hstrip hq).source C δ) R φ μ)
    (htop : Tendsto R atTop atTop) (hin : W.domain ⊆ FrozenPair.diamond O.M) (hb : volume (frontier W.domain) = 0)
    (target : ∀ j, FiniteMeasure (A lo hi k j × B))
    (hfull : ∀ᵐ x ∂(P : Measure Ω), ∀ j, Tendsto (fun n ↦ Data.fullLaw (L:=L) (R:=R) j n x) atTop (𝓝 (target j)))
    (ν : ∀ j, FiniteMeasure (A lo hi k j)) (ht : ∀ j, (target j).toMeasure.map (forgetBox j) =
      (ν j).toMeasure.prod (volume.restrict (Icc (-1:ℝ) 1)))
    (hg : ∀ x i, i ∈ O.layout.line x → StageRows20.actualPlug O L x i = g x i) :
    letI : Nonempty (StablePair20.Vel (D O a ρ C)) := ⟨E101RosterSelect1.zeroMark ℕ (D_nonneg O ha hρ C) 0⟩
    StageResult20.Certified (L:=L) μ ν energy test := by
  let p := stage L (registers O.layout g) V b hr ha hρ hcut hstrip hq
  let : Nonempty (StablePair20.Vel (D O a ρ C)) := ⟨E101RosterSelect1.zeroMark ℕ (p.nonneg C) 0⟩
  have e := agreement L (registers O.layout g) V b hr ha hρ hcut hstrip hq C δ
  have raw : StageResult20.Raw (R:=R) L (p.source C δ) V.keep := e.raw hsmall
  exact Erdos101.StageNative20.certified_of_fits L raw row htop hin hb target hfull ν ht hg V.sub_slab e.hfits
end Native
end Erdos101.GatedStage20
