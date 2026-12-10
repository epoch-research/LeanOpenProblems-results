import Submission.Scratch.GateScreen25
import Submission.Scratch.StageNative20

/-! # Native certification of the total f854 source with the f985 callback

Only the callback projections at `C,n,δ n` are identified. Neither empirical
reads, `Fits`, a count cap nor any limiting score is a compatibility hypothesis.
The failed part of the total source is never subjected to a true-slab cap.
-/
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal
namespace Erdos101.GatedResult20
open Ordinary29 (Plane OrdinaryModel)
open PairAperture.Ordinary (Lane)
open E101WindowSignal1 (FiniteSource Windows)
open E101RosterSelect1 (Fits)
open StageScreen20 (success unary kept payload B Data forgetBox)
open StageResult20 (Raw Certified)
open GateScreen25 (Screen onGate)
set_option synthInstance.maxSize 4096
set_option maxRecDepth 12000

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
  [AddAction Plane Ω] {P : ProbabilityMeasure Ω} {O : OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω)}
  {R D : ℕ → ℝ} {V : Windows O.layout R} {a : ℝ} {cert : ℕ → Ω → Finset ℕ → Prop}
  {C : ℕ} {δ : ℕ → ℝ} {good : ℕ → Set Ω}

section Gate
variable {A : Fin 4 → Type*} [∀ j, MeasurableSpace (A j)] [∀ j, TopologicalSpace (A j)]
  [∀ j, BorelSpace (A j)] [∀ j, CompactSpace (A j)] [∀ j, MetrizableSpace (A j)] [∀ j, Nonempty (A j)]
  {m : ∀ j, C(A j,ℝ)} (L : ∀ j, Lane O j (m j))
  (p : FiniteSource V a D (fun c ↦ Screen A (D c) c) cert)
  {J : Type*} {q : Ω → ℕ → J → ℝ}
  (s : ∀ n, OrdinaryGate25.Selection O.layout (V.keep n) q (fun _ ↦ R n) (D C) (good n))
  (hr : ∀ n, 0 < R n)

/-- Discharged by `⟨rfl, fun _ _ ↦ ⟨rfl,rfl⟩⟩` for a literal f985 producer.
No equality of probability laws or a.e. equivalence of marks is being assumed. -/
structure AtGate (δ : ℕ → ℝ) : Prop where
  flag : p.success C = success
  fields : ∀ n (y : V.gate C n (δ n)),
    (p.onGate C n (δ n)).h y = (onGate L V (s n) (hr n) (p.nonneg C)).h y ∧
    (p.onGate C n (δ n)).w y = (onGate L V (s n) (hr n) (p.nonneg C)).w y

variable {L p s hr} (e : AtGate L p s hr δ)

include e in
/-- On this very sample, use the full-count conjunct of `success_spec`, then
transport *both* stage observations to the callback on `⟨x, hg⟩`. -/
theorem AtGate.atSource (n : ℕ) (x : Ω) (hx : ((p.source C δ n).h x).1 = true) :
    ((O.layout.slab x (R n)).card : ℝ) ≤ ((C : ℝ≥0) : ℝ) * R n ∧
    (∀ j, unary j ((p.source C δ n).h x) = SitePalm.pointLaw (kept (O:=O) (R n) x (V.keep n x) j)
      (PairCross.lineWeight (R n)) (payload L (R n) x ((p.source C δ n).w x) j)) ∧
    Fits (V.keep n) (OrdinaryRows25.row O.layout (V.keep n) q (fun _ ↦ R n))
      (fun _ ↦ R n) x ((p.source C δ n).w x) := by
  have hx' : (p.source C δ n).h x ∈ p.success C := e.flag ▸ hx
  have hg := (p.success_spec hx').1
  let y : V.gate C n (δ n) := ⟨x,hg⟩
  obtain ⟨hh, hw, _⟩ := p.on_gate (δ:=δ) hg
  have h := hh.trans (e.fields n y).1
  have w := hw.trans (e.fields n y).2
  have hy : (onGate L V (s n) (hr n) (p.nonneg C)).h y ∈ success := h ▸ hx
  refine ⟨?_, ?_, ?_⟩
  · simpa only [NNReal.coe_natCast] using hg.2.1
  · rw [h, w]; exact GateScreen25.onGate_reads L V (s n) (hr n) (p.nonneg C) y hy
  · rw [w]; exact GateScreen25.onGate_fits L V (s n) (hr n) (p.nonneg C) y hy

include e in
/-- Stage-by-stage `Raw` BEFORE the row subsequence, for the total f854 source. -/
theorem AtGate.raw (hsmall : ∀ᵐ x ∂(P : Measure Ω),
    Tendsto (fun n ↦ ((V.bad n x).card : ℝ) / R n) atTop (𝓝 0)) :
    Raw (R:=R) L (p.source C δ) V.keep where
  hr := hr
  hm := V.measurable_keep
  cap n := .of_forall fun x hx ↦ (e.atSource n x hx).1
  lost := Raw.gated (S:=p.source C δ) (O:=O) (keep:=V.keep) hr hsmall
  reads n := .of_forall fun x hx ↦ (e.atSource n x hx).2.1

include e in
theorem AtGate.hfits : ∀ n, ∀ᵐ x ∂(P : Measure Ω), ((p.source C δ n).h x).1 = true →
    Fits (V.keep n) (OrdinaryRows25.row O.layout (V.keep n) q (fun _ ↦ R n))
      (fun _ ↦ R n) x ((p.source C δ n).w x) :=
  fun n ↦ .of_forall fun x hx ↦ (e.atSource n x hx).2.2
end Gate

section Native
open E101MacroReroot1 (Window)
open E101OrdinaryMacro1 (IsRowLimit)
open StageNative20 (A energy test)
private instance : Nonempty B := ⟨⟨0, by norm_num, by norm_num⟩⟩
variable {lo hi : Fin 4 → ℝ} [∀ j, Nonempty (Icc (lo j) (hi j))] {k : ℕ}
  (L : ∀ j, Lane O j (StageRows20.laneSlope (lo j) (hi j) k))
  {g : Ω → ℕ → StageRows20.Coord k}
  (p : FiniteSource V a D (fun c ↦ Screen (A lo hi k) (D c) c) cert)
  {s : ∀ n, OrdinaryGate25.Selection O.layout (V.keep n) (fun x i ↦ Fin.snoc (g x i) (O.layout.b x i))
    (fun _ ↦ R n) (D C) (good n)} {hr : ∀ n, 0 < R n}
  {W : Window} {φ : ℕ → ℕ} {μ : ProbabilityMeasure (StablePair20.Root W Ω (Screen (A lo hi k) (D C) C) (D C))}

/-- No new row law, fit, LLN, pair sampler, or success event. The register in
`q` is *raw* `b`, whereas the screen payload contains the clipped `b/R n`. -/
theorem certified (e : AtGate L p s hr δ)
    (hsmall : ∀ᵐ x ∂(P : Measure Ω), Tendsto (fun n ↦ ((V.bad n x).card : ℝ) / R n) atTop (𝓝 0))
    (row : letI : Nonempty (StablePair20.Vel (D C)) := ⟨E101RosterSelect1.zeroMark ℕ (p.nonneg C) 0⟩
           IsRowLimit O W (p.source C δ) R φ μ) (htop : Tendsto R atTop atTop)
    (hin : W.domain ⊆ FrozenPair.diamond O.M) (hb : volume (frontier W.domain) = 0)
    (target : ∀ j, FiniteMeasure (A lo hi k j × B))
    (hfull : ∀ᵐ x ∂(P : Measure Ω), ∀ j,
      Tendsto (fun n ↦ Data.fullLaw (L:=L) (R:=R) j n x) atTop (𝓝 (target j)))
    (ν : ∀ j, FiniteMeasure (A lo hi k j)) (ht : ∀ j, (target j).toMeasure.map (forgetBox j) =
      (ν j).toMeasure.prod (volume.restrict (Icc (-1:ℝ) 1)))
    (hg : ∀ x i, i ∈ O.layout.line x → StageRows20.actualPlug O L x i = g x i) :
    letI : Nonempty (StablePair20.Vel (D C)) := ⟨E101RosterSelect1.zeroMark ℕ (p.nonneg C) 0⟩
    Certified (L:=L) μ ν energy test := by
  let : Nonempty (StablePair20.Vel (D C)) := ⟨E101RosterSelect1.zeroMark ℕ (p.nonneg C) 0⟩
  have raw := e.raw hsmall
  exact Erdos101.StageNative20.certified_of_fits L raw row htop hin hb target hfull ν ht hg V.sub_slab e.hfits
end Native
end Erdos101.GatedResult20
