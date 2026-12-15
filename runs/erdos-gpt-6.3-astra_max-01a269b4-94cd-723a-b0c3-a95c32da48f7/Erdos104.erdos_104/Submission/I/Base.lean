import Submission.N.Match

noncomputable section
namespace Erdos104.I
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {w : Crop z} {h : Lab Y ι}

abbrev TrioV (ι : Type) := R → Vec ι
abbrev triple {X : Type} (p : R → X) : Triple X := (p 0,p 1,p 2)
abbrev unpack {X : Type} (p : Triple X) : R → X := fun i => if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
abbrev tuple {X : Type} (g : V → X) (e : Edge) : R → X := fun j => g (v e j)

def agrees {X : Type} [MetricSpace X] (S : System) (q : Edge → R → X) (ε : ℝ) :=
  ∀ e ∈ S, ∀ f ∈ S, ∀ j, v e j = v f j → dist (q e j) (q f j) ≤ ε

abbrev labelsAt (h : Lab Y ι) (K : Set (TrioV ι)) (i : ℕ) :=
  (Y.E i).filter fun e => h.tag i e ∈ K

def mass (h : Lab Y ι) (K : Set (TrioV ι)) (δ : ℝ) :=
  ∀ᶠ i in Y.U, δ * Y.size i ^ 2 ≤ (labelsAt h K i).card

def thin (h : Lab Y ι) (S : Set (TrioV ι)) :=
  ∀ δ : ℝ, 0 < δ → ∃ U : Set (TrioV ι), IsOpen U ∧ S ⊆ U ∧ ¬mass h U δ

def loci (h : Lab Y ι) : Set (TrioV ι) :=
  {x | ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ mass h (Metric.ball x ε) δ}

abbrev cost (h : Lab Y ι) : Fee := fun i e => min 1 (Metric.infDist (h.tag i e) (loci h))

def tied (h : Lab Y ι) : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ i in Y.U, agrees (Y.E i) (h.tag i) δ

def Col (m : ι) (x : TrioV ι) : Prop := ∀ k : ι,
  L.rel (fun j => x j m) (fun j => x j k) = 0

def Ruled (m : ι) (S : Set (TrioV ι)) :=
  ∀ P : Vec ι → ℝ, AnalyticOnNhd ℝ P Set.univ → (∀ x ∈ S, ∀ j, P (x j) = 0) →
    ∀ x ∈ S, ∀ t : ℝ, P (x 0 + t • (x 1 - x 0)) = 0

def Fast (z : Lens Y C F) (P : ℕ → ℝ → Prop) :=
  ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) → ∀ᶠ i in z.U, P i (δ (k i))

abbrev boundedEdges (z : Lens Y C F) (H : ℝ) (i : ℕ) :=
  (z.atI i).E.filter fun e => ‖(z.atI i).pt e‖ ≤ H

abbrev coreE (z : Lens Y C F) (i : ℕ) :=
  (z.atI i).E.filter fun e => ∀ j, v e j ∈ center z i

end Erdos104.I
