import Submission.N.Balance

noncomputable section
namespace Erdos104.N
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι κ : Type} [Fintype ι] [Fintype κ] {w : Crop z} {h : Lab Y ι} {D f : Pay}
variable {l : Line z} {x r : ℝ} {Q : Film z κ} {g : Chart ι} {b d : ι → Pay}

def Strong (h : Lab Y ι) (z : Lens Y C F) :=
  ∀ i : R, ∀ u : Vec ι, (∀ j y, j ≠ i → h.Supp z j y → u ⬝ᵥ y = 0) → u = 0

def Counts (h : Lab Y ι) (Q : Film z κ) (N : ℝ) := ∀ {P : Line z → Prop}, Thick P →
    ∃ l : Line z, P l ∧ (l.Active → ∀ x r, 0 < r → inside l x r →
      ∃ u, ‖u‖ ≤ N ∧ Accounts h Q l x r u)

def Bill (h : Lab Y ι) (Q : Film z κ) (v u : Vec ι) (i : R) (m b x r : ℝ) (t : Line z) :=
  if t.Active ∧ t.role ≠ i then
    let X := (t.b-b)/(m-t.m)
    tent x r X * ((v ⬝ᵥ h.val t) * (h.val t ⬝ᵥ u - Q.out t X))
  else 0

abbrev shoot (z : Lens Y C F) (h' : Lab (w.pulse) ι) (i : ℕ) (p : Pair) (f : Pay) :=
  (h'.vec i p,(z.atI i).x p,f i p)

abbrev waste (h : Lab Y ι) (Q : Film z κ) (w : Crop z) (hh : EquippedLab h C) (f : Pay) : Pay :=
  masked w.pulse fun i p => min 1 (Metric.infDist (shoot z (h.pass hh w) i p f) (Track h Q))

abbrev precision (a : Frame) := 10 * giant a * (a.K+1)

def smallTarget (w : Crop z) (F' : ℕ → System) (p : Pt) (ε : ℝ) :=
  Target w.pulse F' ∧ ∀ i, ∀ e ∈ F' i, dist ((z.atI i).pt e) p ≤ ε

end Erdos104.N
