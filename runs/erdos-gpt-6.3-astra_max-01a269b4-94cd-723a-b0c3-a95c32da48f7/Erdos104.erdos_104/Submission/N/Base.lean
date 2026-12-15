import Submission.G.Mix

/-! A second look at the magnified arrangement. The extra coordinate may
now vary continuously along each of the old rows. -/
noncomputable section
namespace Erdos104.N
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι κ : Type} [Fintype ι] [Fintype κ]

structure Film (z : Lens Y C F) (κ : Type) [Fintype κ] where
  val : Line z → Vec κ
  seen : Observed val
  bd : ∃ A : ℝ, 0 < A ∧ ∀ l, ‖val l‖ ≤ A
  ev : Vec κ → Pt → ℝ
  ct : Continuous (Function.uncurry ev)

abbrev Film.out (Q : Film z κ) (l : Line z) (x : ℝ) := Q.ev (Q.val l) (l.point x)

structure Shows (Q : Film z κ) (w : Crop z) (f : Pay) : Prop where
  ok : Scalar w.pulse f
  eval : ∀ {l : Line z} {p : ℕ → Pair}, Probe l p → (∀ᶠ i in z.U, p i ∈ w.pulse.A i) →
    ∀ {q : Pt}, Tendsto (fun i => (z.atI i).x (p i)) z.U (𝓝 q) →
    Tendsto (fun i => f i (p i)) z.U (𝓝 (Q.ev (Q.val l) q))

abbrev Sample (ι κ : Type) := Vec ι × ℝ × Vec κ
abbrev data (h : Lab Y ι) (Q : Film z κ) (l : Line z) : Sample ι κ := (h.val l,l.b,Q.val l)
def Spot (h : Lab Y ι) (Q : Film z κ) (b : Sample ι κ) :=
  ∀ δ : ℝ, 0 < δ → Thick fun l => l.Active ∧ dist (data h Q l) b < δ

def Visit (h : Lab Y ι) (Q : Film z κ) (x : Vec ι) (p : Pt) (u : ℝ) : Prop :=
  ∃ y, Spot h Q (x,p.2-x h.m*p.1,y) ∧ u = Q.ev y p

abbrev Track (h : Lab Y ι) (Q : Film z κ) :=
  {q : Vec ι × Pt × ℝ | Visit h Q q.1 q.2.1 q.2.2}

abbrev coreCost (w : Crop z) (D : Pay) (l : Line z) :=
  Bd z.time (fun i => (∑ p ∈ row (w.pulse.s i).P (l.seq i), D i p) / (k i:ℝ))

abbrev frameSum (l : Line z) (x r : ℝ) (f : Pay) (i : ℕ) :=
  (∑ p ∈ row (z.atI i).P (l.seq i), tent x r ((z.atI i).X p) * f i p) / (k i:ℝ)

abbrev sample (l t : Line z) (f : Pay) := limU z.time fun i => f i (l.pair t i)

abbrev inside (l : Line z) (x r : ℝ) :=
  ∀ X : ℝ, |X-x| ≤ r → ‖l.point X‖ < radius a

abbrev zero (ι : Type) := fun _ : ι => (0:ℝ)

abbrev masked (Y : Pulse a τ) (f : Pay) : Pay := fun i p => Y.z i p * f i p
abbrev est (h : Lab Y ι) (b : ι → Pay) : Pay := fun i p => h.vec i p ⬝ᵥ predVec b i p
abbrev estimate (g : Chart ι) (b : ι → Pay) (j : ι) : Pay := fun i p => prod (predMat g i p) (predVec b i p) j

structure Budgeted (h : Lab Y ι) (g : Chart ι) (f : Pay) (b d : ι → Pay) (D : Pay) : Prop where
  budget : Budget Y.s D
  fix : Tiny Y.s D (masked Y (f-est h b))
  pr : ∀ j, Quiet Y.s D (partner Y (h.h j) f - d j)
  coord : ∀ j, Tiny Y.s D (masked Y (d j - estimate g b j))

/-- Tents of compatible chords. -/
abbrev contact (l : Line z) (x r : ℝ) (q : Line z → ℝ) (u : ℝ) := Z.Sum (Z.cone l x r q) (l.θ x r * u)

def Accounts (h : Lab Y ι) (Q : Film z κ) (l : Line z) (x r : ℝ) (b : Vec ι) :=
    contact l x r (fun t => Q.out l (l.inter t)) (h.val l ⬝ᵥ b) ∧
    ∀ j, Z.Sum (Z.cone l x r fun t => if t.Active then
      h.val t j * (Q.out t (l.inter t) - h.val t ⬝ᵥ b) else 0) 0

end Erdos104.N
