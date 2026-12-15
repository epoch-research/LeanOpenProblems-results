import Submission.J.Rigid

/-! Magnified, genuinely curved contacts and their first infinitesimal motion. -/
noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z}

/-- Sixteen samples suffice, including for the auxiliary vertical sector. -/
abbrev Node := Fin 16
abbrev Code := Vec Node
abbrev node (i : Node) : ℝ := i.val
abbrev ev (u : Code) (x : ℝ) := (Lagrange.interpolate Finset.univ node u).eval x

def Poly (f : ℝ → ℝ) := ∃ p : Polynomial ℝ, p.natDegree ≤ 15 ∧ ∀ x, f x = p.eval x

structure Touch (l : Line z) where
  e : ℕ → Edge
  mem : ∀ᶠ i in z.U, e i ∈ (z.atI i).E
  loc : Bd z.time (fun i => (z.atI i).pt (e i))
  along : ∀ᶠ i in z.U, v (e i) l.role = l.seq i

abbrev Touch.pt (t : Touch l) := limU z.time fun i => (z.atI i).pt (t.e i)
abbrev Touch.X (t : Touch l) := t.pt.1
abbrev touch {t : Trio z} (ha : Along t l) : Touch l := ⟨t.e,t.mem,t.loc,ha⟩
abbrev branch (t : Trio z) (j : R) : Touch (t.lines j) :=
  ⟨t.e,t.mem,t.loc,by rw [t.role]; exact t.matchV.mono fun i hi => hi j⟩

abbrev Dots := ℕ → Edge → Pt

def Correct (z : Lens Y C F) (p : Dots) :=
  ∀ e : ℕ → Edge, (∀ᶠ i in z.U, e i ∈ (z.atI i).E) →
    ∀ u : Pt, Tendsto (fun i => (z.atI i).pt (e i)) z.U (𝓝 u) → Tendsto (fun i => p i (e i)) z.U (𝓝 u)

abbrev coeff (b c d : ℕ → ℝ) (p : Dots) (t : Touch l) (i : ℕ) :=
  b i + c i * (p i (t.e i)).1 + d i * (p i (t.e i)).2

def Spec (s : ℝ) (T : Tune) (k : ℝ) (j : R) (m b : ℝ) (u : Code) :=
  den s m ≠ 0 → ∀ x r : ℝ, ev u (x+r) - 2*ev u x + ev u (x-r) =
    k * centralDiff s T j m (x,m*x+b) r

def Develop (l : Line z) (p : Dots) (ρ : ℕ → ℝ) (T : Tune) :=
  ∀ (b c d σ : ℕ → ℝ) (k : ℝ), Tendsto c z.U (𝓝 (-l.m)) → Tendsto d z.U (𝓝 1) →
    (∀ i, 0 < σ i) → Tendsto (fun i => ρ i / σ i) z.U (𝓝 k) →
    ∀ (w : Node → Touch l), Function.Injective (fun j => (w j).X) →
      (∀ j, Bd z.time (fun i => coeff b c d p (w j) i / σ i)) →
      ∃ u : Code, Spec a.s T k l.role l.m l.b u ∧
        ∀ t : Touch l, Tendsto (fun i => coeff b c d p t i / σ i) z.U (𝓝 (ev u t.X))

structure Source (h : Lab Y ι) (z : Lens Y C F) where
  p : Dots
  ρ : ℕ → ℝ
  T : Tune
  pos : ∀ i, 0 < ρ i
  tiny : Tendsto ρ z.U (𝓝 0)
  correct : Correct z p
  allowed : Allowed a.s h.m (loci h) T
  closed : ∀ j m, den a.s m ≠ 0 → ∀ x r : ℝ,
    ∀ b : ℝ, ContinuousAt (fun q : ℝ × ℝ => centralDiff a.s T j q.1 (x,q.1*x+q.2) r) (m,b)
  good : ∀ l : Line z, central l → Develop l p ρ T

/-- The velocity remaining after a change of projection. -/
abbrev residual (s : Seed h z) (p : Dots) (A : Params ι) (i : ℕ) (v : V) (e : Edge) :=
  let u := s.val i v
  (p i e).2 - u.1 h.m * (p i e).1 - u.2 - affine h.m A u.1 u.2 (p i e)

abbrev width (a : Frame) := 10*(a.K+1)^4
abbrev ok (s : Seed h z) (p : Dots) (A : Params ι) (i : ℕ) (v : V) (δ : ℝ) :=
  ∀ e ∈ boundedEdges z (width a) i, M.v e v.1 = v → |residual s p A i v e| ≤ δ

def CheapOn (s : Seed h z) (p : Dots) (i : ℕ) (A : Params ι) (δ α : ℝ) :=
  ((center z i).filter (fun v => ¬ ok s p A i v δ) |>.card : ℝ) ≤ α * (k i : ℝ)

end Erdos104.U
