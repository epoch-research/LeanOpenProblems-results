import Submission.H.Flat

/-! Restriction to the central part of a magnified picture. -/
noncomputable section
namespace Erdos104.P
open Erdos104 D A M W T Z H Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System}

def box (a : Frame) : Set Pt :=
  {p | (-1 < p.1 ∧ p.1 ≤ 1) ∧ -1 < (a.K+2)*p.1+p.2 ∧ (a.K+2)*p.1+p.2 ≤ 1}

abbrev radius (a : Frame) := (a.K+4)⁻¹

abbrev core (w : View a) := cut w.P w.x (box a)
abbrev body (w : View a) := cut w.E w.pt (box a)
abbrev curves (w : View a) := (core w).image Prod.fst

abbrev inner (z : Lens Y C F) (f : Pay) : Pay :=
  fun i p => flag (core (z.atI i)) p * f (parent i) p

abbrev keep (z : Lens Y C F) (i : ℕ) := Y.A (parent i) ∩ core (z.atI i)

structure Crop (z : Lens Y C F) where
  B : Book a
  time : B.t = z.time
  size : ∀ i, B.size i = k i
  eq : ∀ i, (B.p i).b = (z.atI i).page.b
  sub : ∀ i, B.E i = body (z.atI i)
  curves : ∀ i, (B.p i).n.L = P.curves (z.atI i)
  chart : ∀ i, (B.p i).n.x = (z.atI i).page.n.x
  inside : ∀ i, core (z.atI i) ⊆ (B.s i).P ∧ (B.s i).P ⊆ (z.atI i).P
  step : ∀ i, ∀ p ∈ (B.s i).P, (Y.s (parent i)).step p ∈ (B.s i).P →
    (B.s i).step p = (Y.s (parent i)).step p
  count : ∃ L : ℝ, 0 < L ∧ ∀ᶠ i in z.U,
    (∑ p ∈ core (z.atI i), C (parent i) p) ≤ L * (k i:ℝ)^2
  edges : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in z.U, δ * (k i:ℝ)^2 ≤ (B.E i).card

end Erdos104.P
