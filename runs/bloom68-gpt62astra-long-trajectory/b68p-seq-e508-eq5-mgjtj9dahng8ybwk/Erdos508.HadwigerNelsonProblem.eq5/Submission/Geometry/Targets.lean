import Submission.Geometry.Hex
import Submission.Geometry.Trace

/-! # Geometric interfaces for junctions -/
namespace Erdos508.Geometry
open Set Filter Topology

/-- Closed discrete pair-rim loci, tested on compact windows. -/
def Cover.PairFinite (C : Cover) := ∀ (a b : Fin 5), a ≠ b → ∀ K : Set ℂ, IsCompact K →
  {x ∈ K | C.PairAt a b x}.Finite

/-- A switched exact triple: both of the names outside the center's list
are incident to the specified point of its unit rim. -/
def Cover.FlipsAt (C : Cover) (x : ℂ) (u : Circle) :=
  (C.L x).card = 3 ∧ (C.L x)ᶜ ⊆ C.L (x+(u:ℂ))

/-- A regular hexagonal word. Its domain in turn space is open. -/
noncomputable def Cover.word (C : Cover) (x : ℂ) (u : Circle) (k : Fin 6) : Mask :=
  C.L (x+(u:ℂ)*(hex k:ℂ))
def Cover.good (C : Cover) (x : ℂ) (u : Circle) := ∀ k, C.RegularAt x ((u:ℂ)*(hex k:ℂ))

def Cover.Occurs (C : Cover) (x : ℂ) (W : Fin 6 → Mask) := ∃ u : Circle, C.good x u ∧ C.word x u = W

/-- Pointwise closed-trace forms of the alternating binary word on a covered rim. -/
structure Cover.BinaryLaw (C : Cover) : Prop where
  flip : ∀ {a b x}, a ≠ b → C.PairAt a b x → ∀ u : Circle,
    a ∈ C.L (x+(u:ℂ)) ↔ b ∈ C.L (x+((u*sixth:Circle):ℂ))
  approx : ∀ {a b x}, a ≠ b → C.PairAt a b x → ∀ u : Circle,
    a ∈ C.L (x+(u:ℂ)) → ∀ (P : Circle → Prop), (∀ᶠ s in residual Circle, P s) →
    ∃ᶠ s : Circle in 𝓝 u, P s ∧ b ∉ C.L (x+(s:ℂ)) ∧ C.Arc x (s:ℂ) a

theorem Cover.PairAt.symm {C : Cover} {a b x} (h : C.PairAt a b x) : C.PairAt b a x :=
  fun v => (h v).symm

/-- On an exact triple the exterior pair covers the rim. -/
def Cover.TripleRims (C : Cover) := ∀ {x : ℂ} {a b : Fin 5}, a ≠ b →
  (C.L x)ᶜ = {a,b} → C.PairAt a b x

end Erdos508.Geometry
