import Submission.HilbertDoubling

/-! # Physical point and ray data consumed by the weighted charge
These assertions involve only the intrinsic physical coordinates, no classification or cuts. -/
namespace Erdos1083.CloudCharge
open MvPolynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K] {d : ℕ} {τ : Type*}
local notation "F" => Fin d
local notation "S" => MvPolynomial (Fin d ⊕ Fin d) K
local notation "μ" => algebraMap k K

/-- Hereditary point rank in any presentation vanishing on the original marked points. -/
def PointReg (E : Finset τ) (a b : τ → F → k) (s mult : ℕ) : Prop :=
  ∀ U ⊆ E, ∀ (A : Type) [CommRing A] [Algebra K A] (φ : S →ₐ[K] A),
    (∀ z ∈ U, RingHom.ker φ ≤ RingHom.ker (aeval (R := K) (μ ∘ Sum.elim (b z) (a z)))) →
      U.card ≤ mult * Hilbert.imageHilbert φ s

/-- Hereditary rank with the full ray toll; the two marked directions may be rescaled
simultaneously and the rank lower need not separate repeated labels at unit cost. -/
def RayReg (E : Finset τ) (u : τ → F ⊕ F → k) (s D mult : ℕ) : Prop :=
  ∀ U ⊆ E, ∀ (A : Type) [CommRing A] [Algebra K A] (φ : S →ₐ[K] A),
    (∀ z ∈ U, ∀ t : K, RingHom.ker φ ≤ RingHom.ker (aeval (R := K) (t • (μ ∘ u z)))) →
      U.card * D ≤ mult * Hilbert.imageHilbert φ s

/-- Split-null difference. `a` and `a'` are sources, `b` and `b'` are targets. -/
def EqDist (a b a' b' : F → k) : Prop := (∑ i, (a i - a' i)^2) = ∑ i, (b i - b' i)^2

/-- One constant-field null clique suffices to trigger the point cap. -/
def PointClip (E : Finset τ) (a b : τ → F → k) (D mult : ℕ) : Prop :=
  ∀ U ⊆ E, (∀ z ∈ U, ∀ z' ∈ U, EqDist (a z) (b z) (a z') (b z')) →
    U.card ≤ mult * D^(d-1)

/-- Include every pair of independently scaled rays (and scale zero). -/
def RayClip (E : Finset τ) (u : τ → F ⊕ F → k) (D mult : ℕ) : Prop :=
  ∀ U ⊆ E, (∀ z ∈ U, ∀ z' ∈ U, ∀ t t' : k,
    EqDist (t • (u z ∘ Sum.inr)) (t • (u z ∘ Sum.inl))
      (t' • (u z' ∘ Sum.inr)) (t' • (u z' ∘ Sum.inl))) →
    U.card * D ≤ mult * D^(d-1)

end Erdos1083.CloudCharge
