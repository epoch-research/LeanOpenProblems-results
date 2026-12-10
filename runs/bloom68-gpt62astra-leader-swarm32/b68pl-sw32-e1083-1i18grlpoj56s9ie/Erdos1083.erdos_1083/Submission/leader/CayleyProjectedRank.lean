import Submission.CayleyClassification
import Submission.PhysicalProjectionBound

/-! # Projected point rank and angular wall occupancy in a signed generic frame

The same canonical field is used for both estimates and for every finite bag.  In
particular one may change the target sign on the full point cloud and keep both
directions unchanged on the angular samples. The cost depends only on the ambient
dimension and the coefficient in the physical tests' degree bound.
-/
namespace Erdos1083.CayleyRank
open MvPolynomial CloudCharge

/-- Complex frame field in dimension `d`. -/
abbrev K (d : ℕ) := CanonicalFrameField.F ℂ (CayleyCenter.Edge d)

/-- The signed Cayley matrix of the fixed generic parameters. -/
noncomputable abbrev matrix {d : ℕ} (t : Fin d) (sgn : K d) : Matrix (Fin d) (Fin d) (K d) :=
  MixedFrameField.signedCayley t sgn (CanonicalFrameField.u ℂ _)

variable {d : ℕ} {τ : Type*}

/-- Hereditary translated rank. Targets `b` are supplied before the signed
projection; this theorem itself performs no additional flip. -/
theorem point (hd : 2 ≤ d) (t : Fin d) (sgn : K d) (hsign : sgn = 1 ∨ sgn = -1)
    (E : Finset τ) (a b : τ → Fin d → ℂ) {q s m D b₀ : ℕ}
    (hD : 0 < D) (hs : s ≤ q*D) (hmass : E.card ≤ b₀*D^d)
    (hreg : PointReg (K:=K d) E a b s m) (hclip : PointClip E a b D m) :
    E.card ≤ cost d q * max m b₀ * Hilbert.imageHilbert
      (BaseSupport.cloud fun i : E => FrameCloud.proj (matrix t sgn) (a i) (b i)) D :=
  point_of_classifies (CanonicalFrameField.ds ℂ _) (CanonicalFrameField.joint_kernel ℂ _) (matrix t sgn)
    E a b hD hs hmass (fun c => CayleyClassification.canonical hd t sgn hsign c D) hreg hclip

/-- A nonzero tested polynomial wall contains at most this many projected ray
marks. The tags are retained and their directions need not be distinct. -/
theorem rays (hd : 2 ≤ d) (t : Fin d) (sgn : K d) (hsign : sgn = 1 ∨ sgn = -1)
    (E : Finset τ) (u : τ → Fin d ⊕ Fin d → ℂ) (g : τ → Fin d → K d) {q s m D : ℕ}
    (hD : 0 < D) (hs : s ≤ q*D) (hreg : RayReg (K:=K d) E u s D m) (hclip : RayClip E u D m)
    (hdir : ∀ i ∈ E, ∃ r : K d, FrameCloud.proj (matrix t sgn) (u i ∘ Sum.inr) (u i ∘ Sum.inl) = r • g i)
    (f : MvPolynomial (Fin d) (K d)) (hf : f ≠ 0) (hdeg : f.totalDegree ≤ D)
    (hw : ∀ i ∈ E, FrameCloud.onRay (g i) f = 0) : E.card ≤ cost d q * m * D^(d-1) :=
  rays_of_classifies (CanonicalFrameField.ds ℂ _) (CanonicalFrameField.joint_kernel ℂ _) (matrix t sgn)
    (by omega) E u g hD hs (fun c => CayleyClassification.canonical hd t sgn hsign c D) hreg hclip
      hdir f hf hdeg hw

end Erdos1083.CayleyRank
