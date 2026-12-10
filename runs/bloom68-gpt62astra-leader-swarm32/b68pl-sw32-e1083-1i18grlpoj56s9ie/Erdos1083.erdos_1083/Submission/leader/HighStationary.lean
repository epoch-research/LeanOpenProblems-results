import Submission.ShiftedExceptionOwnership
import Submission.CloudCharge
import Submission.ShiftedExceptionSamples

/-! # Terminal data of a high-dimensional horizontal component on a projected wall -/

noncomputable section
namespace Erdos1083.HighStationary
open MvPolynomial CloudCharge MixedFrameField ShiftedException ShiftedExceptionOwnership NormField

variable {k E : Type} [Field k] [Field E] [Algebra k E] [IsAlgClosed k] [CharZero k] {d : ℕ}

/-- The maximal null plane and the visible trace at the original prime. -/
theorem classify (hd : 2 ≤ d) (P : Ideal (Pol d E)) [P.IsPrime] (hbig : d ≤ Affine.dim E P)
    (J : Ideal (Pol d k)) (t : Fin d) (sgn : E) (hs : sgn = 1 ∨ sgn = -1)
    (u : CayleyCenter.Edge d → E) (hu : AlgebraicIndependent k u) (c : Fin d → E)
    (f : Pol d E →ₐ[E] Pol d E) (hf : IsShear (signedCayley t sgn u) c f)
    (hP : (J.map (BaseChange.newCoeffs E)).map f = P)
    {G : MvPolynomial (Fin d) E} (hG : G ≠ 0) (hW : MvPolynomial.rename Sum.inl G ∈ P) (D : ℕ) :
    let U := signedCayley t sgn u
    Affine.dim E P = d ∧
    Nonempty (TerminalSampling.LightTrace P (KummerTerminal.weight (Fin d) (Fin d) D) (d-1)) ∧
    ∃ H : WittPivot.Plane k (Fin d), H.Rel (genSource k P U c) (genTarget k P U c) := by
  obtain ⟨hd',⟨H,hH,_⟩,e,_,hi,_⟩ := exception_of_shifted_chart hd P hbig J t sgn hs u hu c f hf hP hG hW
  refine ⟨hd', ⟨{base := fun j => X (.inl (e j)), light := ?_, independent := hi}⟩, H,hH⟩
  intro j; simp [KummerTerminal.weight]

omit [IsAlgClosed k] [CharZero k] in
private theorem chartPoint_frame (U : Matrix (Fin d) (Fin d) E) (c : Fin d → k) (a b : Fin d → k) :
    ShiftedSamples.chartPoint U c (algebraMap k E ∘ a) (algebraMap k E ∘ b) =
      ChartOwnership.frame U (algebraMap k E ∘ c) (algebraMap k E ∘ a) (algebraMap k E ∘ b) := by
  funext i
  cases i with
  | inl i =>
    rw [ShiftedSamples.chartPoint_visible U c (algebraMap k E ∘ a) (algebraMap k E ∘ b) i]
    simp [ChartOwnership.frame, Matrix.mulVec, dotProduct]
  | inr i =>
    rw [ShiftedSamples.chartPoint_hidden U c (algebraMap k E ∘ a) (algebraMap k E ∘ b) i]
    simp [ChartOwnership.frame]

/-- The deficient alternative in `CloudCharge.Classifies` for the actual shifted shear.
One Witt plane over `k` works for every `At`-owned tuple, including independently scaled rays. -/
theorem cloud_high (hd : 2 ≤ d) (t : Fin d) (sgn : E) (hs : sgn = 1 ∨ sgn = -1)
    (u : CayleyCenter.Edge d → E) (hu : AlgebraicIndependent k u) (c : Fin d → k) (D : ℕ)
    (P : Ideal (Pol d E)) [P.IsPrime] (hbig : d ≤ Affine.dim E P)
    (hwall : ∃ G : MvPolynomial (Fin d) E, G ≠ 0 ∧ rename (Sum.inl : Fin d → Fin d ⊕ Fin d) G ∈ P)
    (J : Ideal (Pol d k))
    (hP : (J.map (MvPolynomial.map (algebraMap k E))).map (ShiftedSamples.shear (signedCayley t sgn u) c) = P) :
    let U := signedCayley t sgn u
    Affine.dim E P = d ∧
    Nonempty (TerminalSampling.LightTrace P (KummerTerminal.weight (Fin d) (Fin d) D) (d-1)) ∧
    ∀ a b a' b' : Fin d → k, At U c P a b → At U c P a' b' → EqDist a b a' b' := by
  let U := signedCayley t sgn u
  let c' := algebraMap k E ∘ c
  obtain ⟨G,hG,hW⟩ := hwall
  obtain ⟨hd',hl,H,hH⟩ := classify hd P hbig J t sgn hs u hu c' (ShiftedSamples.shear U c)
    (isShear_samples U c) hP hG hW D
  refine ⟨hd',hl,?_⟩
  intro a b a' b' h h'
  change At U c P a b at h
  change At U c P a' b' at h'
  unfold At at h h'
  rw [chartPoint_frame] at h h'
  exact H.eq_sum_sq (rel_of_le k P U c' H hH a b h) (rel_of_le k P U c' H hH a' b' h')

end Erdos1083.HighStationary
