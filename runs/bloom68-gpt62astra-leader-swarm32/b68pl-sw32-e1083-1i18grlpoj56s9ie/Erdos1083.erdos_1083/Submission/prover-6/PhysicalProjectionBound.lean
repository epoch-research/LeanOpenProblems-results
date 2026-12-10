import Submission.QuaternionMotions
import Submission.LocalCharge
import Submission.FrameCloud
import Submission.ShiftedDimension
import Submission.LightCayley
import Submission.ReducedUnion
import Submission.StudyPointBound
import Submission.OrdinaryCutFamily31
import Submission.KummerFrameCut
import Submission.FiberAmbient31

/-! # Physical Projection Bound and its supporting estimates -/

section File_CloudCharge
/-  # Stationary charges on real or complexified physical samples -/
namespace Erdos1083.CloudCharge
open MvPolynomial KummerTerminal TerminalSampling ShiftedSamples WeightedDescent ProjectedCharge
noncomputable section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {d : ℕ} {τ ι : Type*}
local notation "F" => Fin d
local notation "S" => MvPolynomial (Fin d ⊕ Fin d) K
local notation "μ" => algebraMap k K
abbrev power (K : Type) [Field K] (d D : ℕ) :=
  KummerPieces.lift (K := K) (weight (Fin d) (Fin d) D)
abbrev geometry (K : Type) [Field K] [Infinite K] (d : ℕ) {D : ℕ} (hD : 0 < D) : Geometry (power K d D) :=
  KummerGeometry _ (weight_pos _ _ hD) (fun P _ => Affine.exists_hasDegree_of_prime P)
abbrev cylinder (K : Type) [Field K] [Infinite K] (d : ℕ) {D : ℕ} (hD : 0 < D) :
    Cylinder (power K d D) (geometry K d hD) (rename (Sum.inl : Fin d → Fin d ⊕ Fin d)) :=
  kummerCylinderD D hD (fun P _ => Affine.exists_hasDegree_of_prime P)
    (fun P _ => Affine.exists_hasDegree_of_prime P)
abbrev At (M : F → F → K) (c : F → k) (P : Ideal S) (a b : F → k) : Prop :=
  P ≤ RingHom.ker (aeval (R := K) (chartPoint M c (μ ∘ a) (μ ∘ b)))
def Classifies (M : F → F → K) (c : F → k) (D : ℕ) : Prop :=
  ∀ (P : Ideal S) [P.IsPrime],
    (∃ f : MvPolynomial F K, f ≠ 0 ∧ rename (Sum.inl : F → F ⊕ F) f ∈ P) →
    ∀ J : Ideal (MvPolynomial (F ⊕ F) k), (J.map (MvPolynomial.map μ)).map (shear M c) = P →
      Nonempty (LightChart P (weight F F D) (Affine.dim K P)) ∨
        (Affine.dim K P = d ∧ Nonempty (LightTrace P (weight F F D) (d-1)) ∧
          ∀ a b a' b' : F → k, At M c P a b → At M c P a' b' → EqDist a b a' b')
def recover (M : F → F → K) (c : F → k) (i : F ⊕ F) : S := shear M c (X i)
theorem recover_affine (M : F → F → K) (c : F → k) (i : F ⊕ F) :
    (recover M c i).totalDegree ≤ 1 := by
  have hh (j : F) : (X (.inr j) + C (μ (c j)) : S).totalDegree ≤ 1 :=
    (totalDegree_add ..).trans (by simp)
  cases i with
  | inr i => simpa only [recover, shear_hidden] using hh i
  | inl i =>
    rw [recover, shear_visible]
    apply (totalDegree_add ..).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
    intro j _
    exact (totalDegree_mul ..).trans (by simpa using hh j)
theorem aeval_recover (M : F → F → K) (c : F → k) :
    aeval (recover M c) = shear M c := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [recover]
theorem at_recover (M : F → F → K) (c : F → k) (a b : F → K) :
    (aeval (R := K) (chartPoint M c a b)).comp (aeval (recover M c)) = aeval (Sum.elim b a) := by
  rw [aeval_recover]
  apply DFunLike.ext
  intro p
  change aeval (chartPoint M c a b) (shear M c p) = _
  rw [← eval_minus]
  change aeval (TranslationFrame.sample M a b) (minus c (plus c (TranslationFrame.shear M p))) = _
  rw [minus_plus, TranslationFrame.eval_shear]
private theorem recovered_ker (M : F → F → K) (c : F → k) (P : Ideal S) (v : F ⊕ F → K)
    (h : P ≤ RingHom.ker (aeval (R := K) (chartPoint M c (v ∘ Sum.inr) (v ∘ Sum.inl)))) :
    RingHom.ker (physical P (recover M c)) ≤ RingHom.ker (aeval (R := K) v) := by
  have h' := ker_physical_le P (recover M c) _ h
  rw [at_recover] at h'
  rw [show Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v by funext i; cases i <;> rfl] at h'
  exact h'
variable (ds : ι → Derivation k K K) (M : Fin d → Fin d → K) (c : Fin d → k)
theorem owned_point (P : Ideal S) (a b : τ → F → k) (z : τ)
    (h : P ≤ (pointSamples ds M c a b).ideal z) : At M c P (a z) (b z) :=
  fun f hf => (mem_point_iff ds M c a b z f).mp (h hf)
theorem point_ker (P : Ideal S) (a b : τ → F → k) (z : τ)
    (h : P ≤ (pointSamples ds M c a b).ideal z) :
    RingHom.ker (physical P (recover M c)) ≤ RingHom.ker (aeval (R := K) (μ ∘ Sum.elim (b z) (a z))) :=
  recovered_ker M c P _ (owned_point ds M c P a b z h)
variable [Infinite K]
theorem ray_ker (P : Ideal S) (u : τ → F ⊕ F → k) (z : τ)
    (h : P ≤ (raySamples ds M c u).ideal z) (t : K) :
    RingHom.ker (physical P (recover M c)) ≤ RingHom.ker (aeval (R := K) (t • (μ ∘ u z))) := by
  apply recovered_ker
  intro f hf
  change aeval (chartPoint M c _ _) f = 0
  simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul, mul_comm] using
    (mem_ray_iff ds M c u z f).mp (h hf) t
theorem owned_ray (P : Ideal S) (u : τ → F ⊕ F → k) (z : τ)
    (h : P ≤ (raySamples ds M c u).ideal z) (t : k) :
    At M c P (t • (u z ∘ Sum.inr)) (t • (u z ∘ Sum.inl)) := by
  intro f hf
  change aeval (chartPoint M c _ _) f = 0
  simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul, map_mul, mul_comm] using
    (mem_ray_iff ds M c u z f).mp (h hf) (μ t)
variable [IsAlgClosed K] [CharZero K] {D s C mult : ℕ}
variable (hk : ∀ v : K, (∀ i, ds i v = 0) → v ∈ Set.range (algebraMap k K)) (hD : 0 < D) (hs : s ≤ C*D)
local notation "κ" => power K d D
local notation "γ" => geometry K d hD
local notation "cy" => cylinder K d hD
local notation "B" => coeff d d C mult
include hs in
private theorem on_nonempty (samples : Samples S τ) (E : Finset τ) (m : ℕ)
    (hoff : ∀ z ∈ E, ∀ i : F, (X (.inr i) : S) ∉ samples.ideal z)
    (terminal : ∀ (P : Ideal S) [P.IsPrime],
      (∃ f : MvPolynomial F K, f ≠ 0 ∧ rename (Sum.inl : F → F ⊕ F) f ∈ P) → samples.horizontal P →
      ∀ U ⊆ E, (∀ z ∈ U, P ≤ samples.ideal z) →
        U.card*m ≤ mult * Hilb (physical P (recover M c)) s ∧
          (Nonempty (LightChart P (weight F F D) (Affine.dim K P)) ∨
            Nonempty (LightTrace P (weight F F D) (Affine.dim K P - 1)) ∧
            U.card*m ≤ mult * D ^ (Affine.dim K P - 1))) :
    ChargedOn κ γ cy samples E D m B := by
  intro P hp hw hh U hU ho
  rcases U.eq_empty_or_nonempty with rfl|⟨z,hz⟩
  · simp
  let _ := hp
  have hIw := (offBranch_iff P D).mpr fun _ i hi => hoff z (hU hz) i (ho z hz hi)
  obtain ⟨hreg, hcase⟩ := terminal P hw hh U hU ho
  change D^Fintype.card (Fin d)*m*U.card ≤ coeff d d C mult * D^Affine.dim K P * liftDegree D P
  simpa only [Fintype.card_fin] using charge_ht P hD hIw (recover M c) (recover_affine M c) hs hreg hcase
include hk hs in
theorem chargedPointOn (hcl : Classifies M c D) (E : Finset τ) (a b : τ → F → k)
    (hoff : ∀ z ∈ E, ∀ i : F, (X (.inr i) : S) ∉ (pointSamples ds M c a b).ideal z)
    (hreg : PointReg (K := K) E a b s mult) (hclip : PointClip E a b D mult) :
    ChargedOn κ γ cy (pointSamples ds M c a b) E D 1 B := by
  apply on_nonempty M c hD hs _ E 1 hoff
  intro P hp hw hh U hU ho
  obtain ⟨J,hJ⟩ := invariant_chart_descends ds hk M c P hh
  have hr := hreg U hU _ (physical P (recover M c)) fun z hz => point_ker ds M c P a b z (ho z hz)
  refine ⟨by rw [Nat.mul_one]; exact hr, ?_⟩
  rcases hcl P hw J hJ with hl|⟨hd,ht,hn⟩
  · exact Or.inl hl
  · right
    rw [hd, Nat.mul_one]
    exact ⟨ht, hclip U hU fun z hz z' hz' => hn _ _ _ _ (owned_point ds M c P a b z (ho z hz))
      (owned_point ds M c P a b z' (ho z' hz'))⟩
include hk hs in
theorem chargedRayOn (hcl : Classifies M c D) (E : Finset τ) (u : τ → F ⊕ F → k)
    (hoff : ∀ z ∈ E, ∀ i : F, (X (.inr i) : S) ∉ (raySamples ds M c u).ideal z)
    (hreg : RayReg (K := K) E u s D mult) (hclip : RayClip E u D mult) :
    ChargedOn κ γ cy (raySamples ds M c u) E D D B := by
  apply on_nonempty M c hD hs _ E D hoff
  intro P hp hw hh U hU ho
  obtain ⟨J,hJ⟩ := invariant_chart_descends ds hk M c P hh
  exact ⟨hreg U hU _ _ fun z hz => ray_ker ds M c P u z (ho z hz), by
    rcases hcl P hw J hJ with hl|⟨hd,ht,hn⟩
    · exact Or.inl hl
    · right
      rw [hd]
      exact ⟨ht,hclip U hU fun z hz z' hz' t t' => hn _ _ _ _ (owned_ray ds M c P u z (ho z hz) t)
        (owned_ray ds M c P u z' (ho z' hz') t')⟩⟩
end
end Erdos1083.CloudCharge
end File_CloudCharge

section File_ShiftedExceptionSamples
/-  The shifted sample shear has the generators required by the exceptional chart. -/
namespace Erdos1083.ShiftedException
theorem isShear_samples {k E : Type} [Field k] [Field E] [Algebra k E] {d : ℕ}
    (U : Matrix (Fin d) (Fin d) E) (c : Fin d → k) :
    IsShear U (algebraMap k E ∘ c) (ShiftedSamples.shear U c) :=
  ⟨ShiftedSamples.shear_visible U c, ShiftedSamples.shear_hidden U c⟩
end Erdos1083.ShiftedException
end File_ShiftedExceptionSamples

section File_HighStationary
/-  # Terminal data of a high-dimensional horizontal component on a projected wall -/
noncomputable section
namespace Erdos1083.HighStationary
open MvPolynomial CloudCharge MixedFrameField ShiftedException ShiftedExceptionOwnership NormField
variable {k E : Type} [Field k] [Field E] [Algebra k E] [IsAlgClosed k] [CharZero k] {d : ℕ}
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
end
end File_HighStationary

section File_LightTerminal
/-  # Light function-field parameters in the actual Kummer terminal chart -/
namespace Erdos1083.LightTerminal
open MvPolynomial TerminalSampling KummerPieces NormField
variable {F τ : Type*} [Field F] [Fintype τ] {d r : ℕ}
set_option backward.isDefEq.respectTransparency false in
theorem of_parameters (P : Ideal (MvPolynomial (Fin d ⊕ τ) F)) [P.IsPrime]
    {b : Fin r → Fin d → F}
    (hp : LightProjection.Parameters (F:=F) (fracCoord F P)
      fun j ↦ aeval (fracCoord F P) (LightProjection.light b j))
    (w : Fin d ⊕ τ → ℕ) (hl : ∀ j, w (.inl j) = 1) :
    Nonempty (LightChart P w (Affine.dim F P)) := by
  let q : Fin r → MvPolynomial (Fin d ⊕ τ) F := LightProjection.light b
  let A := MvPolynomial (Fin d ⊕ τ) F ⧸ P
  let L := funcField F P
  let φ := IsScalarTower.toAlgHom F A L
  let y := (Ideal.Quotient.mkₐ F P) ∘ q
  have he : φ ∘ y = fun j ↦ aeval (fracCoord F P) (q j) :=
    funext fun j ↦ (fracCoord_eval F P (q j)).symm
  have hb : IsTranscendenceBasis F y := IsTranscendenceBasis.of_comp φ
    (IsFractionRing.injective _ _) (he ▸ hp.basis)
  have hd : Affine.dim F P = r := by simpa using Affine.dim_of_basis F P hb
  have hg : genericEval (L:=L) P = aeval (fracCoord F P) := AlgHom.ext fun p ↦ (fracCoord_eval F P p).symm
  have hfix j : lift w (X (Sum.inl j) : MvPolynomial (Fin d ⊕ τ) F) = X (.inl j) := by
    rw [lift_X, hl, pow_one]
  rw [hd]
  refine ⟨{ base := q, light := LightProjection.totalDegree_light_lift Sum.inl (lift w) hfix b,
            independent := ?_, finite := ?_, scaled := ?_ }⟩
  · rw [hg]; exact hp.basis.1
  · unfold lightBase
    rw [hg]; exact hp.finite
  · rw [hg]; intro u i; rw [aeval_X]; exact hp.scaled u i
theorem of_shear {k E : Type} [Field k] [Field E] [Algebra k E] [CharZero E]
    (u : CayleyCenter.Edge d → E) (hu : AlgebraicIndependent k u)
    (t : Fin d) (sgn : E) (hs : sgn = 1 ∨ sgn = -1) (c : Fin d → E)
    (J : Ideal (MvPolynomial (Fin d ⊕ Fin d) k)) [J.IsPrime]
    (hd : Algebra.trdeg k (MvPolynomial (Fin d ⊕ Fin d) k ⧸ J) < (d : Cardinal))
    (P : Ideal (MvPolynomial (Fin d ⊕ Fin d) E)) [P.IsPrime]
    (hJ : (J.map (MvPolynomial.map (algebraMap k E))).map
      (LightProjection.shear (MixedFrameField.signedCayley t sgn u) c) ≤ P)
    (w : Fin d ⊕ Fin d → ℕ) (hl : ∀ j, w (.inl j) = 1) :
    Nonempty (LightChart P w (Affine.dim E P)) := by
  obtain ⟨r, _, b, hp⟩ := LightCayley.exists_chart_parameters (Ω:=AlgebraicClosure E)
    u hu t sgn hs c J hd P hJ
  exact of_parameters P hp w hl
end Erdos1083.LightTerminal
end File_LightTerminal

section File_ShiftedLowChart
/-  # Light charts for low-dimensional horizontal components in shifted samples -/
namespace Erdos1083.ShiftedLowChart
open MvPolynomial MixedFrameField
variable {k E : Type} [Field k] [Field E] [Algebra k E] {d : ℕ}
theorem shear_eq (U : Matrix (Fin d) (Fin d) E) (c : Fin d → k) :
    LightProjection.shear U (algebraMap k E ∘ c) = ShiftedSamples.shear U c := by
  apply MvPolynomial.algHom_ext
  rintro (j | i)
  · simpa [LightProjection.shear, LightProjection.intrinsic, Algebra.smul_def] using
      (ShiftedSamples.shear_visible U c j).symm
  · simpa [LightProjection.shear, LightProjection.intrinsic] using
      (ShiftedSamples.shear_hidden U c i).symm
theorem low_data (U : Matrix (Fin d) (Fin d) E) (c : Fin d → k)
    (P : Ideal (MvPolynomial (Fin d ⊕ Fin d) E)) [P.IsPrime] (hsmall : Affine.dim E P < d)
    (J : Ideal (MvPolynomial (Fin d ⊕ Fin d) k))
    (hP : (J.map (MvPolynomial.map (algebraMap k E))).map (ShiftedSamples.shear U c) = P) :
    J.IsPrime ∧ Algebra.trdeg k (MvPolynomial (Fin d ⊕ Fin d) k ⧸ J) < (d : Cardinal) ∧
    (J.map (MvPolynomial.map (algebraMap k E))).map
      (LightProjection.shear U (algebraMap k E ∘ c)) ≤ P := by
  obtain ⟨hj,hd⟩ := ShiftedException.prime_and_trdeg_of_chart P J U _ _
    (ShiftedException.isShear_samples U c) hP
  change Algebra.trdeg k (MvPolynomial (Fin d ⊕ Fin d) k ⧸ J) = (Affine.dim E P : Cardinal) at hd
  exact ⟨hj, hd.trans_lt (by exact_mod_cast hsmall), by rw [shear_eq, hP]⟩
theorem low_chart [CharZero E] (u : CayleyCenter.Edge d → E) (hu : AlgebraicIndependent k u)
    (t : Fin d) (sgn : E) (hs : sgn = 1 ∨ sgn = -1) (c : Fin d → k)
    (P : Ideal (MvPolynomial (Fin d ⊕ Fin d) E)) [P.IsPrime] (hsmall : Affine.dim E P < d)
    (J : Ideal (MvPolynomial (Fin d ⊕ Fin d) k))
    (hP : (J.map (MvPolynomial.map (algebraMap k E))).map
      (ShiftedSamples.shear (signedCayley t sgn u) c) = P) (D : ℕ) :
    Nonempty (TerminalSampling.LightChart P (Sum.elim (fun _ : Fin d => 1) (fun _ : Fin d => D))
      (Affine.dim E P)) := by
  obtain ⟨hj,hd,hjP⟩ := low_data _ c P hsmall J hP
  let _ : J.IsPrime := hj
  exact LightTerminal.of_shear u hu t sgn hs _ J hd P hjP _ (fun _ => rfl)
end Erdos1083.ShiftedLowChart
end File_ShiftedLowChart

section File_CayleyClassification
/-  # Classification of horizontal components for the actual signed Cayley frame -/
namespace Erdos1083.CayleyClassification
open MixedFrameField
theorem classifies {k E : Type} [Field k] [Field E] [Algebra k E] [IsAlgClosed k]
    [CharZero k] [CharZero E] {d : ℕ} (hd : 2 ≤ d) (t : Fin d) (sgn : E)
    (hs : sgn = 1 ∨ sgn = -1) (u : CayleyCenter.Edge d → E) (hu : AlgebraicIndependent k u)
    (c : Fin d → k) (D : ℕ) : CloudCharge.Classifies (signedCayley t sgn u) c D := by
  intro P hprime hwall J hP
  rcases lt_or_ge (Affine.dim E P) d with h|h
  · exact Or.inl (ShiftedLowChart.low_chart u hu t sgn hs c P h J hP D)
  · exact Or.inr (HighStationary.cloud_high hd t sgn hs u hu c D P h hwall J hP)
theorem canonical {d : ℕ} (hd : 2 ≤ d) (t : Fin d) (sgn : CanonicalFrameField.F ℂ (CayleyCenter.Edge d))
    (hs : sgn = 1 ∨ sgn = -1) (c : Fin d → ℂ) (D : ℕ) :
    CloudCharge.Classifies (signedCayley t sgn (CanonicalFrameField.u ℂ _)) c D :=
  classifies hd t sgn hs _ (CanonicalFrameField.uIndependent ℂ _) c D
end Erdos1083.CayleyClassification
end File_CayleyClassification

section File_ReindexFamily
/-  # Reindexing an ordinary isolated-family Hilbert bound -/
namespace Erdos1083
open MvPolynomial
variable {K σ τ : Type*} [Field K]
theorem Affine.degree_eq_of_filteredEquiv (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (he : ∀ p, (e p).totalDegree = p.totalDegree) (I : Ideal (MvPolynomial σ K)) :
    degree I = degree (I.map e.toRingEquiv) := by
  simp only [degree, Upper, ← dim_eq_of_equiv e I, ← hilb_eq_of_filteredEquiv e he I]
namespace ProjectedCharge
namespace IsolatedFamilyLower
private theorem map_minimal {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {I P : Ideal R} (h : P ∈ I.minimalPrimes) : P.map e ∈ (I.map e).minimalPrimes := by
  change P.map (e : R →+* S) ∈ (I.map (e : R →+* S)).minimalPrimes
  rw [Ideal.minimalPrimes_map_of_surjective e.surjective, RingHom.ker_coe_equiv, sup_bot_eq]
  exact Set.mem_image_of_mem _ h
variable [Fintype σ] [Fintype τ]
private theorem of_map (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (he : ∀ p, (e p).totalDegree = p.totalDegree) (hc : Fintype.card σ = Fintype.card τ)
    (I : Ideal (MvPolynomial σ K)) (L : ℕ) :
    IsolatedFamilyLower (I.map e.toRingEquiv) L → IsolatedFamilyLower I L := by
  intro h U r n hU
  let m := e.toRingEquiv.idealComapOrderIso.symm.toEquiv.toEmbedding
  have hU' : ∀ q ∈ U.map m, q ∈ (I.map e.toRingEquiv).minimalPrimes ∧ Affine.dim K q = r := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact ⟨map_minimal _ (hU p hp).1, (Affine.dim_eq_of_equiv e p).symm.trans (hU p hp).2⟩
  have hdeg (p) : Affine.degree (m p) = Affine.degree p :=
    (Affine.degree_eq_of_filteredEquiv e he p).symm
  have hInf : (⨅ p : U, p.val).map e.toRingEquiv = ⨅ q : U.map m, q.val := calc
    _ = (⨅ p : U, p.val).comap e.toRingEquiv.symm := Ideal.map_comap_of_equiv _
    _ = ⨅ p : U, p.val.comap e.toRingEquiv.symm := Ideal.comap_iInf _ _
    _ = ⨅ p : U, m p.val := by simp only [Ideal.comap_symm]; rfl
    _ = _ := (Finset.equivMap m U).iInf_comp (g := Subtype.val)
  rw [Affine.hilb_eq_of_filteredEquiv e he, hInf, hc]
  simpa only [Finset.sum_map, hdeg] using h (U.map m) r n hU'
theorem iff_of_filteredEquiv (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (he : ∀ p, (e p).totalDegree = p.totalDegree) (I : Ideal (MvPolynomial σ K)) (L : ℕ) :
    IsolatedFamilyLower I L ↔ IsolatedFamilyLower (I.map e.toRingEquiv) L := by
  have hc : Fintype.card σ = Fintype.card τ := by
    simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.toNat_lift, Cardinal.mk_toNat_eq_card]
      using congrArg Cardinal.toNat e.lift_trdeg_eq
  refine ⟨?_, of_map e he hc I L⟩
  intro h
  apply of_map e.symm (fun p => by simpa only [e.apply_symm_apply] using (he (e.symm p)).symm)
    hc.symm
  have hI : (I.map e.toRingEquiv).map e.symm.toRingEquiv = I := Ideal.map_of_equiv e.toRingEquiv
  rwa [hI]
theorem renameEquiv_iff (e : σ ≃ τ) (I : Ideal (MvPolynomial σ K)) (L : ℕ) :
    IsolatedFamilyLower I L ↔ IsolatedFamilyLower (I.map (renameEquiv K e).toRingEquiv) L :=
  iff_of_filteredEquiv (renameEquiv K e) (totalDegree_renameEquiv e) I L
theorem of_fin_presentation {D L : ℕ}
    (hfin : ∀ S : Finset (MvPolynomial (Fin (Fintype.card σ)) K),
      (∀ p ∈ S, p.totalDegree ≤ D) →
      IsolatedFamilyLower (Ideal.span (S : Set (MvPolynomial (Fin (Fintype.card σ)) K))) L)
    (T : Finset (MvPolynomial σ K)) (hT : ∀ p ∈ T, p.totalDegree ≤ D) :
    IsolatedFamilyLower (Ideal.span (T : Set (MvPolynomial σ K))) L := by
  let E := Fintype.equivFin σ
  let e := renameEquiv K E
  let S := T.map e.toEquiv.toEmbedding
  have hS : ∀ q ∈ S, q.totalDegree ≤ D := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact (totalDegree_renameEquiv E p).trans_le (hT p hp)
  apply (renameEquiv_iff E _ L).mpr
  have hset : (S : Set _) = e.toRingEquiv '' (T : Set _) := Finset.coe_map _ _
  rw [Ideal.map_span, ← hset]
  exact hfin S hS
end IsolatedFamilyLower
theorem familyLower_of_fin_presentation [Fintype σ] {B : Type*} [CommRing B] [Algebra K B]
    (φ : MvPolynomial σ K →ₐ[K] B) (D : ℕ)
    (hfin : ∀ S : Finset (MvPolynomial (Fin (Fintype.card σ)) K), (∀ p ∈ S, p.totalDegree ≤ D) →
      IsolatedFamilyLower (Ideal.span (S : Set (MvPolynomial (Fin (Fintype.card σ)) K))) D) :
    IsolatedFamilyLower (BaseSupport.baseIdeal φ D) D :=
  familyLower_of_presentation φ D (IsolatedFamilyLower.of_fin_presentation hfin)
theorem ordinaryDegreeWitness (K σ : Type*) [Field K] [Infinite K] [Finite σ]
    (P : Ideal (MvPolynomial σ K)) (hP : P.IsPrime) : ∃ d, Affine.HasDegree P d :=
  letI := hP
  ⟨Affine.degree P, Affine.hasDegree_of_prime P⟩
end ProjectedCharge
end Erdos1083
end File_ReindexFamily

section File_CanonicalRootEstimate
/-  # The family estimate for a weighted visible kernel -/
namespace Erdos1083.ProjectedCharge
open MvPolynomial WeightedDescent
variable {K V H B : Type*} [Field K] [CharZero K]
theorem familyLower_fin {d D : ℕ} (S : Finset (MvPolynomial (Fin d) K))
    (hS : ∀ f ∈ S, f.totalDegree ≤ D) :
    IsolatedFamilyLower (Ideal.span (S : Set (MvPolynomial (Fin d) K))) D := by
  classical
  intro U r n hU
  have he : Set.range (fun i : S => i.val) = (S : Set (MvPolynomial (Fin d) K)) :=
    Subtype.range_coe
  simp only [← he] at hU
  simpa only [Fintype.card_fin] using
    FamilyInterpolation.hilb_family_lower_fin (fun i : S => i.val) (fun i => hS i i.property) U hU n
variable [Fintype V] [CommRing B] [Algebra K B]
theorem baseFamilyLower (φ : MvPolynomial V K →ₐ[K] B) (D : ℕ) :
    IsolatedFamilyLower (BaseSupport.baseIdeal φ D) D :=
  familyLower_of_fin_presentation φ D (fun S hS => familyLower_fin S hS)
theorem rootFiberEstimate [Fintype H] (D : ℕ) (hD : 0 < D)
    (φ : MvPolynomial V K →ₐ[K] B) :
    FiberEstimate _ _
      (kummerCylinderD D hD (ordinaryDegreeWitness K V) (ordinaryDegreeWitness K (V ⊕ H)))
      (BaseSupport.baseIdeal φ D) (Fintype.card V + 1) D :=
  fiberEstimate_of_familyLower _ _ _ rfl rfl _ _ (baseFamilyLower φ D)
end Erdos1083.ProjectedCharge
end File_CanonicalRootEstimate

section File_CloudSubtype
/-  # Passing physical input inequalities to the finite type of retained tags -/
namespace Erdos1083.CloudSubtype
open CloudCharge
variable {τ : Type*} {E B : Finset τ} {k K : Type} [Field k] [Field K] [Algebra k K]
variable {d s D m : ℕ} {a b : τ → Fin d → k} {u : τ → Fin d ⊕ Fin d → k}
private abbrev tags (U : Finset E) := U.map (Function.Embedding.subtype (· ∈ E))
private theorem tags_sub (U : Finset E) : tags U ⊆ E := fun _ hx => by
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
  exact v.2
private theorem lift_all (U : Finset E) {H : τ → Prop} (h : ∀ v ∈ U, H v.val) : ∀ z ∈ tags U, H z := by
  intro z hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
  exact h v hv
private theorem lift_pair (U : Finset E) {H : τ → τ → Prop} (h : ∀ v ∈ U, ∀ w ∈ U, H v.val w.val) :
    ∀ z ∈ tags U, ∀ z' ∈ tags U, H z z' :=
  lift_all U fun v hv => lift_all U (h v hv)
theorem point_reg (hE : E ⊆ B) (h : PointReg (K := K) B a b s m) :
    PointReg (K := K) (Finset.univ : Finset E) (a ∘ Subtype.val) (b ∘ Subtype.val) s m := by
  intro U _ A _ _ φ hk
  simpa only [tags, Finset.card_map] using h (tags U) ((tags_sub U).trans hE) A φ (lift_all U hk)
theorem point_clip (hE : E ⊆ B) (h : PointClip B a b D m) :
    PointClip (Finset.univ : Finset E) (a ∘ Subtype.val) (b ∘ Subtype.val) D m := by
  intro U _ he
  simpa only [tags, Finset.card_map] using h (tags U) ((tags_sub U).trans hE) (lift_pair U he)
theorem ray_reg (hE : E ⊆ B) (h : RayReg (K := K) B u s D m) :
    RayReg (K := K) (Finset.univ : Finset E) (u ∘ Subtype.val) s D m := by
  intro U _ A _ _ φ hk
  simpa only [tags, Finset.card_map] using h (tags U) ((tags_sub U).trans hE) A φ (lift_all U hk)
theorem ray_clip (hE : E ⊆ B) (h : RayClip B u D m) :
    RayClip (Finset.univ : Finset E) (u ∘ Subtype.val) D m := by
  intro U _ he
  simpa only [tags, Finset.card_map] using h (tags U) ((tags_sub U).trans hE) (lift_pair U he)
end Erdos1083.CloudSubtype
end File_CloudSubtype

section File_KummerAlternatives31
/-  # Bounded weighted alternatives to an isolated component -/
namespace Erdos1083.KummerAlternatives
open MvPolynomial Erdos1083.KummerPieces
noncomputable section
variable {σ K : Type*} [Fintype σ] [Field K]
local notation "R" => MvPolynomial σ K
abbrev hilb (P : Ideal R) (D : ℕ) : ℕ :=
  Module.finrank K ((restrictTotalDegree σ K D).map (Ideal.Quotient.mkₐ K P).toLinearMap)
abbrev liftRad (w : σ → ℕ) (P : Ideal R) : Ideal R :=
  (P.map (lift w).toRingHom).radical
noncomputable def unionIdeal (w : σ → ℕ) (S : Finset (Ideal R)) : Ideal R :=
  ⨅ P : S, liftRad w P.val
def indist (w : σ → ℕ) (D : ℕ) (P Q : Ideal R) : Prop :=
  ∀ f ∈ P, (lift w f).totalDegree ≤ D → f ∈ Q
noncomputable def alternatives (w : σ → ℕ) (D : ℕ) (P : Ideal R) (S : Finset (Ideal R)) :
    Finset (Ideal R) := by
  classical
  exact (S.erase P).filter (indist w D P)
lemma mem_alternatives_iff {w : σ → ℕ} {D : ℕ} {P Q : Ideal R} {S : Finset (Ideal R)} :
    Q ∈ alternatives w D P S ↔ Q ∈ S ∧ Q ≠ P ∧ indist w D P Q := by
  classical
  simp [alternatives, and_assoc, and_left_comm]
lemma totalDegree_lift_le_weight (w : σ → ℕ) (f : R) :
    (lift w f).totalDegree ≤ weightedTotalDegree w f := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [lift_monomial]
  apply (totalDegree_monomial_le _ _).trans
  apply le_trans _ (le_weightedTotalDegree w hm)
  rw [Finsupp.sum_fintype _ (fun _ a => id a) (fun _ => rfl), Finsupp.weight_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  simp [Nat.mul_comm]
private lemma piece_deg_le (w : σ → ℕ) (hw : ∀ j, 0 < w j) (e : Index w) (f : R) :
    weightedTotalDegree w (piece w hw e f) ≤ f.totalDegree := by
  apply Finset.sup_le
  intro m hm
  have h := piece_weight_le w hw e f hm
  rw [Finsupp.weight_eq_sum]
  have he : ∑ i, m i • w i = ∑ i, w i * m i := by
    apply Finset.sum_congr rfl
    intro i _
    simp [Nat.mul_comm]
  rw [he]
  exact (Nat.le_add_left _ _).trans h
private lemma full_grid [IsAlgClosed K] [CharZero K] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (y : σ → K) (hy : ∀ i, w i ≠ 1 → y i ≠ 0) (f : R)
    (hz : ∀ z : σ → K, (∀ i, z i ^ w i = y i) → eval z f = 0) (e : Index w) :
    eval y (piece w hw e f) = 0 := by
  classical
  let S i : Finset K := if w i = 1 then {y i} else Polynomial.nthRootsFinset (w i) (y i)
  have hs (i) : w i ≤ (S i).card := by
    by_cases h : w i = 1
    · simp [S, h]
    · have : NeZero ((w i : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr (hw i).ne'⟩
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (w i)
      simp only [S, if_neg h, Polynomial.nthRootsFinset, ← Multiset.toFinset_eq (hζ.nthRoots_nodup (hy i h)),
        Finset.card_mk, hζ.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq (y i) (hw i)), le_refl]
  have hpow (i z) (h : z ∈ S i) : z ^ w i = y i := by
    by_cases h' : w i = 1
    · simpa [S, h'] using h
    · exact (Polynomial.mem_nthRootsFinset (hw i) _).mp (by simpa [S,h'] using h)
  exact (vanishes_on_fiber_iff w hw y S hs hpow f).mp (fun z h => hz z (fun i => hpow i _ (h i))) e
theorem piece_mem_of_liftRad [IsAlgClosed K] [CharZero K]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (P : Ideal R) [hP : P.IsPrime]
    (hoff : ∀ i, w i ≠ 1 → X i ∉ P) (f : R) (hf : f ∈ liftRad w P) (e : Index w) :
    piece w hw e f ∈ P := by
  classical
  let T := Finset.univ.filter fun i => w i ≠ 1
  let H : R := ∏ i ∈ T, X i
  have hH : H ∉ P := by
    intro h
    obtain ⟨i, hi, hin⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hoff i (Finset.mem_filter.mp hi).2 hin
  apply Or.resolve_left (b := piece w hw e f ∈ P) _ hH
  apply hP.mem_or_mem
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) P]
  intro y hy
  rw [map_mul]
  by_cases hb : aeval y H = 0
  · rw [hb, zero_mul]
  · apply mul_eq_zero.mpr; right
    have hy' (i) (hi : w i ≠ 1) : y i ≠ 0 := by
      intro h
      apply hb
      simp only [H, map_prod, aeval_X]
      exact Finset.prod_eq_zero (i := i) (s := T) (f := y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) h
    have hz (z : σ → K) (hpow : ∀ i, z i ^ w i = y i) : eval z f = 0 := by
      let J := RingHom.ker (eval z)
      have hmap : P.map (lift w).toRingHom ≤ J := by
        apply Ideal.map_le_iff_le_comap.mpr
        intro p hp
        change eval z (lift w p) = 0
        rw [eval_lift]
        simpa only [hpow, aeval_eq_eval] using hy p hp
      have hle : liftRad w P ≤ J := (Ideal.radical_mono hmap).trans_eq (RingHom.ker_isPrime (eval z)).radical
      exact hle hf
    exact full_grid w hw y hy' f hz e
theorem mem_map_of_all_pieces (w : σ → ℕ) (hw : ∀ i, 0 < w i) (Q : Ideal R) (f : R)
    (h : ∀ e : Index w, piece w hw e f ∈ Q) : f ∈ Q.map (lift w).toRingHom := by
  rw [← reconstruct w hw f]
  apply Ideal.sum_mem
  intro e _
  exact (Q.map (lift w).toRingHom).mul_mem_left _ (Ideal.mem_map_of_mem _ (h e))
private lemma rank_range_compare {M A B : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (φ : M →ₗ[K] A) (ψ : M →ₗ[K] B) (h : φ.ker ≤ ψ.ker) :
    Module.finrank K ψ.range ≤ Module.finrank K φ.range := by
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 := LinearMap.finrank_range_add_finrank_ker ψ
  have h3 := Submodule.finrank_mono h
  omega
theorem hilb_compare (I J : Ideal R) (D : ℕ)
    (h : ∀ f : R, f.totalDegree ≤ D → f ∈ I → f ∈ J) : hilb J D ≤ hilb I D := by
  let V := restrictTotalDegree σ K D
  let φ := (Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict V
  let ψ := (Ideal.Quotient.mkₐ K J).toLinearMap.domRestrict V
  have hk : φ.ker ≤ ψ.ker := by
    intro p hp
    change Ideal.Quotient.mk I p.val = 0 at hp
    change Ideal.Quotient.mk J p.val = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h _ ((mem_restrictTotalDegree _ _ _).mp p.2)
      (Ideal.Quotient.eq_zero_iff_mem.mp hp))
  have h1 : ψ.range = (restrictTotalDegree σ K D).map (Ideal.Quotient.mkₐ K J).toLinearMap :=
    LinearMap.range_domRestrict _ _
  have h2 : φ.range = (restrictTotalDegree σ K D).map (Ideal.Quotient.mkₐ K I).toLinearMap :=
    LinearMap.range_domRestrict _ _
  exact (congrArg (fun U : Submodule K _ => Module.finrank K U) h1.symm).le.trans
    ((rank_range_compare φ ψ hk).trans (congrArg (fun U : Submodule K _ => Module.finrank K U) h2).le)
private abbrev rel (I : Ideal R) (D : ℕ) : Submodule K (restrictTotalDegree σ K D) :=
  ((Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict (restrictTotalDegree σ K D)).ker
omit [Fintype σ] in
private lemma mem_rel (I : Ideal R) (D : ℕ) (p : restrictTotalDegree σ K D) :
    p ∈ rel I D ↔ p.val ∈ I := Ideal.Quotient.eq_zero_iff_mem
private lemma hilb_add_rel (I : Ideal R) (D : ℕ) :
    hilb I D + Module.finrank K (rel I D) = Module.finrank K (restrictTotalDegree σ K D) := by
  let f := (Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict (restrictTotalDegree σ K D)
  have hr : f.range = (restrictTotalDegree σ K D).map (Ideal.Quotient.mkₐ K I).toLinearMap :=
    LinearMap.range_domRestrict _ _
  have h := LinearMap.finrank_range_add_finrank_ker f
  rwa [hr] at h
private lemma hilb_inf_le (I J : Ideal R) (D : ℕ) : hilb (I ⊓ J) D ≤ hilb I D + hilb J D := by
  have hi := hilb_add_rel I D
  have hj := hilb_add_rel J D
  have hmeet := hilb_add_rel (I⊓J) D
  have he : rel (I⊓J) D = rel I D ⊓ rel J D := by
    ext f; simp only [mem_rel, Submodule.mem_inf]
  have hf := Submodule.finrank_sup_add_finrank_inf_eq (rel I D) (rel J D)
  have hs := (rel I D ⊔ rel J D).finrank_le
  rw [he] at hmeet
  omega
theorem hilb_intersection_le_sum (S : Finset (Ideal R)) (D : ℕ) :
    hilb (⨅ q : S, q.val) D ≤ ∑ q ∈ S, hilb q D := by
  classical
  have he : (⨅ q : S, q.val) = S.inf id := by
    simp [Finset.inf_eq_iInf, iInf_subtype]
  rw [he]
  clear he
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty, Finset.sum_empty]
    have h := hilb_add_rel (⊤ : Ideal R) D
    have htop : rel (⊤ : Ideal R) D = ⊤ := by ext p; simp only [mem_rel, Submodule.mem_top]
    rw [htop, finrank_top] at h
    omega
  | insert p s hps ih =>
    rw [Finset.inf_insert, Finset.sum_insert hps]
    exact (hilb_inf_le _ _ _).trans (Nat.add_le_add_left ih _)
noncomputable abbrev liftComponents (w : σ → ℕ) (P : Ideal R) : Finset (Ideal R) :=
  (Ideal.finite_minimalPrimes_of_isNoetherianRing R (P.map (lift w).toRingHom)).toFinset
lemma liftRad_eq_iInf (w : σ → ℕ) (P : Ideal R) : liftRad w P = ⨅ q : liftComponents w P, q.val := by
  ext f
  change f ∈ (P.map (lift w).toRingHom).radical ↔ _
  rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf, Ideal.mem_iInf]
  constructor
  · intro h q
    exact h ((Set.Finite.mem_toFinset _).mp q.2)
  · intro h q hq
    exact h ⟨q, (Set.Finite.mem_toFinset _).mpr hq⟩
theorem hilb_liftRad_le_sum (w : σ → ℕ) (P : Ideal R) (D : ℕ) :
    hilb (liftRad w P) D ≤ ∑ q ∈ liftComponents w P, hilb q D := by
  rw [liftRad_eq_iInf]
  exact hilb_intersection_le_sum _ _
theorem hilb_union_eq_parent [IsAlgClosed K] [CharZero K] (w : σ → ℕ) (hw : ∀ j, 0 < w j)
    (P : Ideal R) [P.IsPrime] (hoff : ∀ i, w i ≠ 1 → X i ∉ P) (S : Finset (Ideal R)) (D : ℕ) :
    hilb (unionIdeal w (insert P (alternatives w D P S))) D = hilb (liftRad w P) D := by
  classical
  apply le_antisymm
  · apply hilb_compare
    intro f hf hm
    apply Ideal.mem_iInf.mpr
    intro q
    obtain h|h := Finset.mem_insert.mp q.2
    · simpa only [h] using hm
    · have hi := (mem_alternatives_iff.mp h).2.2
      apply Ideal.le_radical
      apply mem_map_of_all_pieces
      intro e
      exact hi _ (piece_mem_of_liftRad w hw P hoff f hm _) ((totalDegree_lift_le_weight _ _).trans ((piece_deg_le w hw e f).trans hf))
  · apply hilb_compare
    intro f _ hf
    exact Ideal.mem_iInf.mp hf ⟨P, Finset.mem_insert_self _ _⟩
noncomputable abbrev totalLiftDegree (w : σ → ℕ) (deg : Ideal R → ℕ) (P : Ideal R) : ℕ :=
  ∑ q ∈ liftComponents w P, deg q
theorem bound_alternatives [IsAlgClosed K] [CharZero K] (w : σ → ℕ) (hw : ∀ j, 0 < w j)
    (P : Ideal R) [P.IsPrime] (hoff : ∀ i, w i ≠ 1 → X i ∉ P) (S : Finset (Ideal R))
    (k s t : ℕ) (deg : Ideal R → ℕ) (ht : 5*k*(s+k) ≤ t)
    (hcomap : ∀ p ∈ insert P S, ∀ q ∈ liftComponents w p, q.comap (lift w).toRingHom = p)
    (hupper : ∀ q ∈ liftComponents w P, hilb q (s+t) ≤ deg q * (k+(s+t)).choose (s+t))
    (hlower : ∀ U : Finset (Ideal R), (∀ q ∈ U, ∃ p ∈ insert P S, q ∈ liftComponents w p) →
      (∑ q ∈ U, deg q)*(k+t).choose t ≤ hilb (⨅ q : U, q.val) (s+t)) :
    4 * ∑ p ∈ alternatives w (s+t) P S, totalLiftDegree w deg p ≤ totalLiftDegree w deg P := by
  classical
  let B := alternatives w (s+t) P S
  let T := insert P B
  let U := T.biUnion (liftComponents w)
  have hnot : P ∉ B := fun h => (mem_alternatives_iff.mp h).2.1 rfl
  have hsub : T ⊆ insert P S := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_alternatives_iff.mp hp).1
  have hdis : (T : Set (Ideal R)).PairwiseDisjoint (liftComponents w) := by
    intro a ha b hb hne
    apply Finset.disjoint_left.mpr
    intro q hqa hqb
    exact hne ((hcomap a (hsub ha) q hqa).symm.trans (hcomap b (hsub hb) q hqb))
  have hU := hlower U (fun q hq => by
    obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
    exact ⟨p, hsub hp, hqp⟩)
  have heq (T : Finset (Ideal R)) : unionIdeal w T = ⨅ q : T.biUnion (liftComponents w), q.val := by
    ext f
    simp only [unionIdeal, Ideal.mem_iInf]
    constructor
    · intro h q
      obtain ⟨p,hp,hq⟩ := Finset.mem_biUnion.mp q.2
      have hh := h ⟨p,hp⟩
      rw [liftRad_eq_iInf] at hh
      exact Ideal.mem_iInf.mp hh ⟨q.val,hq⟩
    · intro h p
      rw [liftRad_eq_iInf, Ideal.mem_iInf]
      intro q
      exact h ⟨q.val, Finset.mem_biUnion.mpr ⟨p.val,p.2,q.2⟩⟩
  have hdeg : ∑ q ∈ U, deg q = totalLiftDegree w deg P + ∑ p ∈ B, totalLiftDegree w deg p := by
    change ∑ q ∈ T.biUnion _, deg q = _
    rw [Finset.sum_biUnion hdis]
    exact Finset.sum_insert hnot
  have hUp : hilb (unionIdeal w T) (s+t) ≤ totalLiftDegree w deg P * (k+(s+t)).choose (s+t) := by
    rw [hilb_union_eq_parent w hw P hoff S (s+t), totalLiftDegree, Finset.sum_mul]
    exact (hilb_liftRad_le_sum w P _).trans (Finset.sum_le_sum hupper)
  rw [hdeg] at hU
  apply FiberRank.four_alternatives_le k s t _ _ ht
  exact hU.trans (heq T ▸ hUp)
theorem degree_schedule (m k L G s : ℕ) (hL : 0 < L) (hk : k ≤ m)
    (hs : s ≤ (2*m+1)*L) (hG : 16*(m+1)^2 ≤ G) : s ≤ G*L ∧ 5*k*(s+k) ≤ G*L-s := by
  have hmL : m ≤ m*L := Nat.le_mul_of_pos_right _ hL
  have ha : s+k ≤ (3*m+1)*L := by nlinarith only [hs, hk, hmL]
  have h1 := Nat.mul_le_mul hk ha
  have h2 := Nat.mul_le_mul_right L hG
  have h3 : s + 5*k*(s+k) ≤ G*L := by
    nlinarith only [hs, h1, h2, Nat.zero_le (m*L), Nat.zero_le L, Nat.zero_le (m*m*L)]
  omega
noncomputable def stratum (dim : Ideal R → ℕ) (I : Ideal R) (k : ℕ) : Finset (Ideal R) := by
  classical
  exact (I.finite_minimalPrimes_of_isNoetherianRing R).toFinset.filter fun q => dim q = k
@[simp] theorem mem_stratum (dim : Ideal R → ℕ) (I q : Ideal R) (k : ℕ) :
    q ∈ stratum dim I k ↔ q ∈ I.minimalPrimes ∧ dim q = k := by
  classical
  simp [stratum]
private lemma choose_flip (a b : ℕ) : (a+b).choose b = (b+a).choose a := by
  rw [Nat.add_comm a b, Nat.choose_symm_add]
theorem alternatives_at_scale [IsAlgClosed K] [CharZero K]
    (w : σ → ℕ) (hw : ∀ j, 0 < w j) (I P : Ideal R) (hP : P ∈ I.minimalPrimes)
    (hoff : ∀ i, w i ≠ 1 → X i ∉ P) (dim deg : Ideal R → ℕ) (L G : ℕ) (hL : 0 < L)
    (hk : dim P ≤ Fintype.card σ) (hG : 16*(Fintype.card σ + 1)^2 ≤ G)
    (hprimes : ∀ p ∈ I.minimalPrimes, ∀ q ∈ liftComponents w p,
      q.comap (lift w).toRingHom = p ∧ q ∈ (I.map (lift w).toRingHom).minimalPrimes ∧ dim q = dim p)
    (hupper : ∀ q ∈ liftComponents w P, ∀ n, hilb q n ≤ deg q * (n+dim q).choose (dim q))
    (hlower : ∀ (U : Finset (Ideal R)) (n : ℕ),
      (∀ q ∈ U, q ∈ (I.map (lift w).toRingHom).minimalPrimes ∧ dim q = dim P) →
      (∑ q ∈ U, deg q)*(n+dim P).choose (dim P) ≤ hilb (⨅ q : U, q.val) (Fintype.card σ * L+n)) :
    2 * ∑ p ∈ alternatives w (G*L) P (stratum dim I (dim P)), totalLiftDegree w deg p ≤
      totalLiftDegree w deg P := by
  classical
  have _ : P.IsPrime := hP.isPrime
  let S := stratum dim I (dim P)
  let s := Fintype.card σ * L
  let t := G*L - s
  have hdeg : s ≤ (2*Fintype.card σ+1)*L := Nat.mul_le_mul_right L (by omega)
  have hsch := degree_schedule _ _ _ _ _ hL hk hdeg hG
  have hsum : s + t = G*L := Nat.add_sub_of_le hsch.1
  have hstr (p : Ideal R) (hp : p ∈ insert P S) : p ∈ I.minimalPrimes ∧ dim p = dim P := by
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact ⟨hP,rfl⟩
    · exact (mem_stratum ..).mp hp
  have hup (q : Ideal R) (hq : q ∈ liftComponents w P) :
      hilb q (s+t) ≤ deg q * (dim P + (s+t)).choose (s+t) := by
    simpa only [(hprimes P hP q hq).2.2, choose_flip (s+t)] using hupper q hq (s+t)
  have hlo (U : Finset (Ideal R)) (hU : ∀ q ∈ U, ∃ p ∈ insert P S, q ∈ liftComponents w p) :
      (∑ q ∈ U, deg q) * (dim P + t).choose t ≤ hilb (⨅ q : U, q.val) (s+t) := by
    rw [← choose_flip t (dim P)]
    apply hlower
    intro q hq
    obtain ⟨p,hp,hqp⟩ := hU _ hq
    obtain ⟨hpI,hpk⟩ := hstr _ hp
    exact ⟨(hprimes _ hpI _ hqp).2.1,(hprimes _ hpI _ hqp).2.2.trans hpk⟩
  have hfinal := bound_alternatives w hw P hoff S (dim P) s t deg hsch.2
    (fun p hp q hq => (hprimes p (hstr _ hp).1 q hq).1) hup hlo
  rw [hsum] at hfinal
  exact (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)).trans hfinal
end
end Erdos1083.KummerAlternatives
end File_KummerAlternatives31

section File_KummerRedirect31
/-  # Relative component-separation certificate for canonical Kummer descent -/
namespace Erdos1083.KummerRedirect
open MvPolynomial KummerPieces
noncomputable section
variable {K σ : Type*} [Field K]
local notation "Pols" => MvPolynomial σ K
private theorem homPrimes {ν : Type*} (φ : Pols →ₐ[K] MvPolynomial ν K)
    (hi : Function.Injective φ) (hint : φ.IsIntegral)
    {I p : Ideal Pols} (hp : p ∈ I.minimalPrimes) {q : Ideal (MvPolynomial ν K)}
    (hq : q ∈ (p.map φ.toRingHom).minimalPrimes) :
    q.comap φ.toRingHom = p ∧ q ∈ (I.map φ.toRingHom).minimalPrimes ∧
    Affine.dim K q = Affine.dim K p := by
  let A := MvPolynomial σ K
  let B := MvPolynomial ν K
  let : Algebra A B := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hint⟩
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hi
  have : IsScalarTower K A B := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have : p.IsPrime := hp.isPrime
  have : q.IsPrime := hq.isPrime
  have hu : q.under A = p := Affine.under_eq_of_mem_components hq
  exact ⟨hu, (Affine.mem_components_extended_iff I q).2 ⟨hq.isPrime, hu.symm ▸ hp⟩,
    (Affine.dim_under (R := A) K q).symm.trans (congrArg (Affine.dim K) hu)⟩
variable [Fintype σ]
theorem lift_primes (w : σ → ℕ) (hw : ∀ i, 0 < w i) (I : Ideal Pols) :
    ∀ p ∈ I.minimalPrimes, ∀ q ∈ KummerAlternatives.liftComponents w p,
      q.comap (lift w).toRingHom = p ∧ q ∈ (I.map (lift w).toRingHom).minimalPrimes ∧
      Affine.dim K q = Affine.dim K p := fun _ hp _ hq =>
  homPrimes (lift w) (WeightedDescent.kummerLift_injective w hw)
    (WeightedDescent.kummerLift_finite w hw).to_isIntegral hp (Affine.mem_components.mp hq)
def FamilyLower (K σ : Type*) [Field K] [Fintype σ] : Prop :=
  ∀ (L : ℕ) (E : Finset (MvPolynomial σ K)), 0 < L →
    (∀ f ∈ E, f.totalDegree ≤ L) → ∀ (k n : ℕ) (U : Finset (Ideal (MvPolynomial σ K))),
      (∀ q ∈ U, q ∈ (Ideal.span (E : Set (MvPolynomial σ K))).minimalPrimes ∧ Affine.dim K q = k) →
      (∑ q ∈ U, Affine.degree q) * (n+k).choose k ≤
        BezoutCut.hilb (⨅ q : U, q.val) (Fintype.card σ * L + n)
omit [Fintype σ] in
theorem presented_upstairs {A : Type*} [CommRing A] [Algebra K A] (κ : A →ₐ[K] Pols)
    {I : Ideal A} {L : ℕ} (h : WeightedDescent.Presented κ L I) :
    ∃ E : Finset Pols, Ideal.span (E : Set Pols) = I.map κ.toRingHom ∧ ∀ f ∈ E, f.totalDegree ≤ L := by
  classical
  obtain ⟨S,rfl,hS⟩ := h
  refine ⟨S.image κ, ?_, ?_⟩
  · simp only [Finset.coe_image, Ideal.map_span]; rfl
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    exact hS g hg
theorem alternatives_eq (w : σ → ℕ) (dim : Ideal Pols → ℕ) (I P : Ideal Pols) (L : ℕ) :
    WeightedDescent.alternatives (lift w) dim I P L =
      KummerAlternatives.alternatives w L P (KummerAlternatives.stratum dim I (dim P)) := by
  ext q
  rw [WeightedDescent.mem_alternatives, KummerAlternatives.mem_alternatives_iff,
    KummerAlternatives.mem_stratum]
  constructor
  · rintro ⟨hI,hne,hd,h⟩
    exact ⟨⟨hI,hd⟩,hne,fun f hf hdeg => h f ((WeightedDescent.mem_window ..).mpr hdeg) hf⟩
  · rintro ⟨⟨hI,hd⟩,hne,h⟩
    exact ⟨hI,hne,hd,fun f hdeg hf => h f hf ((WeightedDescent.mem_window ..).mp hdeg)⟩
abbrev geometry [Infinite K] (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    WeightedDescent.Geometry (lift (K := K) w) :=
  WeightedDescent.KummerGeometry w hw (fun P _ => Affine.exists_hasDegree_of_prime P)
theorem redirects [IsAlgClosed K] [CharZero K] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (hfamily : FamilyLower K σ) (G : ℕ) (hG : 16*(Fintype.card σ+1)^2 ≤ G)
    {I P : Ideal Pols} (hP : P ∈ I.minimalPrimes) {L : ℕ} (hL : 0 < L)
    (hpres : WeightedDescent.Presented (lift w) L I) (hoff : ∀ i, w i ≠ 1 → X i ∉ P) :
    2 * (∑ Q ∈ WeightedDescent.alternatives (lift w) (geometry w hw).dim I P (G*L),
      (geometry w hw).deg Q) ≤ (geometry w hw).deg P := by
  obtain ⟨E,hE,hdeg⟩ := presented_upstairs (lift w) hpres
  rw [alternatives_eq]
  apply KummerAlternatives.alternatives_at_scale w hw I P hP hoff (Affine.dim K) Affine.degree
    L G hL (WeightedDescent.affineDim_le_card P) hG (lift_primes w hw I)
  · intro q hq n
    have := (Affine.mem_components.mp hq).isPrime
    exact (Affine.hasDegree_of_prime q).upper n
  · intro U n hU
    apply hfamily L E hL hdeg (Affine.dim K P) n U
    simpa only [hE] using hU
theorem sample_redirects {τ : Type*} [IsAlgClosed K] [CharZero K] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (s : WeightedDescent.Samples Pols τ) (hfamily : FamilyLower K σ)
    (G D : ℕ) (hG : 16*(Fintype.card σ+1)^2 ≤ G) (hD : 0 < D)
    (hoff : ∀ z i, w i ≠ 1 → X i ∉ s.ideal z) :
    ∀ {I P : Ideal Pols}, P ∈ I.minimalPrimes → ∀ {L : ℕ},
      D ≤ L → WeightedDescent.Presented (lift w) L I → (∃ z, P ≤ s.ideal z) →
        2 * (∑ Q ∈ WeightedDescent.alternatives (lift w) (geometry w hw).dim I P (G*L),
          (geometry w hw).deg Q) ≤ (geometry w hw).deg P := by
  intro I P hP L hL hpres hsample
  obtain ⟨z,hz⟩ := hsample
  exact redirects w hw hfamily G hG hP (hD.trans_le hL) hpres (fun i hi h => hoff z i hi (hz h))
end
end Erdos1083.KummerRedirect
end File_KummerRedirect31

section File_KummerTransverse31
/-  # Full effective certificates for point and whole-ray Kummer descent -/
namespace Erdos1083.KummerCert
open MvPolynomial KummerPieces WeightedDescent
noncomputable section
variable {σ K k₀ : Type*} [Field K] [Field k₀] [Algebra k₀ K] [Fintype σ]
variable [IsAlgClosed K] [CharZero K] [CharZero k₀]
local notation "Pols" => MvPolynomial σ K
def grow (m : ℕ) := 16*(m+1)^2 + 1
theorem transverse_relation
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (d : Derivation k₀ K K) (v : σ → Pols)
    (hv : ∀ i, w i ≠ 1 → v i = 0) {I P : Ideal Pols} (hP : P ∈ I.minimalPrimes)
    {L : ℕ} (hL : 0 < L) (hpres : Presented (lift w) L I)
    (hX : ∀ i, w i ≠ 1 → X i ∉ P) (hn : ∃ g ∈ P, FrameDerivation.lift d v g ∉ P) :
    ∃ g ∈ P, (lift w g).totalDegree ≤ (16*(Fintype.card σ+1)^2)*L ∧
      FrameDerivation.lift d v g ∉ P := by
  classical
  have hprime : P.IsPrime := hP.isPrime
  let U := KummerAlternatives.liftComponents w P
  have hne : P.map (lift w).toRingHom ≠ ⊤ :=
    (Ideal.map_eq_top_iff _ (kummerLift_injective w hw) (kummerLift_finite w hw).to_isIntegral).not.mpr hprime.ne_top
  have hU : U.Nonempty := by
    obtain ⟨⟨Q,hQ⟩⟩ := Ideal.nonempty_minimalPrimes hne
    exact ⟨Q,Affine.mem_components.mpr hQ⟩
  have hprq := KummerRedirect.lift_primes w hw I P hP
  obtain ⟨E,hE,hdeg⟩ := KummerRedirect.presented_upstairs (lift w) hpres
  have hmin (Q : Ideal Pols) (hQ : Q ∈ U) : Q ∈ (Ideal.span (E : Set Pols)).minimalPrimes ∧
      Affine.dim K Q = Affine.dim K P := by simpa only [hE] using (hprq Q hQ).2
  let m := Fintype.card σ
  let s := 2*(m*L)+1
  let t := (16*(m+1)^2)*L - s
  have hs : s ≤ (2*m+1)*L := by dsimp [s]; nlinarith
  have hsch := KummerAlternatives.degree_schedule m (Affine.dim K P) L (16*(m+1)^2) s hL
    (affineDim_le_card P) hs le_rfl
  have ht : 5*(Affine.dim K P)*(s + Affine.dim K P) ≤ t := hsch.2
  have hsum : s + t = (16*(m+1)^2)*L := Nat.add_sub_of_le hsch.1
  obtain ⟨g,hg,hdg⟩ := hn
  have hn' (Q : Ideal Pols) (hQ : Q ∈ U) : ∃ f ∈ Q, FrameDerivation.lift d (KummerFrameCut.up w v) f ∉ Q := by
    exact ⟨lift w g, KummerFrameCut.nonstable_above d w v hv (hprq _ hQ).1.symm hg hdg⟩
  obtain ⟨F,hF,hUall,Q,hQ,hout⟩ := KummerOrdinary.family_jet d (KummerFrameCut.up w v)
    L E hL hdeg (Affine.dim K P) t U hU hmin hn' ht
  have hrad : F ∈ KummerAlternatives.liftRad w P := by
    rw [KummerAlternatives.liftRad_eq_iInf, Ideal.mem_iInf]
    exact fun q => hUall q.val q.property
  obtain ⟨g,hg,hweight,hg'⟩ := KummerFrameCut.exists_weighted_transverse d w hw v hv P Q
    hX (hprq Q hQ).1.ge hrad hout
  exact ⟨g,hg,(KummerAlternatives.totalDegree_lift_le_weight w g).trans
    (hweight.trans (hF.trans_eq hsum)),hg'⟩
theorem certificates {ι τ : Type*} (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (d : ι → Derivation k₀ K K) (v : ι → σ → Pols) (s : Samples Pols τ)
    (hhor : s.horizontal = fun P => ∀ i f, f ∈ P → FrameDerivation.lift (d i) (v i) f ∈ P)
    (D G : ℕ) (hD : 0 < D) (hG : grow (Fintype.card σ) ≤ G)
    (hX : ∀ z i, w i ≠ 1 → X i ∉ s.ideal z)
    (hv : ∀ j i, w i ≠ 1 → v j i = 0)
    (hcost : ∀ j f, (lift w (FrameDerivation.lift (d j) (v j) f)).totalDegree ≤ (lift w f).totalDegree+D) :
    Certificates (lift w) (KummerRedirect.geometry w hw) s G D := by
  have hG' : 16*(Fintype.card σ+1)^2 ≤ G := (Nat.le_succ _).trans hG
  refine ⟨KummerRedirect.sample_redirects w hw s KummerOrdinary.family_lower G D hG' hD hX, ?_⟩
  intro I P hP L hDL hpres hnh hsample
  rw [hhor] at hnh
  push Not at hnh
  obtain ⟨i,g,hg,hδg⟩ := hnh
  obtain ⟨z,hz⟩ := hsample
  have hx j hj : X j ∉ P := fun h => hX z j hj (hz h)
  obtain ⟨g',hg',hdeg,hh⟩ := transverse_relation w hw (d i) (v i) (hv i) hP
    (hD.trans_le hDL) hpres hx ⟨g,hg,hδg⟩
  refine ⟨FrameDerivation.lift (d i) (v i) g', (mem_window ..).mpr ?_, hh, ?_⟩
  · refine (hcost _ _).trans ((Nat.add_le_add hdeg hDL).trans ?_)
    exact (Nat.succ_mul _ _).ge.trans (Nat.mul_le_mul_right L hG)
  · intro z' hz'
    exact (hhor ▸ s.fixed z') i g' (hz' hg')
section Shifted
variable {V H ι τ : Type*} [Fintype H] [Fintype V]
open ShiftedSamples
open TranslationFrame (Pol weight)
theorem positive_weights (V H : Type*) (D : ℕ) (hD : 0 < D) : ∀ i, 0 < weight H V D i :=
  fun i => Sum.recOn i (fun _ => Nat.one_pos) (fun _ => hD)
theorem shifted (ds : ι → Derivation k₀ K K) (M : V → H → K) (c : H → k₀)
    (s : Samples (Pol H V K) τ) (hhor : s.horizontal = Horizontal ds M c)
    (D G : ℕ) (hD : 0 < D) (hG : grow (Fintype.card (V ⊕ H)) ≤ G)
    (hX : ∀ z j, X (Sum.inr j) ∉ s.ideal z) :
    Certificates (lift (weight H V D)) (KummerRedirect.geometry _ (positive_weights V H D hD)) s G D := by
  apply certificates (weight H V D) _ ds (fun i => velocity (ds i) M c) s hhor D G hD hG
  · rintro z (j|i) hi
    · exact (hi rfl).elim
    · exact hX z i
  · rintro j (a|h) hheavy
    · exact (hheavy rfl).elim
    · exact velocity_hidden ..
  · exact fun i f => frame_degree (ds i) M c D hD f
theorem choose_shift [Finite τ] (ds : ι → Derivation k₀ K K) (M : V → H → K)
    (s : Samples (Pol H V K) τ) (hf : ∀ z, P21FrameSamples.Horizontal ds M (s.ideal z))
    (D G : ℕ) (hD : 0 < D) (hG : grow (Fintype.card (V ⊕ H)) ≤ G) :
    ∃ c : H → k₀, (∀ z j, X (Sum.inr j) ∉ (shiftSamples ds M c s hf).ideal z) ∧
      Certificates (lift (weight H V D)) (KummerRedirect.geometry _ (positive_weights V H D hD))
        (shiftSamples ds M c s hf) G D := by
  obtain ⟨c,hc⟩ := exists_unramified ds M s hf
  exact ⟨c,hc,shifted ds M c _ rfl D G hD hG hc⟩
theorem point [Finite τ] (ds : ι → Derivation k₀ K K) (M : V → H → K)
    (a : τ → H → k₀) (b : τ → V → k₀) (D G : ℕ) (hD : 0 < D)
    (hG : grow (Fintype.card (V ⊕ H)) ≤ G) :
    ∃ c : H → k₀, (∀ z j, X (Sum.inr j) ∉ (pointSamples ds M c a b).ideal z) ∧
      Certificates (lift (weight H V D)) (KummerRedirect.geometry _ (positive_weights V H D hD))
        (pointSamples ds M c a b) G D :=
  choose_shift ds M (P21FrameSamples.pointSamples ds M a b) (P21FrameSamples.pointSamples ds M a b).fixed
    D G hD hG
theorem rays [Finite τ] (ds : ι → Derivation k₀ K K) (M : V → H → K)
    (u : τ → V ⊕ H → k₀) (D G : ℕ) (hD : 0 < D)
    (hG : grow (Fintype.card (V ⊕ H)) ≤ G) :
    ∃ c : H → k₀, (∀ z j, X (Sum.inr j) ∉ (raySamples ds M c u).ideal z) ∧
      Certificates (lift (weight H V D)) (KummerRedirect.geometry _ (positive_weights V H D hD))
        (raySamples ds M c u) G D :=
  choose_shift ds M (P21FrameSamples.lineSamples ds M 0 u) (P21FrameSamples.lineSamples ds M 0 u).fixed
    D G hD hG
end Shifted
end
end Erdos1083.KummerCert
end File_KummerTransverse31

section File_PhysicalProjectionBound
/-  # Point rank and angular wall occupancy from physical tests -/
namespace Erdos1083.CayleyRank
open MvPolynomial CloudCharge ProjectedCharge
private def growth (d : ℕ) := 16 * (2*d+1)^2 + 1
private theorem le_growth (d : ℕ) : KummerCert.grow (Fintype.card (Fin d ⊕ Fin d)) ≤ growth d := by
  simp [growth, KummerCert.grow, Fintype.card_sum, two_mul]
private theorem growth_pos (d : ℕ) : 1 ≤ growth d := Nat.le_add_left 1 _
private def unitFee (d q : ℕ) :=
  rankFee (2*d) (growth d) d (d+1) (KummerTerminal.coeff d d q 1)
def cost (d q : ℕ) := max d.factorial (unitFee d q * (d+1)^d) + 1
private theorem fee_mul (d q m : ℕ) :
    rankFee (2*d) (growth d) d (d+1) (KummerTerminal.coeff d d q m) = unitFee d q * m := by
  simp only [unitFee, rankFee, KummerTerminal.coeff, TerminalSampling.boundCoeff, Nat.one_mul]
  ring
private theorem point_cost (d q m b₀ : ℕ) :
    max (rankFee (2*d) (growth d) d (d+1) (KummerTerminal.coeff d d q m)) (b₀ * d.factorial) ≤
      cost d q * max m b₀ := by
  have hw : unitFee d q ≤ unitFee d q * (d+1)^d := Nat.le_mul_of_pos_right _ (by positivity)
  rw [fee_mul]
  apply max_le
  · exact Nat.mul_le_mul (hw.trans ((le_max_right ..).trans (Nat.le_succ _))) (le_max_left ..)
  · rw [Nat.mul_comm b₀]
    exact Nat.mul_le_mul ((le_max_left ..).trans (Nat.le_succ _)) (le_max_right ..)
private theorem ray_cost (d q m : ℕ) :
    rankFee (2*d) (growth d) d (d+1) (KummerTerminal.coeff d d q m) * (d+1)^d ≤ cost d q * m := by
  rw [fee_mul, Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ ((le_max_right ..).trans (Nat.le_succ _))
private theorem ambient {L : Type} [Field L] [Infinite L] {d D : ℕ} (hD : 0 < D) : (geometry L d hD).ambient = 2*d := by
  change Fintype.card (Fin d ⊕ Fin d) = 2*d
  simp [Fintype.card_sum, two_mul]
variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed L] [CharZero L] [CharZero k]
variable {d : ℕ} {τ ι : Type*} (ds : ι → Derivation k L L)
variable (hk : ∀ x : L, (∀ i, ds i x = 0) → x ∈ Set.range (algebraMap k L))
variable (M : Matrix (Fin d) (Fin d) L)
include hk
theorem point_of_classifies (E : Finset τ) (a b : τ → Fin d → k) {q s m D b₀ : ℕ}
    (hD : 0 < D) (hs : s ≤ q*D) (hmass : E.card ≤ b₀*D^d)
    (hclass : ∀ c : Fin d → k, Classifies M c D)
    (hreg : PointReg (K:=L) E a b s m) (hclip : PointClip E a b D m) :
    E.card ≤ cost d q * max m b₀ * Hilbert.imageHilbert
      (BaseSupport.cloud fun i : E => FrameCloud.proj M (a i) (b i)) D := by
  classical
  let a' := a ∘ (Subtype.val : E → τ)
  let b' := b ∘ (Subtype.val : E → τ)
  let φ := BaseSupport.cloud (fun i : E => FrameCloud.proj M (a i) (b i))
  obtain ⟨c,hX,cert⟩ := KummerCert.point ds M a' b' D (growth d) hD (le_growth d)
  let sample := ShiftedSamples.pointSamples ds M c a' b'
  have term := chargedPointOn ds M c hk hD hs (hclass c) Finset.univ a' b' (fun z _ => hX z)
    (CloudSubtype.point_reg (Finset.Subset.rfl : E ⊆ E) hreg)
    (CloudSubtype.point_clip (Finset.Subset.rfl : E ⊆ E) hclip)
  have h := rank_on (power L d D) (geometry L d hD) (cylinder L d hD) sample Finset.univ
    (b₀:=b₀) (growth_pos d) hD cert term φ (fun z _ => FrameCloud.points_hker ds M c a' b' id z)
    (rootFiberEstimate (H:=Fin d) D hD φ) (by simpa only [Finset.card_univ, Fintype.card_coe,
      Nat.mul_one, Fintype.card_fin] using hmass)
  simp only [Finset.card_univ, Fintype.card_coe, Fintype.card_fin, Nat.mul_one, ambient] at h
  exact h.trans (Nat.mul_le_mul_right _ (point_cost d q m b₀))
theorem rays_of_classifies (hd : 0 < d) (E : Finset τ) (u : τ → Fin d ⊕ Fin d → k)
    (g : τ → Fin d → L) {q s m D : ℕ} (hD : 0 < D) (hs : s ≤ q*D)
    (hclass : ∀ c : Fin d → k, Classifies M c D)
    (hreg : RayReg (K:=L) E u s D m) (hclip : RayClip E u D m)
    (hdir : ∀ i ∈ E, ∃ r : L, FrameCloud.proj M (u i ∘ Sum.inr) (u i ∘ Sum.inl) = r • g i)
    (f : MvPolynomial (Fin d) L) (hf : f ≠ 0) (hdeg : f.totalDegree ≤ D)
    (hw : ∀ i ∈ E, FrameCloud.onRay (g i) f = 0) : E.card ≤ cost d q * m * D^(d-1) := by
  classical
  let u' := u ∘ (Subtype.val : E → τ)
  let g' := g ∘ (Subtype.val : E → τ)
  let φ := FrameCloud.rayProduct g'
  obtain ⟨c,hX,cert⟩ := KummerCert.rays ds M u' D (growth d) hD (le_growth d)
  let sample := ShiftedSamples.raySamples ds M c u'
  have term := chargedRayOn ds M c hk hD hs (hclass c) Finset.univ u' (fun z _ => hX z)
    (CloudSubtype.ray_reg (Finset.Subset.rfl : E ⊆ E) hreg)
    (CloudSubtype.ray_clip (Finset.Subset.rfl : E ⊆ E) hclip)
  have h := angular_on (power L d D) (geometry L d hD) (cylinder L d hD) sample Finset.univ
    (growth_pos d) hD (by simpa only [Fintype.card_fin] using hd) cert term φ
    (fun z _ => FrameCloud.rays_hker ds M c u' id g' (fun i => hdir i i.property) z)
    (rootFiberEstimate (H:=Fin d) D hD φ) hf hdeg
    (FrameCloud.rayProduct_zero (g:=g') fun i : E => hw i i.property)
  simp only [Finset.card_univ, Fintype.card_coe, Fintype.card_fin, ambient] at h
  exact h.trans (Nat.mul_le_mul_right _ (ray_cost d q m))
end Erdos1083.CayleyRank
end File_PhysicalProjectionBound

