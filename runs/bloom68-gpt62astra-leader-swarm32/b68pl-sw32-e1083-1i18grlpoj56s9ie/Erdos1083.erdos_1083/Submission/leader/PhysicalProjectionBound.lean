import Submission.CanonicalRootEstimate
import Submission.CloudCharge
import Submission.CloudSubtype
import Submission.FrameCloud
import Submission.KummerTransverse31

/-! # Point rank and angular wall occupancy from physical tests

The hidden shift is chosen after restricting to the finite family that is actually
charged.  The same constant, independent of the set, the degree, and the frame,
works for points and for entire marked rays.  The only frame-dependent input is
the geometric classification of stationary pieces; in particular there are no
remaining Hilbert-function hypotheses about auxiliary ideals or their cuts.
-/
namespace Erdos1083.CayleyRank
open MvPolynomial CloudCharge ProjectedCharge

/-- The growth step for a split into two blocks of size `d`. -/
private def growth (d : ℕ) := 16 * (2*d+1)^2 + 1

private theorem le_growth (d : ℕ) : KummerCert.grow (Fintype.card (Fin d ⊕ Fin d)) ≤ growth d := by
  simp [growth, KummerCert.grow, Fintype.card_sum, two_mul]

private theorem growth_pos (d : ℕ) : 1 ≤ growth d := Nat.le_add_left 1 _

/-- Rank fee with a single mark per unit and the actual ambient dimension. -/
private def unitFee (d q : ℕ) :=
  rankFee (2*d) (growth d) d (d+1) (KummerTerminal.coeff d d q 1)

/-- A positive, scale-independent constant common to the point and ray estimates. -/
def cost (d q : ℕ) := max d.factorial (unitFee d q * (d+1)^d) + 1

theorem cost_pos (d q : ℕ) : 0 < cost d q := Nat.zero_lt_succ _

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

/-- All effective algebraic and root estimates discharged on the actual point samples. -/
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

/-- A wall has to vanish on *every* visible ray, formally as a polynomial in one variable.
The representative used for the wall test may vary by a scalar from one tag to the next. -/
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
