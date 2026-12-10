import Submission.E773.WigRay
import Submission.E773.WigParseval
import Submission.E773.WigStable

/-! Inversion of large Wigner rays to one ordinary quadratic Fourier
coefficient. The final argument tests only linear characters of one chirped
wave; the curvature is the one already selected on the original columns. -/

set_option exponentiation.threshold 12000000

noncomputable section
namespace E773.WigDechirp
open Finset Wig

/-- If many actual columns have a large Wigner coefficient at a near-affine
frequency, one quadratic coefficient of the original (possibly unbounded)
wave has a polynomially large norm. -/
theorem of_aligned {Y : ℕ} {v : Wave} {a b L C : ℝ} {ξ : ℤ → ℝ}
    (H : Finset ℤ) (hHBox : H ⊆ intBox (2*rootN Y)) (hv : Supported Y v) (hm : massSq Y v ≤ 1)
    (hN : 0 < rootN Y) (hC : 1 ≤ C) (hL : 0 < L) (hcard : (rootN Y:ℝ) ≤ C*H.card)
    (hpeaks : ∀ h ∈ H, 1/L ≤ ‖W Y v h (ξ h)‖ ∧
      ∃ j : ℤ, |ξ h-(a*(h:ℝ)+b)-j| ≤ 1/(16*L*rootN Y)) :
    ∃ β : ℝ, 1/(4*L*C) ≤ ‖corr Y v (a/2) β‖ := by
  by_contra! h
  let w := twist v (a/2)
  have hn : (0:ℝ) < rootN Y := by exact_mod_cast hN
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have huv : ∀ t, ‖corr Y w 0 t‖ ≤ 1/(4*L*C) := by
    intro t
    simp only [w, corr_twist]
    exact (h t).le
  have hup := gap_parseval_le (supported_twist hv (a/2)) H hHBox b _ huv
  rw [massSq_twist] at hup
  have hlow : (H.card:ℝ)*(1/(2*L))^2 ≤ ∑ h ∈ H, ‖W Y w h b‖^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun h hh => pow_le_pow_left₀ (by positivity) ?_ 2
    exact affine_height Y v L a b (ξ h) h hv hL hN hm (hpeaks h hh).1 (hpeaks h hh).2
  have htot : (H.card:ℝ) * (1/(2*L))^2 ≤ (rootN Y:ℝ) * (1/(4*L*C))^2 :=
    (hlow.trans hup).trans (by gcongr; simpa using mul_le_mul_of_nonneg_left hm hn.le)
  have hh : (1/(2*L))^2 ≤ C*(1/(4*L*C))^2 := by
    apply (mul_le_mul_iff_right₀ hn).mp
    calc
      _ ≤ C*H.card*(1/(2*L))^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = C*(H.card * (1/(2*L))^2) := mul_assoc ..
      _ ≤ C*((rootN Y:ℝ)*(1/(4*L*C))^2) := mul_le_mul_of_nonneg_left htot hc.le
      _ = _ := by ring
  field_simp at hh
  nlinarith

/-- Uniform finite inverse loss for rich Wigner rays. -/
def cost (K : ℕ) := (1024*K)^771082

private lemma loss_le {K : ℕ} (hK : 0 < K) : 4 * WigRay.peakLoss K * WigRay.countLoss K ≤ cost K := by
  let P := 1024*K
  have hP : 0 < P := by dsimp [P]; positivity
  have h4 : 4 ≤ P^2 := (show 4 ≤ P by dsimp [P]; omega).trans (Nat.le_self_pow (by decide) P)
  change 4*P^80*P^771000 ≤ P^771082
  calc
    _ ≤ P^2*P^80*P^771000 := by gcongr
    _ = _ := by simp only [← pow_add]

/-- Dense actual ray coefficients of a unit-mass wave force an ordinary
quadratic coefficient. Parameters and roots are signed, with positive slope
indices `m` between zero and `Y`; no mean-zero, parity, boundedness or
real-valuedness assumption on `v` is needed. -/
theorem of_rays {Y K : ℕ} {v : Wave} (S : Finset ℤ) (M : ℤ → Finset ℤ) (θ b : ℤ → ℝ)
    (hK : 0 < K) (hY : WigRay.threshold K ≤ Y) (hv : Supported Y v) (hm : massSq Y v ≤ 1)
    (hS : S ⊆ intBox (WigRay.width Y)) (hSd : WigRay.width Y ≤ K*S.card)
    (hM : ∀ x ∈ S, M x ⊆ Icc 0 (Y:ℤ)) (hMd : ∀ x ∈ S, Y ≤ K*(M x).card)
    (hhit : ∀ x ∈ S, ∀ m ∈ M x, 1/(K:ℝ) ≤ ‖W Y v (m*x) ((m:ℝ)*θ x + b x)‖) :
    ∃ α β : ℝ, 1/(cost K:ℝ) ≤ ‖corr Y v α β‖ := by
  obtain ⟨H,a,b',ξ,hH,hcard,hp⟩ := WigRay.aligned S M θ b hK hY hv hm hS hSd hM hMd hhit
  have hn : 0 < rootN Y := Nat.pow_pos <| (show 0 < WigRay.threshold K from Nat.pow_pos (by positivity)).trans_le hY
  have hC : 0 < WigRay.countLoss K := Nat.pow_pos (by positivity)
  have hL : 0 < WigRay.peakLoss K := Nat.pow_pos (by positivity)
  obtain ⟨β,ht⟩ := of_aligned H hH hv hm hn (by exact_mod_cast hC : 1 ≤ (WigRay.countLoss K:ℝ))
    (by exact_mod_cast hL : (0:ℝ) < WigRay.peakLoss K) (by exact_mod_cast hcard) hp
  have he : 4*(WigRay.peakLoss K:ℝ)*(WigRay.countLoss K:ℝ) ≤ (cost K:ℝ) := by exact_mod_cast loss_le hK
  have hLr : (0:ℝ) < WigRay.peakLoss K := by exact_mod_cast hL
  have hCr : (0:ℝ) < WigRay.countLoss K := by exact_mod_cast hC
  exact ⟨a/2, β, (one_div_le_one_div_of_le (mul_pos (mul_pos (by norm_num) hLr) hCr) he).trans ht⟩

/-- A common pure-power cap convenient for composition of the finite stages. -/
theorem poly {K : ℕ} (hK : 2 ≤ K) : WigRay.threshold K ≤ K^12000000 ∧ cost K ≤ K^12000000 := by
  have h : 1024*K ≤ K^11 := by
    have ht : 2^10 ≤ K^10 := Nat.pow_le_pow_left hK 10
    simpa only [pow_succ K 10, show (2:ℕ)^10=1024 by decide] using (Nat.mul_le_mul_right K ht)
  have hp (e : ℕ) (he : 11*e ≤ 12000000) : (1024*K)^e ≤ K^12000000 := calc
    _ ≤ (K^11)^e := Nat.pow_le_pow_left h e
    _ = K^(11*e) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) he
  exact ⟨hp _ (by decide),hp _ (by decide)⟩

/-- One-size, pure-power API: normalizing density, heights and the input size
by the same integer baseline `K ≥ 2` suffices. -/
theorem of_rays_power {Y K : ℕ} {v : Wave} (S : Finset ℤ) (M : ℤ → Finset ℤ) (θ b : ℤ → ℝ)
    (hK : 2 ≤ K) (hY : K^12000000 ≤ Y) (hv : Supported Y v) (hm : massSq Y v ≤ 1)
    (hS : S ⊆ intBox (WigRay.width Y)) (hSd : WigRay.width Y ≤ K*S.card)
    (hM : ∀ x ∈ S, M x ⊆ Icc 0 (Y:ℤ)) (hMd : ∀ x ∈ S, Y ≤ K*(M x).card)
    (hhit : ∀ x ∈ S, ∀ m ∈ M x, 1/(K:ℝ) ≤ ‖W Y v (m*x) ((m:ℝ)*θ x + b x)‖) :
    ∃ α β : ℝ, 1/((K^12000000:ℕ):ℝ) ≤ ‖corr Y v α β‖ := by
  obtain ⟨hd,hc⟩ := poly hK
  obtain ⟨α,β,hw⟩ := of_rays S M θ b (by omega) (hd.trans hY) hv hm hS hSd hM hMd hhit
  have hk' : 0 < K := by omega
  have hh : 0 < cost K := Nat.pow_pos (by positivity)
  exact ⟨α,β,(one_div_le_one_div_of_le (by exact_mod_cast hh) (by exact_mod_cast hc)).trans hw⟩

end E773.WigDechirp
