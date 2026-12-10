import Submission.E773.RawCore6
import Submission.E773.LagFourier6
import Submission.E773.AngularTrim19
import Submission.E773.PacketScale13

/-! # Physical detection on the canonical prime-band rows

The angular CS estimate is for signed lags. On each row, the entire signed
plane is detected without aliasing on the `Raw6.q` grid. The triangle inequality
and the reality of the inputs turn the signed identity into a bound by `Raw6.mass`,
with the *same* grid index for all three positive frequency coordinates.
-/

namespace E773.RawDetect6
open Finset Raw6
noncomputable section

/-- The floor-plus-one denominator is large enough for the exact plane identity,
so its normalization can be dropped in the unsigned upper bound. No trim is needed. -/
theorem grid_scale {l : ℕ} (B : PrimeBand l) {a : Ang} (ha : a ∈ B.angles) :
    0 < q (bigN l) a ∧ 3 * D a * (bigN l : ℤ) < (q (bigN l) a : ℤ) ∧
      (D a : ℝ) * bigN l / q (bigN l) a ≤ 1 := by
  let N := bigN l
  have F : PacketScale13.FrameData N (d a) (u a) (v a) := PacketScale13.frameData B ha
  have huv := Nat.mul_pos F.pos_u F.pos_v
  have hN : 0 < N := huv.trans_le F.uv_le
  have hd : 0 < d a := F.pos_u.trans_le F.le_ud
  have hD : (d a : ℤ) = D a := Int.toNat_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hT : 8*N*d a ≤ q N a := (PacketScale13.total_bounds huv F.uv_le).1
  have hs : 3*d a*N < q N a := by nlinarith only [hT, Nat.mul_pos hd hN]
  have hq : 0 < q N a := (Nat.zero_le _).trans_lt hs
  refine ⟨hq, ?_, (div_le_one (by exact_mod_cast hq : 0 < (q N a : ℝ))).mpr ?_⟩
  · rw [← hD]; exact_mod_cast hs
  · have h : d a*N ≤ q N a := by nlinarith only [hT, Nat.zero_le (d a*N)]
    rw [← hD]; exact_mod_cast h

/-- Pointwise transition from the physical signed lag to the raw unsigned row.
Reflection is performed only on Wigner *norms*, after taking the Fourier triangle. -/
theorem signedLag_le_mass {l : ℕ} (B : PrimeBand l) {a : Ang} (ha : a ∈ B.angles)
    (k : ℤ) {s : Bool} {f₃ f₄ : RF} (f₁ : RF)
    (hf₃ : supp (Reflect19.win (bigN l) s) f₃) (hf₄ : supp (Reflect19.win (bigN l) s) f₄) :
    signedLag6 (bigN l) a k f₃ f₄ f₁ ≤
      mass (bigN l) (Reflect19.onPos s f₃) (Reflect19.onPos s f₄) f₁ (a,k) := by
  obtain ⟨hq, hsize, hc⟩ := grid_scale B ha
  have hf : signedLag6 (bigN l) a k f₃ f₄ f₁ ≤ ((D a : ℝ)*bigN l/q (bigN l) a) *
      mass (bigN l) f₃ f₄ f₁ (a,k) := signedLagLeFourier6 hq a hsize k f₃ f₄ f₁
  have hn : 0 ≤ mass (bigN l) f₃ f₄ f₁ (a,k) := by unfold mass amp; positivity
  simpa only [mass, amp, Reflect19.norm_W_onPos hf₃, Reflect19.norm_W_onPos hf₄] using
    hf.trans (mul_le_of_le_one_left hn hc)

/-- Both normalizations use the cardinality of the original angular ensemble;
`Raw6.lags` is precisely the signed short-lag set with zero erased. -/
theorem trimMass_eq_sum_weighted {l : ℕ} (B : PrimeBand l) (J : ℕ) (G : Label → ℝ) :
    Trim19.mass B.angles (short l) (bigN l) J (fun a k => G (a,k)) =
      ∑ r ∈ live B J, weight (bigN l) B.angles r * G r := by
  have hH : (short l)^2 = height l := by rw [short, height, ← pow_mul]
  have hHz : (short l : ℤ)^2 = (height l : ℤ) := by exact_mod_cast hH
  rw [sum_weighted, Trim19.mass]
  apply congrArg (avg B.angles)
  funext a
  apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
  simp only [Trim19.good, trim, hHz]

/-- A large form forces common-frequency mass on the actual nonzero raw rows.
The angular cutoff can be *any* `J ≥ K^14`; neither free input requires a sup bound. -/
theorem first_of_cutoff {l K J : ℕ} (B : PrimeBand l) (hK : 2 ≤ K)
    (henough : B.enough K) (hl : K^6 ≤ l) (hcut : K^14 ≤ J)
    {s : Bool} {f₁ f₂ f₃ f₄ : RF}
    (hf₁ : supp (pos (bigN l)) f₁) (hf₂ : supp (pos (bigN l)) f₂)
    (hf₃ : supp (Reflect19.win (bigN l) s) f₃) (hf₄ : supp (Reflect19.win (bigN l) s) f₄)
    (l₁ : l2sq (bigN l) f₁ ≤ 1) (l₂ : l2sq (bigN l) f₂ ≤ 1)
    (b₃ : ∀ n, |f₃ n| ≤ 1) (b₄ : ∀ n, |f₄ n| ≤ 1)
    (hbig : 1/(K:ℝ) < avg B.angles fun a => |form (bigN l) a f₁ f₂ f₃ f₄|) :
    1/(2*(K:ℝ)^2) < ∑ r ∈ live B J, weight (bigN l) B.angles r *
      mass (bigN l) (Reflect19.onPos s f₃) (Reflect19.onPos s f₄) f₁ r := by
  obtain ⟨hN, hden, hscale, hgeo⟩ := B.trim19_hypotheses hK henough hl
  have hp : 0 < K := by omega
  have hJ : 0 < J := (pow_pos hp 14).trans_le hcut
  have hs := Trim19.signed_mass hN hp hJ hden ((trim19_le_pow14 hK).trans hcut) hscale hgeo
    hf₁ hf₂ hf₃ hf₄ l₁ l₂ b₃ b₄ hbig
  rw [← trimMass_eq_sum_weighted]
  exact hs.trans_le (Trim19.mass_mono fun a ha _ k _ => signedLag_le_mass B ha k f₁ hf₃ hf₄)

/-- Canonical detection inequality for the first free target, with the physical
budget and the fixed cutoff `J = K^30`. The right hand side uses the full positive
frequency grid and the original angle denominator. -/
theorem first {l K : ℕ} (B : PrimeBand l) (hbudget : Budget l K)
    (henough : B.enough K) (hl : K^6 ≤ l) {s : Bool} {f₁ f₂ f₃ f₄ : RF}
    (hf₁ : supp (pos (bigN l)) f₁) (hf₂ : supp (pos (bigN l)) f₂)
    (hf₃ : supp (Reflect19.win (bigN l) s) f₃) (hf₄ : supp (Reflect19.win (bigN l) s) f₄)
    (l₁ : l2sq (bigN l) f₁ ≤ 1) (l₂ : l2sq (bigN l) f₂ ≤ 1)
    (b₃ : ∀ n, |f₃ n| ≤ 1) (b₄ : ∀ n, |f₄ n| ≤ 1)
    (hbig : 1/(K:ℝ) < avg B.angles fun a => |form (bigN l) a f₁ f₂ f₃ f₄|) :
    1/(2*(K:ℝ)^2) ≤ ∑ r ∈ live B (K^30), weight (bigN l) B.angles r *
      mass (bigN l) (Reflect19.onPos s f₃) (Reflect19.onPos s f₄) f₁ r := by
  have hp : 0 < K := lt_of_lt_of_le (by decide : 0 < 2) hbudget.1
  exact (first_of_cutoff B hbudget.1 henough hl (Nat.pow_le_pow_right hp (by decide : 14 ≤ 30))
    hf₁ hf₂ hf₃ hf₄ l₁ l₂ b₃ b₄ hbig).le

end
end E773.RawDetect6
