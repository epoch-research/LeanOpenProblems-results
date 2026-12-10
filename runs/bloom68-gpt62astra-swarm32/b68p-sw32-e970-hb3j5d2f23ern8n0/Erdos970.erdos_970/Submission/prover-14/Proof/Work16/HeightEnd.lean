import Submission.Proof.Work28.CenterJoin
import Submission.Proof.Work7.RootTail
import Submission.Proof.Work7.SmoothWindow

/-! # Extracting polylogarithmic height at the physical Jacobsthal root

The marker masses are bounded below on two fixed power bands. The coefficient of their
product in the extended main can be negative: split on its sign before using the lower
mass bounds. The fixed exponent is independent of the admissible off-mass tolerance.
-/
namespace HeightEnd16
open Finset Filter Real CenterJoin28 JacobJoin3
noncomputable section

/-- Literal nonnegative physical survivor sum, at the square-root cutoff. -/
abbrev rootMass (X : ℕ) (A : ℤ) : ℝ :=
  ∑ n ∈ RootTail7.survivors A X ⌈Real.sqrt (X:ℝ)⌉₊, Smooth7.rw ((n:ℝ)/X)

theorem root_upper : ∃ C > (0:ℝ), ∀ᶠ X : ℕ in atTop, ∀ (A : ℤ) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime) → (P.card:ℝ) ≤ sqrt X → Covers X A P →
    rootMass X A ≤ C * X * log (log X) / (log X)^2 := by
  obtain ⟨c, hc, he⟩ := RootTail7.upper_root 1 one_pos
  refine ⟨c, hc, ?_⟩
  filter_upwards [he] with X h
  intro A P hp hc hcov
  exact (RootTail7.upper_weighted (A := A) (X := X) (w := ⌈sqrt (X:ℝ)⌉₊)
    (fun n => Smooth7.rw ((n:ℝ)/X)) (fun _ _ => Smooth7.rw_le_one _)).trans
    (h A P hp (by simpa only [one_mul] using hc) hcov)

/-- Denominator in the fixed power of the logarithm. -/
def dmass (m : ℝ) : ℝ := m / 10240

/-- A finite exponent with slack for both the small and large-height branches. -/
def exponent (m c C K J U : ℝ) : ℝ :=
  max 1000 (2 * (C + (U + K + J) / dmass m) / c)

/-- From the two signed physical bounds to a fixed height exponent, paying a pooled error
of size `J X/L^4`. No *upper* bound for either alignment mass is assumed. -/
theorem scalar {X L H m c C K J U hi lo err S : ℝ}
    (hX : 0 < X) (hL : 1 ≤ L) (hl : 1 ≤ log L) (hH : 0 < H) (hm : 0 < m)
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hU : 0 ≤ U)
    (hhi : 1/160 ≤ hi) (hlo : 1/64 ≤ lo)
    (hmain : m*X*((c*log H - C*(1+log L))/L^2)*hi*lo + err - K*X*(1+log L)/L^2 ≤ S)
    (herr : -(J*X/L^4) ≤ err) (htail : S ≤ U*X*log L/L^2) :
    H ≤ L^(exponent m c C K J U) := by
  have hL' : 0 < L := by linarith
  have hL2 : 0 < L^2 := sq_pos_of_pos hL'
  have hl' : 0 ≤ log L := by linarith
  have hbase : 0 < X/L^2 := div_pos hX hL2
  have hdm : 0 < dmass m := div_pos hm (by norm_num)
  let gain := c*log H - C*(1+log L)
  have ha : dmass m ≤ m*hi*lo := by
    have hsub := mul_le_mul hhi hlo (by norm_num : (0:ℝ) ≤ 1/64) (by linarith : 0 ≤ hi)
    have hg := mul_le_mul_of_nonneg_left hsub hm.le
    dsimp [dmass]; linarith
  have hjl : J*X/L^4 ≤ J*X/L^2 := by
    apply div_le_div_of_nonneg_left (mul_nonneg hJ hX.le) hL2
    exact pow_le_pow_right₀ hL (by decide)
  have hh : m*hi*lo*gain - K*(1+log L)-J ≤ U*log L := by
    apply (mul_le_mul_iff_right₀ hbase).mp
    have ht' := hmain.trans htail
    have he' := (neg_le_neg hjl).trans herr
    dsimp [gain]
    ring_nf at ht' he' ⊢
    linarith only [ht', he']
  have htotal : dmass m * gain ≤ (U + K + J) * (1 + log L) := by
    by_cases hg : 0 ≤ gain
    · have h := mul_le_mul_of_nonneg_right ha hg
      linarith [mul_nonneg hJ hl']
    · exact (mul_nonpos_of_nonneg_of_nonpos hdm.le (le_of_not_ge hg)).trans (by positivity)
  have hbound : log H ≤ 2 * (C + (U+K+J)/dmass m) / c * log L := by
    have hr := (le_div_iff₀ hdm).2 (show gain*dmass m ≤ _ by simpa only [mul_comm gain] using htotal)
    rw [mul_comm (U + K + J), mul_div_assoc] at hr
    dsimp [gain] at hr
    have hl2 : 1+log L ≤ 2*log L := by linarith
    have hd : 0 ≤ C+(U+K+J)/dmass m := by positivity
    have hc1 : c * log H ≤ (C+(U+K+J)/dmass m) * (1+log L) := by linarith
    calc
      log H ≤ ((C+(U+K+J)/dmass m)*(2*log L))/c :=
        (le_div_iff₀ hc).mpr (by simpa only [mul_comm c] using hc1.trans (mul_le_mul_of_nonneg_left hl2 hd))
      _ = _ := by ring
  apply (log_le_log_iff hH (rpow_pos_of_pos hL' _)).mp
  rw [log_rpow hL']
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hl')

/-- The physical error and the structural baseline are required only in the regime where
height refinement is necessary (`(log X)^1000 ≤ H`); equality at the endpoints is harmless. -/
theorem heightLaw_of_large {c C K J : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hlarge : ∀ᶠ X : ℕ in atTop, ∀ (A u : ℤ) (v : ℕ), Marked X A u v →
      (log X)^1000 ≤ ht X u v →
      ∃ err : ℝ,
        Smooth7.mass*X*((c*log (ht X u v)-C*(1+log (log X)))/(log X)^2)*
          onMass X 0.39 0.40 A u v * onMass X 0.15 0.16 A u v + err -
            K*X*(1+log (log X))/(log X)^2 ≤ rootMass X A ∧
        -(J*X/(log X)^4) ≤ err) : CenterJoin28.HeightLaw := by
  obtain ⟨U,hU,hup⟩ := root_upper
  refine ⟨exponent Smooth7.mass c C K J U, ?_⟩
  have Hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hup, hlarge, Hlog.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp Hlog).eventually_ge_atTop 1, eventually_ge_atTop (1:ℕ)] with X ht h hl hl2 hX
  intro A P u v hp hk hcov hm
  by_cases hh : (log X)^1000 ≤ CenterJoin28.ht X u v
  · obtain ⟨e,he,herr⟩ := h A u v hm hh
    have hy : 0 < CenterJoin28.ht X u v := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left ..)
    exact scalar (by exact_mod_cast hX) hl hl2 hy Smooth7.mass_pos hc hC hK hJ hU.le
      hm.onHi hm.onLo he herr (ht A P hp hk hcov)
  · have hs : CenterJoin28.ht X u v ≤ (log X)^1000 := (lt_of_not_ge hh).le
    apply hs.trans
    calc
      (log (X:ℝ))^(1000:ℕ) = (log (X:ℝ))^(1000:ℝ) := by norm_num
      _ ≤ _ := rpow_le_rpow_of_exponent_le hl (le_max_left ..)

end
end HeightEnd16
