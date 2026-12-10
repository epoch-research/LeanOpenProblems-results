import Submission.FrameLower713Limits
import Submission.Gap713

/-! # Orders of extremal graphs for the two-element family `{C₄, J}`

This module is a separate extremal result: both forbidden graphs are essential
in its upper bounds. It is not a proof about `extremalNumber n J` alone.
-/
noncomputable section
open SimpleGraph Filter Finset Topology Asymptotics
open DesignTrim713 QuadrangleLatin713 FrameLower713 Fano713 LatinStability713
open scoped Classical
namespace FamilyPhase713
/-- Scale halfway in the logarithmic gap between consecutive characteristic-two plane orders. -/
def mid (k : ℕ) := 2 * nVerts k

theorem tendsto_mid : Tendsto mid atTop atTop := by
  apply tendsto_atTop_mono (f:=nVerts) _ tendsto_nVerts
  intro k; simp [mid]; omega

theorem scale_mid (k : ℕ) : scale (Fin (mid k)) = Real.sqrt 2 * (2:ℝ)^k := by
  rw [scale, orderR, Fintype.card_fin, mid, nVerts, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq (by positivity)]

/-- No degree within 10% of the square-root scale can be within 10% of a power of two. -/
theorem mid_gap (k j D : ℕ)
    (h1 : (9/10:ℝ) < (D:ℝ) / scale (Fin (mid k)))
    (h2 : (D:ℝ) / scale (Fin (mid k)) < (11/10:ℝ)) :
    ¬ |(D : ℝ) / (2:ℝ)^j - 1| ≤ 1/10 := by
  intro he
  rw [scale_mid] at h1 h2
  have hp : (0:ℝ) < Real.sqrt 2 * 2^k := by positivity
  have hlo := (lt_div_iff₀ hp).mp h1
  have hup := (div_lt_iff₀ hp).mp h2
  have hj : (0:ℝ) < (2 : ℝ)^j := by positivity
  obtain ⟨h3,h4⟩ := abs_le.mp he
  have h5 : (9/10:ℝ)*2^j ≤ D := (le_div_iff₀ hj).mp (by linarith)
  have h6 : (D:ℝ) ≤ (11/10:ℝ)*2^j := (div_le_iff₀ hj).mp (by linarith)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp2 := Real.sqrt_nonneg (2:ℝ)
  by_cases hjk : j ≤ k
  · have h7 : (11/10:ℝ)*2^j ≤ (11/10:ℝ)*2^k := by gcongr; norm_num
    have h8 : (11/10:ℝ) * 2^k < ((9/10:ℝ)*Real.sqrt 2)*2^k := by
      apply mul_lt_mul_of_pos_right _ (by positivity); nlinarith
    linarith
  · have h7 : (9/10:ℝ)*(2^k*2) ≤ (9/10:ℝ)*2^j := by
      rw [← pow_succ]; gcongr <;> norm_num; omega
    have h8 : ((11/10:ℝ)*Real.sqrt 2)*2^k < ((9/10:ℝ)*2)*2^k := by
      apply mul_lt_mul_of_pos_right _ (by positivity); nlinarith
    linarith

/-- For near-extremal graphs the intercalate count divided by the cube of the
padded number of rows is close to one from below. -/
theorem eventually_latin {W : ℕ → Type*} [∀ i, Fintype (W i)]
    (G : (i : ℕ) → SimpleGraph (W i)) {D : ℕ → ℕ} (hl : ∀ i, Linear (G i))
    (hdeg : ∀ i, (G i).maxDegree ≤ D i)
    (hn : Tendsto (fun i ↦ Fintype.card (W i)) atTop atTop)
    (hd : Tendsto (fun i ↦ (D i : ℝ) / scale (W i)) atTop (𝓝 1))
    (hg : Tendsto (fun i ↦ goodFraction (G i)) atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ A : PartialLatin (Fin (D i)), (1-ε)*(D i:ℝ)^3 ≤ A.intercalateCount := by
  have ht := hg.div (hd.pow 6) (by norm_num : (1:ℝ)^6 ≠ 0)
  have ht' : Tendsto (fun i ↦ goodFraction (G i) / ((D i : ℝ) / scale (W i))^6) atTop (𝓝 1) := by
    simpa only [Pi.div_def,one_pow, div_one] using ht
  filter_upwards [ht'.eventually_const_lt (by linarith : 1-ε < 1), hn.eventually_gt_atTop 0,
    hd.eventually_const_lt (by norm_num : (0:ℝ) < 1)] with i hρ hi hpos
  have hs : 0 < scale (W i) := Real.sqrt_pos.mpr (by exact_mod_cast hi)
  have hD : 0 < (D i:ℝ) := by have := (lt_div_iff₀ hs).mp hpos; linarith
  obtain ⟨A, hA⟩ := exists_partialLatin_of_maxDegree _ (hl i) (hdeg i)
  refine ⟨A, ?_⟩
  have hA' : (goodCount (G i):ℝ) ≤ orderR (W i)*(D i:ℝ)^3*A.intercalateCount := by exact_mod_cast hA
  have hpwr : (0:ℝ) < ((D i:ℝ) / scale (W i)) ^ 6 := by positivity
  change 1-ε < goodFraction (G i) / _ at hρ
  rw [lt_div_iff₀ hpwr, goodFraction, lt_div_iff₀ (by positivity)] at hρ
  rw [← scale_sq (W i)] at hA' hρ
  have hx : (1-ε)*(D i:ℝ)^6 * scale (W i)^2 ≤ (goodCount (G i) : ℝ) := by
    apply le_of_lt; convert hρ using 1; field_simp
  apply le_of_mul_le_mul_left (a := scale (W i)^2 * (D i:ℝ)^3) _ (by positivity)
  linarith only [hx,hA']

/-- Stability precludes a sequence of midpoint extremizers approaching coefficient 1/2. -/
theorem no_peak_at_mid {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (G : (i : ℕ) → SimpleGraph (Fin (mid (φ i)))) (hlin : ∀ i, Linear (G i))
    (hJ : ∀ i, J.Free (G i)) : ¬ Tendsto (fun i ↦ edgeDensity (G i)) atTop (𝓝 (1/2)) := by
  intro hh
  have hn : Tendsto (fun i ↦ Fintype.card (Fin (mid (φ i)))) atTop atTop := by
    simpa [Function.comp_def] using tendsto_mid.comp hφ
  obtain ⟨H, D, M, hp, hd, hm, _⟩ := highDensity_trim G hlin hn hh
  have hj' i : J.Free (H i) := fun hf ↦ hJ i (hf.mono_right (hp i).1)
  have hg := tendsto_goodFraction H (fun i ↦ (hp i).2.1) hj' (fun i ↦ (hp i).2.2.1) hn hd (by
    convert hm using 1; ext i; rw [(hp i).2.2.2])
  obtain ⟨ε,hε,hstable⟩ := stability (1/10) (by norm_num)
  have hA := eventually_latin H (fun i ↦ (hp i).2.1) (fun i ↦ (hp i).2.2.1) hn hd hg hε
  obtain ⟨i, ⟨A, ha⟩, h₁, h₂⟩ := (hA.and ((hd.eventually_const_lt (by norm_num : (9/10:ℝ)<1)).and
    (hd.eventually_lt_const (by norm_num : (1:ℝ)<11/10)))).exists
  have hD : 0 < D i := by
    by_contra! hz; have := Nat.eq_zero_of_le_zero hz; simp [this] at h₁; linarith
  obtain ⟨j,hj⟩ := hstable _ hD A ha
  exact mid_gap _ _ _ h₁ h₂ hj

end FamilyPhase713
#print axioms FamilyPhase713.no_peak_at_mid
