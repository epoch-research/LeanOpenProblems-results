import Submission.Wire713.StableToSeed
import Submission.Wire713.PatternFree
import Submission.Wire713.PlanePeak

/-! # From ordinary cleaning and quotient lifting to an oscillating extremal number

This module orders the choices of parameters. First choose the distortion `τ` from
`stable_to_seed`, then `δ`, then a single integer `r`, and only then the order
of the ordinary host. In particular, `M` and the coefficient of the failed-wedge
error may depend arbitrarily on `r`. No uniformity in the fixed-pattern asymptotics
or in the individual pure-power equivalent is used.
-/

namespace Wire713
open Filter SimpleGraph

namespace Endgame

open scoped Classical in
/-- The output of ordinary cleaning, only on vertex types `Fin n`. -/
def CleanRows : Prop := ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ, 100 ≤ r → ∃ M : ℕ, ∃ W : ℝ,
  ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (X r).Free G → ∃ H ≤ G,
    (∀ x y, H.Adj x y → (partners H M x y).card ≤ t r) ∧
    (failedWedges H M : ℝ) ≤ W * (n : ℝ) * Real.sqrt n ∧
    (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + K * Real.sqrt (r+1) * (n : ℝ) * Real.sqrt n

/-- Lifting from the induced family provided by `stable_to_seed`. -/
def LiftsSeeds : Prop := ∀ {n r : ℕ}, 100 ≤ r → ∀ {G : SimpleGraph (Fin n)} {d τ : ℝ}
  (B : StableBags G d (s r) τ) {S : Set B.centers}, B.SeedOn S (10*budget r) → (X r) ⊑ G

/-- For fixed cleanup and distortion constants take a square parameter `r = k²`.
This gives a row where the cleaning coefficient `O(√(r+1))` is small compared
to the peak coefficient `r/2`. -/
private theorem choose_row {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ r : ℕ, 100 ≤ r ∧ 1 ≤ δ * (s r : ℝ) ∧
      (t r : ℝ) ≤ (1+δ^10)*(s r : ℝ) ∧ 4*K*Real.sqrt (r+1) ≤ δ^10*(r:ℝ) := by
  have hε : 0 < δ^10 := pow_pos hδ _
  obtain ⟨k, hk⟩ := exists_nat_gt (max 100 (max (1/δ) ((8*K+1)/δ^10)))
  obtain ⟨hk100, hk'⟩ := max_lt_iff.mp hk
  obtain ⟨hkδ, hkK⟩ := max_lt_iff.mp hk'
  have hkpos : 0 < (k:ℝ) := by linarith only [hk100]
  have hklarge : 1 < (k:ℝ) := by linarith only [hk100]
  have hk2 : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith only [mul_nonneg hkpos.le (sub_nonneg.mpr hklarge.le)]
  have hk4 : (k:ℝ)^2 ≤ ((k:ℝ)^2)^2 := by
    have h := hklarge.le.trans hk2
    nlinarith only [mul_nonneg (sq_nonneg (k:ℝ)) (sub_nonneg.mpr h)]
  let r := k^2
  have hr : 100 ≤ r := by
    change 100 ≤ k^2
    exact_mod_cast (le_trans hk100.le hk2)
  have hs : (s r : ℝ) = ((k:ℝ)^2)^2 := by simp [s, r]
  have ht : (t r : ℝ) ≤ (s r : ℝ) + (r : ℝ) := by
    exact_mod_cast Nat.sub_le (s r + r) 1
  have hkr : (r:ℝ) = (k:ℝ)^2 := by simp [r]
  have hs' : ((s r : ℕ) : ℝ) = (r:ℝ)^2 := by simp [s]
  have hkK' := (div_lt_iff₀ hε).mp hkK
  have hkδ' := (div_lt_iff₀ hδ).mp hkδ
  have hδr : 1 ≤ δ^10 * (r:ℝ) := by
    rw [hkr]; nlinarith only [hkK',hK,mul_le_mul_of_nonneg_left hk2 hε.le]
  have hsqrt : Real.sqrt ((r:ℝ)+1) ≤ 2*(k:ℝ) := by
    rw [hkr, Real.sqrt_le_iff]; constructor
    · positivity
    · nlinarith only [hklarge, hk2]
  refine ⟨r,hr,?_,?_,?_⟩
  · rw [hs]; nlinarith only [hkδ',mul_le_mul_of_nonneg_left (hk2.trans hk4) hδ.le]
  · apply ht.trans
    rw [hs']; nlinarith only [mul_le_mul_of_nonneg_right hδr (Nat.cast_nonneg r : 0 ≤ (r:ℝ))]
  · calc
      4*K*Real.sqrt ((r:ℝ)+1) ≤ 4*K*(2*k) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ ≤ _ := by rw [hkr]; nlinarith only [mul_le_mul_of_nonneg_right hkK'.le hkpos.le, hkpos]

/-- At fixed `r`, the scale `d = r √n` eventually absorbs all fixed thresholds,
including `W n √n` failed wedges. -/
private theorem eventually_ready {r M : ℕ} {τ δ W : ℝ} (hr : 0 < r) (hτ : 0 < τ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 1 ≤ δ * ((r:ℝ)*Real.sqrt n) ∧
      (M:ℝ) < ((r:ℝ)*Real.sqrt n)/4 ∧ (s r:ℝ) ≤ τ*((r:ℝ)*Real.sqrt n)/10 ∧
      W * (n:ℝ) * Real.sqrt n ≤ δ^10 * (n:ℝ) * ((r:ℝ)*Real.sqrt n)^2 := by
  have hroot : Tendsto (fun n:ℕ ↦ Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n:ℕ ↦ (r:ℝ)*Real.sqrt n) atTop atTop := hroot.const_mul_atTop (Nat.cast_pos.mpr hr)
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hwr := hroot.const_mul_atTop (show 0 < δ^10 * (r:ℝ)^2 by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ), (hd.const_mul_atTop hδ).eventually_ge_atTop 1,
    hd.eventually_gt_atTop (4*(M:ℝ)), (hd.const_mul_atTop hτ).eventually_ge_atTop (10*(s r:ℝ)),
    hwr.eventually_ge_atTop W] with n hn hδd hM hs hW
  refine ⟨hn,hδd,by linarith only [hM],by linarith only [hs],?_⟩
  calc
    _ = W * ((n : ℝ) * Real.sqrt n) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hW (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _))).trans_eq (by ring)

open scoped Classical in
/-- A single fixed row has a strict midpoint gap, even though the two constants
`M, W` in its cleaning certificate need not be bounded as `r` grows. -/
theorem midpoint_gap_of_clean_seed (hc : CleanRows) (hl : LiftsSeeds) :
    ∃ r : ℕ, 100 ≤ r ∧ ∃ b : ℝ, b < Real.sqrt (s r : ℝ) / 2 ∧
      ∀ᶠ j : ℕ in atTop, (extremalNumber (2*s r*4^j) (X r) : ℝ) ≤
        b * ((2*s r*4^j : ℕ) : ℝ)^(3/2 : ℝ) := by
  obtain ⟨K,hK,hclean⟩ := hc
  obtain ⟨τ₀,h₀,hseed⟩ := stable_to_seed.{0}
  let τ := min τ₀ (1/100:ℝ)
  let δ := τ^2/1000
  have hτ : 0 < τ := lt_min h₀ (by norm_num)
  have hτmax : τ ≤ 1/100 := min_le_right ..
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδmax : δ ≤ 1 := by
    dsimp only [δ]; nlinarith only [mul_nonneg hτ.le (show 0 ≤ 1-τ by linarith only [hτmax]),hτmax]
  have hεpos : 0 < δ^10 := pow_pos hδ _
  have hεmax : δ^10 ≤ 1 := pow_le_one₀ hδ.le hδmax
  obtain ⟨r,hr,hslarge,htcap,hcost⟩ := choose_row hK hδ
  have hrpos : 0 < r := by omega
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hrpos
  have hspos : 0 < s r := pow_pos hrpos 2
  have hroot : Real.sqrt (s r : ℝ) = (r:ℝ) := by simp [s, Real.sqrt_sq (Nat.cast_nonneg r)]
  obtain ⟨M,W,hclean⟩ := hclean r hr
  obtain ⟨N,hseed⟩ := hseed τ hτ le_rfl (10*budget r)
  let b : ℝ := (1-δ^10/2)*(r:ℝ)/2
  have hb : b < Real.sqrt (s r : ℝ) / 2 := by
    rw [hroot]; dsimp only [b]; nlinarith only [mul_pos hεpos hr']
  have hb0 : 0 ≤ b := by
    dsimp only [b]; exact div_nonneg (mul_nonneg (by linarith only [hεmax]) hr'.le) (by norm_num)
  refine ⟨r,hr,b,hb,?_⟩
  let n (j:ℕ) := 2*s r*4^j
  have hn : Tendsto n atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4:ℕ))).const_mul_atTop' (Nat.mul_pos (by decide) hspos)
  filter_upwards [hn.eventually hclean, hn.eventually (eventually_ready (M := M) (W := W) hrpos hτ hδ),
    eventually_ge_atTop N] with j hclean hready hj
  obtain ⟨hnpos,hdlarge,hM,hdiag,hfail⟩ := hready
  let d := (r:ℝ)*Real.sqrt (n j)
  have hnpos' : 0 < (n j:ℝ) := Nat.cast_pos.mpr hnpos
  have hd : 0 < d := mul_pos hr' (Real.sqrt_pos.mpr hnpos')
  have hscl : d^2 = (s r:ℝ)*(n j:ℝ) := by
    dsimp only [d]; rw [mul_pow,Real.sq_sqrt hnpos'.le]; simp [s]
  change (extremalNumber (n j) (X r) : ℝ) ≤ b*(n j:ℝ)^(3/2:ℝ)
  apply (show (extremalNumber (n j) (X r) : ℝ) ≤ b*(n j:ℝ)^(3/2:ℝ) ↔ _ from
    by simpa only [Fintype.card_fin] using (extremalNumber_le_iff_of_nonneg (V := Fin (n j))
      (X r) (mul_nonneg hb0 (Real.rpow_nonneg hnpos'.le (3/2:ℝ))))).mpr
  intro G dec hfree
  obtain rfl : dec = Classical.decRel G.Adj := Subsingleton.elim ..
  obtain ⟨H,hHG,hpartners,hw,hcost'⟩ := hclean G hfree
  by_contra! hmany
  have he : (1-δ^10)*(n j:ℝ)*d ≤ 2*(H.edgeFinset.card:ℝ) := by
    rw [rpow_three_halves_eq_mul_sqrt _ hnpos'.le] at hmany
    dsimp only [d,b] at hmany ⊢
    nlinarith only [hmany,hcost',mul_le_mul_of_nonneg_right hcost (mul_nonneg hnpos'.le (Real.sqrt_nonneg (n j : ℝ)))]
  have hord : Fintype.card (Fin (n j)) = s r * 2 * 4^j := by rw [Fintype.card_fin]; dsimp only [n]; ac_rfl
  obtain ⟨B,S,R⟩ := hseed H M (s r) j hj hord (by simpa only [Fintype.card_fin] using hnpos') hd
    (Nat.cast_pos.mpr hspos) (by simpa only [Fintype.card_fin] using hscl) hδ le_rfl hdlarge hslarge
    hM hdiag (by simpa only [Fintype.card_fin] using he)
    (fun x y hxy ↦ (Nat.cast_le.mpr (hpartners x y hxy)).trans htcap)
    (by simpa only [Fintype.card_fin] using hw.trans hfail)
  exact hfree ((hl hr B R).trans (IsContained.of_le hHG))

open scoped Classical in
/-- Consumer of the two concrete certificates. The conclusion is the literal
negation requested in `Submission.Spec` and does not use that module. -/
theorem disproof_of_clean_seed (hc : CleanRows) (hl : LiftsSeeds) :
    ¬ (∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop (fun n:ℕ ↦ (extremalNumber n G : ℝ))
          (fun n ↦ c*(n:ℝ)^α)) := by
  obtain ⟨r,hr,b,hb,he⟩ := midpoint_gap_of_clean_seed hc hl
  have hr' : 10 ≤ r := by omega
  apply not_parts_i_of_midpoint_gap (X r) (X_isBipartite _) (two_le_X_edges hr') (s := s r)
    (pow_pos (by omega : 0 < r) 2) (fun _ _ ↦ X_free_affineBlow hr') hb he.frequently

end Endgame
end Wire713
