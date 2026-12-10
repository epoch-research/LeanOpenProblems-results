import Submission.E138.TaylorCoverGrid
import Submission.E138.ModPath

/-! # A finite schedule cover for a slowly sampled smooth observable

`eventually_cover` is the positive-natural denominator interface. The loss in
`k` is only in the Taylor remainder, not in the cardinal bound: the grid is
in coefficients of powers of `i * exp (-(s*k))`, not powers of `i`.
`Covers.short_return` reads the very same predictors on the canonical modular
points whenever the observable is torus-periodic.
-/

namespace E138.TaylorCover
noncomputable section
open Filter
open scoped ContDiff

/-- Each admissible lifted path admits one word predicting its bins to within
one, simultaneously on all slots, without deciding any threshold ties. -/
def Covers {m k : ℕ} (F : Vect m → ℝ) (s Δ : ℝ) (P : Finset (Fin k → ℤ)) : Prop :=
  ∀ (x v : Vect m), (∀ j, x j ∈ Set.Icc (0:ℝ) 1) →
    (∀ j, |v j| ≤ Real.exp (-(s*k))) →
    ∃ p ∈ P, ∀ i : Fin k, |⌊F (x + (i.val:ℝ) • v) / Δ⌋ - p i| ≤ 1

/-- The strict exponent gap pays even the `k^N` factor from the last slot.
The large-`k` threshold here is independent of `Q`. -/
private theorem eventual_error {m N : ℕ} {B s γ c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (hgap : 2*γ < (N:ℝ)*s) : ∀ᶠ k : ℕ in atTop, ∀ (Q : ℝ), 0 < Q →
    Q ≤ 2^(m+1)*Real.exp (γ*k) → B * ((k:ℝ)*Real.exp (-(s*k)))^N ≤ c/Q^2/2 := by
  let D : ℝ := 2^(m+1)
  have hD : 0 < D := by dsimp [D]; positivity
  filter_upwards [ModPath.eventually_price (2*B*D^2/c) N hgap] with k hk
  intro Q hQ hU
  have hprice : (2*B*D^2/c)*(k:ℝ)^N*Real.exp (2*γ*k) ≤ Real.exp ((N:ℝ)*s*k) := by
    apply le_trans _ hk.le
    gcongr; linarith
  have hq2 : Q^2 ≤ D^2 * Real.exp (2*γ*k) := calc
    Q^2 ≤ (D * Real.exp (γ*k))^2 := pow_le_pow_left₀ hQ.le hU _
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hscale : 2*B*(k:ℝ)^N*Q^2 ≤ c*Real.exp ((N:ℝ)*s*k) := calc
    _ ≤ 2*B*(k:ℝ)^N*(D^2 * Real.exp (2*γ*k)) := mul_le_mul_of_nonneg_left hq2 (by positivity)
    _ = ((2*B*D^2/c)*(k:ℝ)^N*Real.exp (2*γ*k))*c := by field_simp
    _ ≤ Real.exp ((N:ℝ)*s*k)*c := mul_le_mul_of_nonneg_right hprice hc.le
    _ = _ := mul_comm ..
  have he : (Real.exp (-(s*k)))^N = (Real.exp ((N:ℝ)*s*k))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply (le_div_iff₀ (sq_pos_of_pos hQ)).mpr
  rw [mul_pow, he]
  calc
    _ = (2*B*(k:ℝ)^N*Q^2)/Real.exp ((N:ℝ)*s*k) := by ring
    _ ≤ c := (div_le_iff₀ (Real.exp_pos _)).mpr hscale

/-- Natural cardinal bound for any positive *real* denominator, with only
`Q²` rounded up. (Such rounding is necessary if `Q` may approach zero.) -/
theorem eventually_cover_ceil {m : ℕ} {F : Vect m → ℝ} (hF : ContDiff ℝ ∞ F) (J : ℕ)
    {s γ c : ℝ} (hs : 0 < s) (hc : 0 < c) (hgap : 2*γ < ((J:ℝ)+1)*s) :
    ∃ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ (Q : ℝ), 0 < Q → Q ≤ 2^(m+1)*Real.exp (γ*k) →
      ∃ P : Finset (Fin k → ℤ), P.card ≤ C * ⌈Q^2⌉₊^(J+1) ∧ Covers F s (c/Q^2) P := by
  let L := J+1
  have hL : 0 < L := Nat.succ_pos _
  have hLc : (0:ℝ) < L := by exact_mod_cast hL
  obtain ⟨B, hB, happ⟩ := uniform_taylor hF J
  let R₀ : ℕ := ⌈2*(L:ℝ)*B/c⌉₊
  have hR₀ : 2*(L:ℝ)*B ≤ (R₀:ℝ)*c := (div_le_iff₀ hc).mp (Nat.le_ceil _)
  have hgap' : 2*γ < (L:ℝ)*s := by simpa [L] using hgap
  refine ⟨(2*R₀+1)^L, ?_⟩
  filter_upwards [ModPath.eventually_motion_bounds hs, eventual_error (m := m) hB hc hgap'] with k hm hk
  intro Q hQ hU
  let Δ := c/Q^2
  let M := ⌈Q^2⌉₊
  let R := R₀*M
  have hΔ : 0 < Δ := div_pos hc (sq_pos_of_pos hQ)
  have hM : 1 ≤ M := Nat.ceil_pos.mpr (sq_pos_of_pos hQ)
  have hR : B ≤ (R:ℝ) * pitch L Δ := calc
    B ≤ (R₀:ℝ)*c / (2*L) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hR₀])
    _ = ((R₀:ℝ)*Q^2)*pitch L Δ := by unfold pitch Δ; field_simp
    _ ≤ _ := by
      dsimp only [R]; rw [Nat.cast_mul]
      gcongr
      · unfold pitch; positivity
      · exact Nat.le_ceil _
  let σ := Real.exp (-(s*k))
  have hσ : 0 < σ := Real.exp_pos _
  let τ (i : Fin k) := (i.val:ℝ)*σ
  have htime (i : Fin k) : τ i ≤ (k:ℝ)*σ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hσ.le
  have hτ (i : Fin k) : τ i ∈ Set.Icc 0 1 :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hσ.le, (htime i).trans hm.2.2.le⟩
  refine ⟨polyWords L R τ Δ, ?_, fun x v hx hv => ?_⟩
  · calc
      _ ≤ (2*R+1)^L := card_polyWords ..
      _ ≤ ((2*R₀+1)*M)^L := by
        apply Nat.pow_le_pow_left
        calc 2*R+1 ≤ 2*R+M := Nat.add_le_add_left hM _
             _ = _ := by dsimp [R]; ring
      _ = (2*R₀+1)^L*M^L := mul_pow ..
  · let w := σ⁻¹ • v
    have hx' : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hx j).1]; exact (hx j).2)
    have hv' : ‖v‖ ≤ σ := (pi_norm_le_iff_of_nonneg hσ.le).mpr hv
    have hw : ‖w‖ ≤ 1 := calc
      ‖w‖ = σ⁻¹ * ‖v‖ := by simp [w, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
      _ ≤ σ⁻¹*σ := mul_le_mul_of_nonneg_left hv' (inv_pos.mpr hσ).le
      _ = 1 := inv_mul_cancel₀ hσ.ne'
    obtain ⟨a, ha, he⟩ := happ x w hx' hw
    apply polyWords_predict hL hΔ hτ (fun r => (ha r).trans hR)
    intro i
    have ht : τ i • w = (i.val:ℝ) • v := by
      dsimp only [τ, w]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hσ.ne', mul_one]
    rw [← ht]
    exact (he _ (hτ i)).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hτ i).1 (htime i) L) hB).trans (hk Q hQ hU))

/-- For positive natural `Q` no rounding of the cardinal bound is needed.
In particular the requested polynomial loss can be taken with exponent zero. -/
theorem eventually_cover {m : ℕ} {F : Vect m → ℝ} (hF : ContDiff ℝ ∞ F) (J : ℕ)
    {s γ c : ℝ} (hs : 0 < s) (hc : 0 < c) (hgap : 2*γ < ((J:ℝ)+1)*s) :
    ∃ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ (Q : ℕ), 0 < Q → (Q:ℝ) ≤ 2^(m+1)*Real.exp (γ*k) →
      ∃ P : Finset (Fin k → ℤ), P.card ≤ C * Q^(2*(J+1)) ∧ Covers F s (c/(Q:ℝ)^2) P := by
  obtain ⟨C, hC⟩ := eventually_cover_ceil hF J hs hc hgap
  refine ⟨C, ?_⟩
  filter_upwards [hC] with k hk
  intro Q hQ hU
  obtain ⟨P, hP, hcov⟩ := hk Q (by exact_mod_cast hQ) hU
  refine ⟨P, ?_, hcov⟩
  simpa only [← Nat.cast_pow, Nat.ceil_natCast, pow_mul] using hP

/-- An unrounded real-valued bound when the real denominator is at least one. -/
theorem eventually_cover_real {m : ℕ} {F : Vect m → ℝ} (hF : ContDiff ℝ ∞ F) (J : ℕ)
    {s γ c : ℝ} (hs : 0 < s) (hc : 0 < c) (hgap : 2*γ < ((J:ℝ)+1)*s) :
    ∃ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ (Q : ℝ), 1 ≤ Q → Q ≤ 2^(m+1)*Real.exp (γ*k) →
      ∃ P : Finset (Fin k → ℤ), (P.card:ℝ) ≤ C * Q^(2*(J+1)) ∧ Covers F s (c/Q^2) P := by
  obtain ⟨C, hC⟩ := eventually_cover_ceil hF J hs hc hgap
  refine ⟨C*2^(J+1), ?_⟩
  filter_upwards [hC] with k hk
  intro Q hQ hU
  obtain ⟨P, hP, hcov⟩ := hk Q (zero_lt_one.trans_le hQ) hU
  refine ⟨P, ?_, hcov⟩
  have hceil : (⌈Q^2⌉₊ : ℝ) ≤ 2*Q^2 := by
    linarith only [Nat.ceil_lt_add_one (sq_nonneg Q), one_le_pow₀ hQ (n := 2)]
  calc
    _ ≤ (C:ℝ)*(⌈Q^2⌉₊:ℝ)^(J+1) := by exact_mod_cast hP
    _ ≤ (C:ℝ)*(2*Q^2)^(J+1) := by gcongr
    _ = _ := by push_cast; rw [pow_mul, mul_pow]; ring

open ModPath

/-- Removing the signed wrap counts from the modular point does not affect
any periodic scalar observable. This lemma can be reused for a shared lift. -/
theorem point_eq_on_lift {m k : ℕ} {q : Fin m → ℕ} (hq : ∀ j, 0 < q j)
    {F : Vect m → ℝ} (hper : TorPeriodic F) {K x d : ℤ} {e : Fin m → ℤ}
    {w : Fin k → Fin m → ℤ} (hwrap : ∀ i j,
      site q K (x+(i.val:ℤ)*d) j = site q K x j + (i.val:ℤ)*e j - w i j * q j) (i : Fin k) :
    F (point q K (x+(i.val:ℤ)*d)) = F (point q K x + (i.val:ℝ) • (fun j => (e j:ℝ)/q j)) := by
  let y := point q K x + (i.val:ℝ) • (fun j => (e j:ℝ)/q j)
  have hpoint : point q K (x+(i.val:ℤ)*d) = (fun j => y j + ((-w i j : ℤ) : ℝ)) := by
    funext j
    simp only [y, point, hwrap, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_neg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hq' : (q j:ℝ) ≠ 0 := by exact_mod_cast (hq j).ne'
    field_simp; ring
  rw [hpoint]; exact hper y (fun j => -w i j)

/-- Use the predictor on a modular progression given a particular short lift
and its wrap equation (e.g. the ones used for the checksum). -/
theorem Covers.point_of_wrap {m k : ℕ} {q : Fin m → ℕ} {F : Vect m → ℝ} {s Δ : ℝ}
    {P : Finset (Fin k → ℤ)} (hP : Covers F s Δ P) (hper : TorPeriodic F)
    (hq : ∀ j, 0 < q j) {K x d : ℤ} {e : Fin m → ℤ} (he : SpeedLE q e (Real.exp (-(s*k))))
    {w : Fin k → Fin m → ℤ} (hwrap : ∀ i j,
      site q K (x+(i.val:ℤ)*d) j = site q K x j + (i.val:ℤ)*e j - w i j * q j) :
    ∃ p ∈ P, ∀ i : Fin k, |⌊F (point q K (x+(i.val:ℤ)*d)) / Δ⌋ - p i| ≤ 1 := by
  obtain ⟨p, hp, hh⟩ := hP (point q K x) (fun j => (e j:ℝ)/q j)
    (fun j => ⟨(point_mem_Ico q K x j).1, (point_mem_Ico q K x j).2.le⟩)
    (fun j => by simpa only [abs_div, abs_of_nonneg (Nat.cast_nonneg (q j) : (0:ℝ) ≤ q j)] using he j)
  exact ⟨p, hp, fun i => by rw [point_eq_on_lift hq hper hwrap]; exact hh i⟩

/-- Direct interface to `ModPath.Setup.short_return`. No choices of lifts or
wrap words are charged to the size of the scalar cover. -/
theorem Covers.short_return {m k : ℕ} {q : Fin m → ℕ} {F : Vect m → ℝ} {A γ s Δ : ℝ}
    {P : Finset (Fin k → ℤ)} (hP : Covers F s Δ P) (hper : TorPeriodic F)
    (h : Setup q k A γ s) {x d : ℤ} (hret : ¬ NoShort k.sqrt (coarseWord q k (sides s k) x d)) :
    ∃ p ∈ P, ∀ i : Fin k,
      |⌊F (point q (rectifier k) (x+(i.val:ℤ)*d)) / Δ⌋ - p i| ≤ 1 := by
  obtain ⟨_, _, he, _, _, _, hwrap⟩ := h.short_return hret
  exact hP.point_of_wrap hper (fun j => (h.prime j).pos) he hwrap

end
end E138.TaylorCover
