import Submission.Proof.Work26.ProbeEuler

/-! # Lower supply for the physical prime probe

All constants in the supply are absolute and are independent of the denominator, numerator,
and their fixed polylogarithmic height exponent. The only distribution input is `BVAt`.
-/
namespace Erdos970.RationalProbe
open Finset Filter

private lemma eventually_cut_le {a : ℝ} (ha : a < 1) : ∀ᶠ X : ℕ in atTop,
    16 * ⌊(X:ℝ)^a⌋₊ ≤ X := by
  have hg := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ), hg.eventually_ge_atTop 16] with X hX hg
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  change (16:ℝ) ≤ (X:ℝ)^(1-a) at hg
  have h : (16:ℝ)*(⌊(X:ℝ)^a⌋₊:ℕ) ≤ X := calc
    _ ≤ (X:ℝ)^(1-a) * (X:ℝ)^a := mul_le_mul hg (Nat.floor_le (Real.rpow_nonneg hx.le _))
          (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
    _ = X := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  exact_mod_cast h

private lemma support_spec {u b a n : ℤ} {v X z l h : ℕ} {S : Finset ℕ}
    (hz : z ≤ l)
    (hn : n ∈ LocalBrun6.support (pSites v u b X l h) (wSite v u b) (hits S a) S) :
    n ∈ Icc (1:ℤ) X ∧ ∃ t : ℕ, t.Prime ∧ z < t ∧ (v:ℤ)*n-u=b*t ∧
      ∀ p ∈ S, ¬ n ≡ a [ZMOD (p:ℤ)] := by
  obtain ⟨hsi,hndis,_⟩ := LocalBrun6.mem_support.mp hn
  obtain ⟨hi,t,ht,he⟩ := mem_filter.mp hsi
  obtain ⟨hth,hp⟩ := mem_filter.mp ht
  exact ⟨hi,t,hp,hz.trans_lt (mem_Ioc.mp hth).1,he,fun p hs hp =>
    Finset.disjoint_left.mp hndis hs (mem_filter.mpr ⟨hs,hp⟩)⟩

/-- Actual signed-prime supply from all small rows. -/
theorem eventually_supply (K : ℕ) {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1/10000000)
    (hbv : ∀ᶠ X : ℕ in atTop, BVAt (K+1) X) : ∀ᶠ X : ℕ in atTop,
    ∀ (v : ℕ) (u a : ℤ) (S : Finset ℕ), 0 < v → IsCoprime u (v:ℤ) →
    (v:ℝ) ≤ (Real.log X)^K → |(u:ℝ)| ≤ (X:ℝ)*(Real.log X)^K →
    S ⊆ smallOff ⌊(X:ℝ)^α⌋₊ v u a → Supply X ⌊(X:ℝ)^α⌋₊ v u a S := by
  filter_upwards [hbv, eventually_ge_atTop (32:ℕ), LocalBrun6.eventually_small_cut ha ha',
    eventually_cut_le (a := α) (by linarith),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2,
    LocalBrun6.eventually_log_weight (K+1:ℕ),
    LocalBrun6.eventually_lower_of_rows (α:=ℤ) (show 0 < (1/16:ℝ) by norm_num)
      (show 0 < Real.exp (-6)/3 by positivity)] with X hbv hX hcut haway hlog hweight hlow
  intro v u a S hv hu hden hnum hS
  classical
  let z := ⌊(X:ℝ)^α⌋₊
  let D := LocalBrun6.localLevel z
  change 2 ≤ Real.log X at hlog
  change 16*z ≤ X at haway
  have hzX : z ≤ X := by omega
  have hv' : 1 ≤ (v:ℝ) := by exact_mod_cast hv
  have hφ : 0 < (v.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hv
  have hφ' : (v.totient:ℝ) ≤ v := by exact_mod_cast Nat.totient_le v
  have hL : 0 < Real.log X := by linarith
  have hD : 0 < D := by simp only [D, LocalBrun6.localLevel]; positivity
  obtain ⟨b,l,h,hb,hlh,hwid,hav,hcap,hwin⟩ := exists_signed_window X v (mult v u a) u hX hv
    (one_le_mult ..) (mult_le_two ..)
  have hbk := signed_mult_ne_zero hb
  have hzlo : z ≤ l := by
    have hh := Nat.mul_le_mul_right X (show 1 ≤ v from hv)
    simp only [one_mul] at hh
    omega
  have hcap' : (h:ℝ) ≤ (X:ℝ)*(Real.log X)^(K+1) := by
    have hu' : (u.natAbs:ℝ) = |(u:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
    calc
      (h:ℝ) ≤ (v:ℝ)*X+u.natAbs := by exact_mod_cast hcap
      _ ≤ (Real.log X)^K*X + (X:ℝ)*(Real.log X)^K := by rw [hu']; gcongr
      _ ≤ (X:ℝ)*(Real.log X)^(K+1) := by
        rw [pow_succ]; nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg X : 0 ≤ (X:ℝ)) (pow_nonneg hL.le K)) (sub_nonneg.mpr hlog)]
  have hvK := hden.trans (pow_le_pow_right₀ (le_trans (by norm_num) hlog) (Nat.le_succ K))
  obtain ⟨err,herr,hsum,hrows⟩ := exists_row_error hv hu hS hb hwin (hbv v D l h hv hD hvK hcut.2.1 hlh hcap')
  let mθ := ((h:ℝ)-l)/v.totient
  have hm : (X:ℝ)*((v:ℝ)/v.totient)/16 ≤ mθ := by
    have hh : (v:ℝ)*X ≤ 16*((h:ℝ)-l) := by exact_mod_cast hwid
    dsimp only [mθ]
    calc _ = ((v:ℝ)*X/16)/v.totient := by ring
         _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hφ.le
  have hm' : (1/16:ℝ)*X ≤ mθ := by
    have hh := (one_le_div hφ).mpr hφ'
    apply le_trans _ hm
    nlinarith only [mul_nonneg (Nat.cast_nonneg X : 0 ≤ (X:ℝ)) (sub_nonneg.mpr hh)]
  have hweighted (n : ℤ) (hn : n ∈ pSites v u b X l h) :
      0 ≤ wSite v u b n ∧ wSite v u b n ≤ 2*Real.log X := by
    obtain ⟨_,t,ht,he⟩ := mem_filter.mp hn
    obtain ⟨ht,hpr⟩ := mem_filter.mp ht
    have htl : (t:ℝ) ≤ h := by exact_mod_cast (mem_Ioc.mp ht).2
    rw [wSite_eq hbk he]
    exact ⟨Real.log_nonneg (by exact_mod_cast hpr.one_lt.le), hweight t (by
      simpa only [Real.rpow_natCast] using htl.trans hcap')⟩
  have hV := volume_lb hcut.1 hzX hS
  have hVn : 0 ≤ LocalBrun6.volume (g v) S := le_trans (by positivity) hV
  have hSurv := hlow (pSites v u b X l h) (wSite v u b) (hits S a) S (g v) err mθ z D
    (fun _ hp => smallOff_prime (hS hp)) (fun _ hp => smallOff_le (hS hp))
    (fun n hn => (hweighted n hn).1) (fun _ hp => (smallOff_g_bounds (hS hp)).1)
    (fun _ hp => (smallOff_g_bounds (hS hp)).2.1) (fun _ hp => (smallOff_g_bounds (hS hp)).2.2)
    herr hrows hm' hV le_rfl hsum
  let B := LocalBrun6.support (pSites v u b X l h) (wSite v u b) (hits S a) S
  have hcard : (mθ*LocalBrun6.volume (g v) S/4)/(2*Real.log X) ≤ (B.card:ℝ) :=
    LocalBrun6.le_card_support _ _ _ _ (by positivity) (fun n hn => (hweighted n hn).1)
      (fun n hn => (hweighted n (LocalBrun6.mem_support.mp hn).1).2) hSurv
  obtain ⟨sig,hsig,he⟩ : ∃ s:ℤ, (s=1 ∨ s=(-1:ℤ)) ∧ b=s*mult v u a := by
    rcases hb with rfl|rfl
    · exact ⟨1,Or.inl rfl,by simp⟩
    · exact ⟨-1,Or.inr rfl,by simp⟩
  refine ⟨sig,B,hsig,fun _ hn => (support_spec hzlo hn).1, fun _ hn => ?_, ?_⟩
  · simpa only [he] using (support_spec hzlo hn).2
  calc _ = ((X*((v:ℝ)/v.totient)/16)*LocalBrun6.volume (g v) S/4)/(2*Real.log X) := by unfold scale; ring
       _ ≤ _ := (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm hVn) (by norm_num)) (by positivity)).trans hcard

end Erdos970.RationalProbe
