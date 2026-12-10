import Submission.E773.GapEnergy4

/-! # Simultaneous arithmetic room for the finite square-trade inverse

The integral parameter `⌈Y^s⌉` grows along *every* fixed positive power. On
prime-rich dyads it simultaneously controls the palette loss, the logarithm,
and divisor counts throughout the physical window, including all products of
two complementary moduli (`Y^8 ≤ Y^100`). This packages subpower hypotheses
separately from power-sized height requirements. -/
noncomputable section
namespace E773.FrontReady4
open Filter

/-- A common finite antecedent for the front end. The fourth-power bound is
strong enough both for repeated gap values and for unions of quartic fibers. -/
structure Ready (Y K : ℕ) : Prop where
  hY : 5 ≤ Y
  hK : 2 ≤ K
  palette_room : Y ≤ K * (palette Y).card
  log_room : 1024 + 64 * Real.log (Y:ℝ) ≤ (K:ℝ)
  divisor_room : ∀ n : ℕ, n ≤ 16 * rootN Y → 1024 * (n.divisors.card + 1)^4 ≤ K

private lemma le_fourth (n : ℕ) : n^2 ≤ (n+1)^4 := by
  calc n^2 ≤ (n+1)^2 := Nat.pow_le_pow_left (Nat.le_succ _) _
       _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

lemma Ready.weak_tau {Y K : ℕ} (h : Ready Y K) (n : ℕ) (hn : n ≤ 2*rootN Y) :
    4*(n.divisors.card:ℝ)^2 ≤ (K:ℝ) := by
  exact_mod_cast (Nat.mul_le_mul (by decide : 4≤1024) (le_fourth _)).trans
    (h.divisor_room n (by omega))

lemma Ready.gap_mult {Y K : ℕ} (h : Ready Y K) (n : ℕ) (hn : n ≤ 16*rootN Y) :
    8*n.divisors.card^2 ≤ K :=
  (Nat.mul_le_mul (by decide : 8≤1024) (le_fourth _)).trans (h.divisor_room n hn)

lemma Ready.rarity {Y K : ℕ} (h : Ready Y K) (n : ℕ) (hn : n ≤ Y^8) :
    102*n.divisors.card^4 ≤ K := by
  have hN : Y^8 ≤ rootN Y := Nat.pow_le_pow_right (by have := h.hY; omega) (by decide)
  exact (Nat.mul_le_mul (by decide : 102≤1024) (Nat.pow_le_pow_left (Nat.le_succ _) _)).trans
    (h.divisor_room n (by omega))

lemma Ready.tau {Y K : ℕ} (h : Ready Y K) (n : ℕ) (hn : n ≤ 16*rootN Y) :
    n.divisors.card ≤ K := by
  have a := h.gap_mult n hn; have := Nat.le_pow (by decide : 0<2) (a:=n.divisors.card); omega

lemma Ready.log {Y K : ℕ} (h : Ready Y K) : 3+Real.log (Y:ℝ) ≤ (K:ℝ) := by
  have hY : (1:ℝ)≤Y := by exact_mod_cast (show 1≤Y by have := h.hY; omega)
  linarith only [h.log_room,Real.log_nonneg hY]

private theorem div_budget {s : ℝ} (hs : 0<s) : ∀ᶠ Y : ℕ in atTop,
    ∀ n : ℕ, n ≤ 16*rootN Y → 1024*(n.divisors.card+1)^4 ≤ ⌈(Y:ℝ)^s⌉₊ := by
  have hr : 0<s/8 := by positivity
  have htwo : Tendsto (fun Y : ℕ => Y^2) atTop atTop := tendsto_pow_atTop (by decide)
  have ht := htwo.eventually (GapEnergy.eventual_tau (s/8) hr)
  have ho := ((tendsto_rpow_atTop (half_pos hs)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 65536
  filter_upwards [ht,ho,eventually_ge_atTop (16:ℕ)] with Y ht ho hy n hn
  change 65536 ≤ (Y:ℝ)^(s/2) at ho
  have hY0 : 1 ≤ (Y:ℝ) := by exact_mod_cast (show 1≤Y by omega)
  have hYpos : 0<(Y:ℝ) := lt_of_lt_of_le zero_lt_one hY0
  have hN16 : 16 ≤ rootN Y := hy.trans (Nat.le_pow (by decide))
  have hscale : rootN (Y^2) = (rootN Y)^2 := by simp only [rootN,←pow_mul]
  have hb : 16*rootN Y ≤ 2*rootN (Y^2) := by
    rw [hscale]; nlinarith only [Nat.mul_le_mul_right (rootN Y) hN16]
  let t : ℝ := (Y:ℝ)^(s/4)
  have hd : 4*(n.divisors.card:ℝ)^2 ≤ t := by
    have h := ht n (hn.trans hb); rw [Nat.cast_pow,←Real.rpow_natCast_mul hYpos.le] at h
    convert h using 2; simp; ring
  have ht1 : 1≤t := Real.one_le_rpow hY0 (by positivity)
  have ht2 : t^2 = (Y:ℝ)^(s/2) := by
    rw [show t^2=(Y:ℝ)^((s/4)*(2:ℕ)) from (Real.rpow_mul_natCast hYpos.le _ _).symm]; congr 1; norm_num; ring
  have ht4 : ((Y:ℝ)^(s/2))^2 = (Y:ℝ)^s := by
    rw [←Real.rpow_mul_natCast hYpos.le]; congr 1; norm_num
  have hsquare : ((n.divisors.card:ℝ)+1)^2 ≤ 8*t := by
    nlinarith only [ht1,hd,sq_nonneg ((n.divisors.card:ℝ)-1)]
  have hp : ((n.divisors.card:ℝ)+1)^4 ≤ 64*(Y:ℝ)^(s/2) := by
    have h := pow_le_pow_left₀ (sq_nonneg _) hsquare 2
    rw [←ht2]; nlinarith only [h]
  have hfinal : 1024*((n.divisors.card:ℝ)+1)^4 ≤ (Y:ℝ)^s := by
    rw [←ht4]; nlinarith only [mul_le_mul_of_nonneg_right ho (Real.rpow_nonneg hYpos.le (s/2)),hp]
  exact_mod_cast hfinal.trans (Nat.le_ceil _)

/-- Definitionally `InverseBudget.Admissible l Ready` for the actual
`InverseBudget.atPower`, with the same `K` in every field. -/
theorem admissible {l : Filter ℕ} (hl : l ≤ atTop)
    (hrich : ∀ᶠ Y : ℕ in l, (Y:ℝ) ≤ 64*Real.log (Y:ℝ)*((palette Y).card:ℝ)) :
    ∀ s : ℝ, 0<s → ∀ᶠ Y : ℕ in l, Ready Y ⌈(Y:ℝ)^s⌉₊ := by
  intro s hs
  have hlog := ((isLittleO_log_rpow_atTop hs).bound (show (0:ℝ)<(128:ℝ)⁻¹ by positivity)).natCast_atTop
  have hbig := ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2048
  filter_upwards [hlog.filter_mono hl,hbig.filter_mono hl,hrich,(div_budget hs).filter_mono hl,
    (eventually_ge_atTop (5:ℕ)).filter_mono hl] with Y hlog hbig hp ht hy
  change (2048:ℝ)≤(Y:ℝ)^s at hbig
  have hc := Nat.le_ceil ((Y:ℝ)^s)
  have hk : (1024:ℝ)+64*Real.log (Y:ℝ) ≤ ⌈(Y:ℝ)^s⌉₊ := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg Y) _)] at hlog
    linarith [le_abs_self (Real.log (Y:ℝ))]
  refine ⟨hy,?_,?_,hk,ht⟩
  · exact_mod_cast (show (2:ℝ)≤⌈(Y:ℝ)^s⌉₊ by linarith only [hc,hbig])
  · exact_mod_cast hp.trans (mul_le_mul_of_nonneg_right (by linarith only [hk] : 64*Real.log (Y:ℝ) ≤ ⌈(Y:ℝ)^s⌉₊) (Nat.cast_nonneg _))

end E773.FrontReady4
#print axioms E773.FrontReady4.admissible
