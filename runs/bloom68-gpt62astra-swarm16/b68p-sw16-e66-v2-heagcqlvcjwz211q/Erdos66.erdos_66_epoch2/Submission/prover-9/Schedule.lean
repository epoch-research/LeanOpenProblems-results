import Mathlib

/-! Slow parameter epochs for block constructions. The epoch number is chosen below an
arbitrarily slow prescribed scale and changes by at most one on any [j/2,j].
A power-interval prime existence hypothesis suffices to construct a chain of integer
radices with prescribed congruence conditions and controlled relative log growth. -/
namespace Erdos66.Schedule

open Filter Finset

/-- Cut points for arbitrarily spaced parameter levels. -/
def threshold (H : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => max (H (m+1)) (4 * (threshold H m + 1))

lemma lt_threshold_succ (H : ℕ → ℕ) (m : ℕ) : threshold H m < threshold H (m+1) := by
  simp only [threshold]; omega

lemma self_le_threshold (H : ℕ → ℕ) (m : ℕ) : m ≤ threshold H m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => have := lt_threshold_succ H m; omega

/-- Level of the parameter in a block. -/
def level (H : ℕ → ℕ) (j : ℕ) : ℕ := Nat.findGreatest (fun m ↦ threshold H m ≤ j) j

lemma threshold_le (H : ℕ → ℕ) (j : ℕ) : threshold H (level H j) ≤ j :=
  Nat.findGreatest_spec (P := fun m ↦ threshold H m ≤ j) (m:=0) (Nat.zero_le j) (Nat.zero_le j)

lemma le_level {H : ℕ → ℕ} {m j : ℕ} (h : threshold H m ≤ j) : m ≤ level H j :=
  Nat.le_findGreatest ((self_le_threshold H m).trans h) h

lemma level_mono (H : ℕ → ℕ) : Monotone (level H) := by
  intro i j hij; exact le_level ((threshold_le H i).trans hij)

lemma level_diverges (H : ℕ → ℕ) : Tendsto (level H) atTop atTop :=
  tendsto_atTop.mpr fun m ↦ (eventually_ge_atTop (threshold H m)).mono fun _ h ↦ le_level h

lemma level_small (H : ℕ → ℕ) : ∀ᶠ j : ℕ in atTop, H (level H j) ≤ j := by
  filter_upwards [(level_diverges H).eventually_ge_atTop 1] with j h
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : level H j ≠ 0)
  have := threshold_le H j
  rw [hm] at this ⊢
  exact (le_max_left _ _).trans this

lemma level_half (H : ℕ → ℕ) (j : ℕ) : level H j ≤ level H (j/2) + 1 := by
  cases h : level H j with
  | zero => omega
  | succ m =>
    suffices m ≤ level H (j/2) by omega
    apply le_level
    have h' := threshold_le H j
    rw [h, threshold] at h'
    omega

/-- Products of square chunk sizes. -/
def period (p : ℕ → ℕ) (j : ℕ) : ℕ := ∏ i ∈ range j, p i ^ 2

@[simp] lemma period_zero (p : ℕ → ℕ) : period p 0 = 1 := by simp [period]

lemma period_succ (p : ℕ → ℕ) (j : ℕ) : period p (j+1) = period p j * p j ^ 2 := by
  simp [period, prod_range_succ]

lemma period_pos {p : ℕ → ℕ} (hp : ∀ j, 2 ≤ p j) (j : ℕ) : 0 < period p j := by
  unfold period
  exact Finset.prod_pos (fun i _ ↦ pow_pos (by have := hp i; omega) _)

lemma log_period_succ {p : ℕ → ℕ} (hp : ∀ j, 2 ≤ p j) (j : ℕ) :
    Real.log (period p (j+1)) = Real.log (period p j) + 2 * Real.log (p j) := by
  have hq : (period p j:ℝ) ≠ 0 := by exact_mod_cast (period_pos hp j).ne'
  have hr : (p j:ℝ) ≠ 0 := by have := hp j; positivity
  rw [period_succ,Nat.cast_mul,Nat.cast_pow,Real.log_mul hq (pow_ne_zero _ hr), Real.log_pow]
  norm_num

lemma index_le_log_period {p : ℕ → ℕ} (hp : ∀ j, 2 ≤ p j) (j : ℕ) :
    (j:ℝ) ≤ Real.log (period p j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [log_period_succ hp,Nat.cast_succ]
    have hl : Real.log 2 ≤ Real.log (p j) := Real.log_le_log (by norm_num) (by exact_mod_cast hp j)
    linarith [Real.log_two_gt_d9]

/-- The finite condition on `p` may depend arbitrarily on the parameter level. The step
scales proposed to the prime-gap lemma are `log (period p j) / (e j + 1)`.
Extra lower index thresholds (for masks, finite coloring and all other error terms)
can be supplied at will via `overhead`. -/
theorem exists_prime_chain (lo hi : ℝ) (good : ℕ → ℕ → Prop) (overhead : ℕ → ℕ)
    (gap : ∀ m, ∀ᶠ R : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ good m p ∧ lo*R < Real.log p ∧ Real.log p < hi*R) :
    ∃ e p : ℕ→ℕ, Monotone e ∧ Tendsto e atTop atTop ∧ (∀ j,e j ≤ e (j/2) + 1) ∧
    (∀ᶠ j in atTop, overhead (e j) ≤ j) ∧ (∀ j,(p j).Prime) ∧
    ∀ᶠ j in atTop, good (e j) (p j) ∧
      lo * (Real.log (period p j) / (e j + 1 : ℝ)) < Real.log (p j) ∧
      Real.log (p j) < hi * (Real.log (period p j) / (e j + 1 : ℝ)) := by
  classical
  have gap' (m : ℕ) : ∃ B : ℕ, ∀ R:ℝ, (B:ℝ) ≤ R → ∃ p:ℕ, p.Prime ∧ good m p ∧ lo*R < Real.log p ∧ Real.log p < hi*R := by
    obtain ⟨b,hb⟩ := eventually_atTop.mp (gap m)
    obtain ⟨B,hB⟩ := exists_nat_gt b
    exact ⟨B, fun R h ↦ hb R (hB.le.trans h)⟩
  choose B hB using gap'
  let H (m:ℕ) := max (overhead m) ((m+1)*B m)
  let e := level H
  let D (j U p : ℕ) := p.Prime ∧ good (e j) p ∧ lo * (Real.log U / (e j + 1:ℝ)) < Real.log p ∧
                    Real.log p < hi * (Real.log U / (e j + 1:ℝ))
  let next (j U : ℕ) := if h : ∃ p, D j U p then h.choose else 2
  let walk : ℕ → ℕ := Nat.rec 1 fun j U ↦ U * (next j U)^2
  let p (j : ℕ) := next j (walk j)
  have hwalk (j:ℕ) : walk j = period p j := by
    induction j with
    | zero => simp [walk]
    | succ j ih => rw [period_succ, ← ih]
  have hprime (j:ℕ) : (p j).Prime := by
    dsimp only [p,next]; split_ifs with h
    · exact h.choose_spec.1
    · decide
  have hp (j:ℕ) : 2 ≤ p j := (hprime j).two_le
  refine ⟨e,p,level_mono H,level_diverges H,level_half H,
      (level_small H).mono (fun j hj ↦ (le_max_left ..).trans hj),hprime,?_⟩
  filter_upwards [level_small H] with j hj
  have hb' : (e j + 1)*B (e j) ≤ j := (le_max_right ..).trans hj
  have hb : (B (e j):ℝ) ≤ Real.log (period p j)/(e j+1:ℝ) := by
    rw [le_div_iff₀ (by positivity : 0 < (e j+1:ℝ)),mul_comm]
    exact (by exact_mod_cast hb' : (e j+1:ℝ) * B (e j) ≤ (j:ℝ)).trans (index_le_log_period hp j)
  have he : ∃ q, D j (walk j) q := by rw [hwalk]; exact hB _ _ hb
  have hd : D j (walk j) (p j) := by dsimp only [p,next]; rw [dif_pos he]; exact he.choose_spec
  rw [show walk j = period p j from hwalk j] at hd
  exact hd.2


noncomputable def cut (R : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℕ :=
  by classical exact Nat.findGreatest (fun k ↦ R k ≤ x) j

lemma cut_le (R : ℕ→ℝ) (j : ℕ) (x : ℝ) : cut R j x ≤ j := Nat.findGreatest_le _
lemma le_cut {R : ℕ→ℝ} {j k : ℕ} {x : ℝ} (hk : k ≤ j) (h : R k ≤ x) : k ≤ cut R j x :=
  Nat.le_findGreatest hk h
lemma cut_spec {R : ℕ→ℝ} {j : ℕ} {x : ℝ} (h : R 0 ≤ x) : R (cut R j x) ≤ x :=
  Nat.findGreatest_spec (P:=fun k ↦ R k ≤ x) (Nat.zero_le _) h
lemma lt_next_cut {R : ℕ→ℝ} {j : ℕ} {x : ℝ} (hx : R 0 ≤ x) (h : x < R j) : x < R (cut R j x + 1) := by
  by_contra! hh
  have hkj : cut R j x < j := by
    refine (cut_le ..).lt_of_ne ?_
    intro heq
    have hs := cut_spec (j:=j) hx; rw [heq] at hs; linarith
  have : cut R j x + 1 ≤ cut R j x := le_cut hkj hh
  omega

/-- Sum the one-step lower growth, freezing the initial log and final parameter.
This crude linear bound suffices for the overlap widths. -/
lemma growth_interval {e : ℕ → ℕ} {R : ℕ → ℝ} (he : Monotone e) (hr : Monotone R)
    {a b : ℕ} (hab : a ≤ b)
    (step : ∀ k ∈ Ico a b, R k / (e k+1 : ℝ) ≤ R (k+1) - R k) :
    ((b-a:ℕ):ℝ) * R a ≤ (R b - R a) * (e b + 1 : ℝ) := by
  have hb (k : ℕ) (hk : k∈Ico a b) : R a ≤ (R (k+1) - R k) * (e b + 1 : ℝ) := by
    have h := (div_le_iff₀ (by positivity : 0 < (e k+1:ℝ))).mp (step k hk)
    refine (hr (mem_Ico.mp hk).1).trans (h.trans ?_)
    gcongr
    · exact sub_nonneg.mpr (hr (Nat.le_succ _))
    · exact he (mem_Ico.mp hk).2.le
  simpa only [sum_const, nsmul_eq_mul,Nat.card_Ico, ← Finset.sum_mul, sum_Ico_sub _ hab]
    using Finset.sum_le_sum hb

/-- Any target multiplicative-power fraction has its prefix from at least half the
current block index, as long as the prescribed stage overhead budget dominates it. -/
lemma distant_slot {e : ℕ → ℕ} {R : ℕ → ℝ} (he : Monotone e) (hr : Monotone R)
    (hr0 : ∀ j, 0 ≤ R j)
    (step : ∀ᶠ j in atTop, R j / (e j+1:ℝ) ≤ R (j+1) - R j)
    {D : ℕ → ℕ} (hBudget : ∀ᶠ j in atTop, 2 * (e j + 1) * D (e j) ≤ j) :
    ∀ᶠ j : ℕ in atTop, D (e j) * R (j/2) ≤ R j := by
  obtain ⟨a0,h0⟩ := eventually_atTop.mp step
  filter_upwards [eventually_ge_atTop (2*a0), hBudget] with j hj hd
  have hg := growth_interval he hr (Nat.div_le_self j 2) (fun k hk ↦ h0 k (by have := (mem_Ico.mp hk).1; omega))
  have hsplit : (e j+1)*D (e j) ≤ j-j/2 := by nlinarith [Nat.div_mul_le_self j 2, Nat.sub_add_cancel (Nat.div_le_self j 2)]
  have hd' : ((e j+1:ℝ)*D (e j)) ≤ ((j-j/2:ℕ):ℝ) := by exact_mod_cast hsplit
  have hmul := mul_le_mul_of_nonneg_right hd' (hr0 (j/2))
  have hpos : (0:ℝ) < e j + 1 := by positivity
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc (D (e j) * R (j/2)) * (e j + 1 : ℝ) = (e j+1:ℝ)*D (e j)*R (j/2) := by ring
    _ ≤ _ := hmul.trans (hg.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (hr0 _)) hpos.le))

/-- An upper bound on active chunk count if the lower cutoff has logarithm a fraction
`f` of the ambient scale. -/
lemma width_of_cut {e : ℕ → ℕ} {R : ℕ → ℝ} (he : Monotone e) (hr : Monotone R)
    {j a : ℕ} (haj : a≤j) {f : ℝ} (hf : 0 < f) (hj : 0 < R j) (hfloor : f*R j ≤ R a)
    (step : ∀ k ∈ Ico a j, R k / (e k+1:ℝ) ≤ R (k+1) - R k) :
    ((j-a:ℕ):ℝ) * f ≤ e j + 1 := by
  have hg := growth_interval he hr haj step
  have h1 := mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg (j-a) : 0 ≤ ((j-a:ℕ):ℝ))
  have halv : 0 ≤ R a := (mul_pos hf hj).le.trans hfloor
  apply (mul_le_mul_iff_left₀ hj).mp
  calc ((j-a:ℕ):ℝ) * f * R j = ((j-a:ℕ):ℝ)*(f*R j) := mul_assoc ..
    _ ≤ _ := h1
    _ ≤ _ := hg
    _ ≤ (e j + 1) * R j := by rw [mul_comm]; gcongr; exact sub_le_self _ halv


/-- An index geometry for a controlled chain; `L` is the log size of the prefix. -/
structure Geometry (C : ℝ) where
  e : ℕ → ℕ
  p : ℕ → ℕ
  prime (j : ℕ) : (p j).Prime
  mono_e : Monotone e
  grow_e : Tendsto e atTop atTop
  half_e (j : ℕ) : e j ≤ e (j/2) + 1
  step : ∀ᶠ j in atTop, Real.log (period p j) / (e j + 1 : ℝ) ≤ Real.log (p j) ∧
      Real.log (p j) ≤ C * (Real.log (period p j) / (e j + 1 : ℝ))

namespace Geometry

variable {C : ℝ} (G : Geometry C)

noncomputable abbrev L (j : ℕ) : ℝ := Real.log (period G.p j)

lemma le_L (j : ℕ) : (j:ℝ) ≤ G.L j := index_le_log_period (fun k ↦ (G.prime k).two_le) j
lemma L_nonneg (j : ℕ) : 0 ≤ G.L j := (Nat.cast_nonneg j).trans (G.le_L j)
lemma L_pos {j : ℕ} (hj : 0 < j) : 0 < G.L j := (Nat.cast_pos.mpr hj).trans_le (G.le_L j)
lemma L_succ (j : ℕ) : G.L (j+1) = G.L j + 2*Real.log (G.p j) :=
  log_period_succ (fun k ↦ (G.prime k).two_le) j
lemma strictMono_L : StrictMono G.L := strictMono_nat_of_lt_succ (fun j ↦ by
  rw [G.L_succ]
  have h := Real.log_pos (show 1 < (G.p j:ℝ) by exact_mod_cast (G.prime j).one_lt)
  linarith)
lemma L_tendsto : Tendsto G.L atTop atTop := by
  exact tendsto_atTop_mono G.le_L tendsto_natCast_atTop_atTop
lemma e_succ (j : ℕ) : G.e (j+1) ≤ G.e j + 1 :=
  (G.half_e _).trans (Nat.succ_le_succ (G.mono_e (by omega)))

lemma lower_step : ∀ᶠ j in atTop, G.L j / (G.e j+1:ℝ) ≤ G.L (j+1) - G.L j := by
  filter_upwards [G.step] with j h
  have h0 : 0 ≤ Real.log (G.p j) := (div_nonneg (G.L_nonneg j) (by positivity)).trans h.1
  rw [G.L_succ]; linarith [h.1]

lemma upper_step : ∀ᶠ j in atTop, G.L (j+1) ≤ (1 + (2*C)/(G.e j + 1 : ℝ)) * G.L j := by
  filter_upwards [G.step] with j h
  rw [G.L_succ]; have hh : Real.log (G.p j) ≤ C * (G.L j / (G.e j + 1 : ℝ)) := h.2; ring_nf at hh ⊢; linarith

/-- Data-dependent constant overhead can be paid even by a genuinely ancient slot. -/
lemma ancient_prime_large {D : ℕ → ℕ} (hD : ∀ᶠ j in atTop, 4*(G.e j+1)*D (G.e j) ≤ j) :
    ∀ᶠ j in atTop, D (G.e j) ≤ Real.log (G.p (j/2)) := by
  obtain ⟨j0,h0⟩ := eventually_atTop.mp G.step
  filter_upwards [eventually_ge_atTop (2*j0), hD] with j hj hb
  have hhalf : (G.e j+1)*D (G.e j) ≤ j / 2 := by nlinarith [Nat.div_add_mod' j 2, Nat.mod_lt j (by decide : 0 < 2)]
  have hs := (h0 (j/2) (by omega)).1
  suffices H : (D (G.e j):ℝ)*(G.e (j/2)+1:ℝ) ≤ G.L (j/2) from
    ((le_div_iff₀ (by positivity : 0 < (G.e (j/2)+1:ℝ))).mpr H).trans hs
  calc (D (G.e j):ℝ) * (G.e (j/2)+1:ℝ) ≤ (G.e j+1:ℝ) * D (G.e j) := by
         rw [mul_comm]; gcongr; exact G.mono_e (Nat.div_le_self ..)
       _ ≤ ((j/2:ℕ):ℝ) := by exact_mod_cast hhalf
       _ ≤ _ := G.le_L _

/-- The outer magnitude era of a positive integer is `[Q_k,Q_(k+1))`. -/
noncomputable def site (n : ℕ) := by classical exact Nat.findGreatest (fun j ↦ period G.p j ≤ n) n

lemma site_spec {n : ℕ} (hn : 1 ≤ n) : period G.p (G.site n) ≤ n := by
  exact Nat.findGreatest_spec (P:=fun j ↦ period G.p j ≤ n) (Nat.zero_le _) (by simpa)

lemma site_lt_next (n : ℕ) : n < period G.p (G.site n + 1) := by
  by_contra! hh
  have hi : G.site n + 1 ≤ n := by
    by_contra! h
    have hl := G.le_L (G.site n+1)
    have hlog : Real.log (period G.p (G.site n+1)) ≤ (n:ℝ) := by
      have hp : 0 < (period G.p (G.site n+1):ℝ) := by exact_mod_cast period_pos (fun j ↦ (G.prime j).two_le) _
      linarith [Real.log_le_sub_one_of_pos hp, (show (period G.p (G.site n+1):ℝ) ≤ n by exact_mod_cast hh)]
    exact (Nat.not_le_of_gt h) (by exact_mod_cast hl.trans hlog)
  have : G.site n + 1 ≤ G.site n := Nat.le_findGreatest hi hh
  omega

lemma site_mono : Monotone G.site := by
  intro i j hij; rcases eq_or_lt_of_le (Nat.zero_le i) with h|h
  · subst i; exact (Nat.findGreatest_le (P:=fun k ↦ period G.p k ≤ 0) 0).trans (Nat.zero_le _)
  · exact Nat.le_findGreatest ((Nat.findGreatest_le _).trans hij) ((G.site_spec h).trans hij)

lemma site_tendsto : Tendsto G.site atTop atTop := by
  refine tendsto_atTop.mpr fun k ↦ ?_
  filter_upwards [eventually_ge_atTop (max k (period G.p k))] with n hn
  exact Nat.le_findGreatest ((le_max_left ..).trans hn) ((le_max_right ..).trans hn)

/-- A family of rates with fixed exponents and controllably slow `e`. -/
noncomputable def rate (s : ℝ) (j : ℕ) : ℝ := ((G.e j:ℝ)+1)^(-s)
lemma rate_pos (s : ℝ) (j : ℕ) : 0 < G.rate s j := Real.rpow_pos_of_pos (by positivity) _
lemma rate_le_one {s : ℝ} (hs : 0 ≤ s) (j : ℕ) : G.rate s j ≤ 1 := by
  simpa [rate] using Real.rpow_le_rpow_of_exponent_le (x:=(G.e j:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) (G.e j)]) (neg_nonpos.mpr hs)
lemma rate_tendsto {s : ℝ} (hs : 0 < s) : Tendsto (G.rate s) atTop (nhds 0) := by
  exact (tendsto_rpow_neg_atTop hs).comp (((tendsto_natCast_atTop_atTop (R:=ℝ)).comp G.grow_e).atTop_add (tendsto_const_nhds (x:=1)))
lemma rate_ratio (a b : ℝ) (j : ℕ) : G.rate a j / G.rate b j = G.rate (a-b) j := by
  unfold rate
  rw [← Real.rpow_sub (by positivity), neg_sub_neg]
  congr 1; ring
lemma rate_antitone_exp {a b : ℝ} (h : a ≤ b) (j : ℕ) : G.rate b j ≤ G.rate a j :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) (G.e j)]) (neg_le_neg h)
lemma rate_antitone {a : ℝ} (ha : 0 ≤ a) : Antitone (G.rate a) := by
  intro j k h
  dsimp only [rate]
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), inv_le_inv₀ (by positivity) (by positivity)]
  gcongr
  exact G.mono_e h
lemma e_rate_one (j : ℕ) : G.rate 1 j = 1 / (G.e j+1:ℝ) := by
  simp [rate,Real.rpow_neg (show 0≤(G.e j:ℝ)+1 by positivity),one_div]

/-- Master parameter convention: low raw more substantial than high raw; near-width
smaller than both of these but larger than the single-digit step. -/
noncomputable abbrev f := G.rate (1/4)
noncomputable abbrev β := G.rate (1/2)
noncomputable abbrev κ := G.rate (3/4)
noncomputable def hi (j : ℕ) := cut G.L j ((1 - G.β j)*G.L j)
noncomputable def lo (j : ℕ) := min (G.hi j) (cut G.L j (G.f j * G.L j))
lemma lo_le_hi (j : ℕ) : G.lo j ≤ G.hi j := min_le_left ..
lemma hi_le (j : ℕ) : G.hi j ≤ j := cut_le ..

lemma lo_eq : ∀ᶠ j in atTop, G.lo j = cut G.L j (G.f j * G.L j) := by
  filter_upwards [(G.rate_tendsto (s:=1/4) (by norm_num)).eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    (G.rate_tendsto (s:=1/2) (by norm_num)).eventually_le_const (by norm_num : (0:ℝ)<1/2)] with j hf hb
  apply min_eq_right
  apply le_cut (cut_le ..)
  refine (cut_spec ?_).trans (mul_le_mul_of_nonneg_right ?_ (G.L_nonneg j))
  · simpa [L] using mul_nonneg (G.rate_pos _ j).le (G.L_nonneg j)
  · linarith

/-- If the ancient prefix preceding every tag digit is already in the raw portion, a
variable target log-cut is bracketed by its requested bound and a small relative loss.
This is phrased with a generic fraction for reuse at both ends of the window. -/
lemma cut_bracket (hC : 0 ≤ C) {x : ℕ→ℝ}
    (hAnc : ∀ᶠ j in atTop, G.L (j/2) ≤ x j) (hbig : ∀ᶠ j in atTop, x j < G.L j) :
    ∀ᶠ j in atTop, let z := cut G.L j (x j)
      j/2 ≤ z ∧ G.e j ≤ G.e z+1 ∧ G.L z ≤ x j ∧
      x j ≤ (1 + 4*C/(G.e j+1:ℝ))* G.L z := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp G.upper_step
  filter_upwards [hAnc,hbig,eventually_ge_atTop (2*K)] with j ha hb hj
  dsimp only
  let z := cut G.L j (x j)
  have hhalf : j/2 ≤ z := le_cut (Nat.div_le_self j 2) ha
  have hez : G.e j ≤ G.e z + 1 := (G.half_e j).trans (Nat.succ_le_succ (G.mono_e hhalf))
  have hx : G.L 0 ≤ x j := (G.strictMono_L.monotone (Nat.zero_le _)).trans ha
  refine ⟨hhalf,hez,cut_spec hx,(lt_next_cut hx hb).le.trans ((hK z (by omega)).trans ?_)⟩
  apply mul_le_mul_of_nonneg_right _ (G.L_nonneg z)
  rw [add_le_add_iff_left]
  apply (div_le_div_iff₀ (by positivity : 0 < (G.e z+1:ℝ)) (by positivity : 0 < (G.e j+1:ℝ))).mpr
  have hh : (G.e j:ℝ) ≤ G.e z+1 := by exact_mod_cast hez
  nlinarith [mul_le_mul_of_nonneg_left hh hC, Nat.cast_nonneg (α:=ℝ) (G.e z)]

noncomputable def growthBudget (j : ℕ) : ℕ := 2*(G.e j+1)^4

/-- Lower and upper cuts both retain the controlling parameter of the current or
preceding stage and are within 1+O(1/(e+1)) of their respective log targets. -/
lemma both_brackets (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ j in atTop,
      j/2 ≤ G.lo j ∧ G.e j ≤ G.e (G.lo j) + 1 ∧
      G.L (G.lo j) ≤ G.f j*G.L j ∧ G.f j*G.L j ≤ (1+4*C/(G.e j+1:ℝ))*G.L (G.lo j) ∧
      G.L (G.hi j) ≤ (1-G.β j)*G.L j ∧ (1-G.β j)*G.L j ≤ (1+4*C/(G.e j+1:ℝ))*G.L (G.hi j) := by
  have hanc := distant_slot G.mono_e G.strictMono_L.monotone G.L_nonneg G.lower_step (D := fun m ↦ m+1)
     (hB.mono (by intro j h; dsimp [growthBudget] at h; nlinarith only [h, Nat.one_le_pow (n:=4) (G.e j+1) (by omega)]) )
  have ha : ∀ᶠ j in atTop, G.L (j/2) ≤ G.f j*G.L j := hanc.mono fun j h ↦ by
    calc G.L (j/2) ≤ G.L j / (G.e j+1:ℝ) := by
           apply (le_div_iff₀ (by positivity)).mpr; rw [mul_comm]; exact_mod_cast h
         _ = G.rate 1 j * G.L j := by rw [G.e_rate_one]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (G.rate_antitone_exp (by norm_num) _) (G.L_nonneg j)
  have hb : ∀ᶠ j in atTop, G.f j*G.L j ≤ (1-G.β j)*G.L j := by
    filter_upwards [(G.rate_tendsto (s:=1/4) (by norm_num)).eventually_le_const (by norm_num : (0:ℝ)<1/2),
      (G.rate_tendsto (s:=1/2) (by norm_num)).eventually_le_const (by norm_num : (0:ℝ)<1/2)] with j hf hβ
    exact mul_le_mul_of_nonneg_right (by linarith) (G.L_nonneg j)
  have hh : ∀ᶠ j in atTop, (1-G.β j)*G.L j < G.L j :=
    (eventually_ge_atTop 1).mono fun j hj ↦ by nlinarith [mul_pos (G.rate_pos (1/2) j) (G.L_pos hj)]
  filter_upwards [G.lo_eq,G.cut_bracket hC ha (hb.and hh |>.mono fun j h ↦ h.1.trans_lt h.2),
    G.cut_bracket hC (ha.and hb |>.mono fun j h ↦ h.1.trans h.2) hh] with j hl h1 h2
  rw [hl]; exact ⟨h1.1,h1.2.1,h1.2.2.1,h1.2.2.2,h2.2.2.1,h2.2.2.2⟩


/-- A convenient polynomial bound for the number of complete fields in a window. -/
lemma window_width (hC : 0≤C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ j in atTop, ((j-G.lo j:ℕ):ℝ) ≤ (1+4*C)*(G.e j+1 : ℝ)^2 := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp G.lower_step
  filter_upwards [G.both_brackets hC hB,eventually_ge_atTop (max 1 (2*K))] with j h hj
  have hpos : 0 < (G.e j+1 : ℝ) := by positivity
  have h1 : 0 < 1+4*C := by linarith
  have ha : G.L j / ((1+4*C)*(G.e j+1:ℝ)) ≤ G.L (G.lo j) := by
    have h2 : 1 + 4*C / (G.e j+1 : ℝ) ≤ 1+4*C := by
      have h3 := div_le_self (show 0 ≤ 4*C by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (G.e j)] : 1 ≤ (G.e j+1:ℝ))
      linarith
    have h4 := h.2.2.2.1.trans (mul_le_mul_of_nonneg_right h2 (G.L_nonneg _))
    have h5 := mul_le_mul_of_nonneg_right (G.rate_antitone_exp (by norm_num : 1/4 ≤ (1:ℝ)) j) (G.L_nonneg j)
    rw [G.e_rate_one] at h5
    rw [div_le_iff₀ (mul_pos h1 hpos)]
    calc G.L j = (1/(G.e j+1:ℝ)*G.L j)*(G.e j+1:ℝ) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_right (h5.trans h4) hpos.le
         _ = _ := by ring
  have hf := width_of_cut G.mono_e G.strictMono_L.monotone ((G.lo_le_hi j).trans (G.hi_le j))
    (f:= 1/((1+4*C)*(G.e j+1:ℝ))) (by positivity) (G.L_pos (by omega)) (by simpa [div_eq_mul_inv,mul_comm] using ha)
    (fun k hk ↦ hK _ (by have := h.1; have := (mem_Ico.mp hk).1; omega))
  calc ((j-G.lo j:ℕ):ℝ) ≤ (G.e j+1:ℝ) * ((1+4*C)*(G.e j+1:ℝ)) :=
         (div_le_iff₀ (mul_pos h1 hpos)).mp (by simpa [div_eq_mul_inv] using hf)
       _ = _ := by ring

/-- All tag source slots for all blocks up to `j` are strictly below the low cut of
any era `i` of at least `1/(e j+1)` of the log-scale of `j`. This also gives the
neighboring-stage comparison. -/
lemma nearby (hC : 0≤C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ j in atTop, ∀ i ≤ j, G.L j ≤ (G.e j+1:ℝ)*G.L i →
      j/2 < G.lo i ∧ G.e j ≤ G.e i+1 := by
  have hanc := distant_slot G.mono_e G.strictMono_L.monotone G.L_nonneg G.lower_step
    (D:=fun m ↦ (m+1)^3) (hB.mono (by intro j hj; dsimp [growthBudget] at hj; nlinarith only [hj]))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (G.both_brackets hC hB)
  have hg' : Tendsto (fun j ↦ (G.e j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp G.grow_e
  filter_upwards [hanc,eventually_ge_atTop (2*K+2),hg'.eventually_ge_atTop (2+8*C)] with j hA hj hm
  let m := (G.e j+1:ℝ)
  change (((G.e j+1)^3:ℕ):ℝ)*G.L (j/2) ≤ G.L j at hA
  push_cast at hA
  change m^3 * G.L (j/2) ≤ G.L j at hA
  have hm' : 3+8*C ≤ m := by dsimp [m]; linarith
  have hm1 : 1 < m := by linarith
  have hH := G.L_pos (j:=j/2) (by omega)
  intro i hij hlog
  change G.L j ≤ m*G.L i at hlog
  have hle : j/2 ≤ i := by
    by_contra! hy
    have hli := (G.strictMono_L hy).le
    have hpow : m * G.L i < m^3 * G.L (j/2) := by
      calc m*G.L i ≤ m * G.L (j/2) := by gcongr
           _ < m^3 * G.L (j/2) := mul_lt_mul_of_pos_right (by simpa only [pow_one] using pow_lt_pow_right₀ hm1 (by decide : 1 < 3)) hH
    linarith
  have hbst := hK i (by omega)
  have hc : G.e j ≤ G.e i+1 := (G.half_e j).trans (Nat.succ_le_succ (G.mono_e hle))
  refine ⟨?_, hc⟩
  by_contra! hy
  have hlo := G.strictMono_L.monotone hy
  have mi : (G.e i+1:ℝ) ≤ m := by dsimp [m]; exact_mod_cast (Nat.succ_le_succ (G.mono_e hij))
  have h1 : 1 / m ≤ G.f i := by
    calc 1/m ≤ 1/(G.e i+1:ℝ) := one_div_le_one_div_of_le (by positivity) mi
         _ = G.rate 1 i := (G.e_rate_one i).symm
         _ ≤ _ := G.rate_antitone_exp (by norm_num) i
  have h2 := (mul_le_mul_of_nonneg_right h1 (G.L_nonneg _)).trans hbst.2.2.2.1
  have h3 : 1 + 4*C / (G.e i+1:ℝ) ≤ 1+4*C := by
    linarith [div_le_self (show 0≤4*C by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (G.e i)] : 1≤(G.e i+1:ℝ))]
  have h4 := h2.trans (mul_le_mul h3 hlo (G.L_nonneg _) (by linarith))
  have hm0 : 0 < m := by linarith
  have h5 : G.L i ≤ ((1+4*C)*G.L (j/2))*m := by
    apply (div_le_iff₀ hm0).mp
    simpa only [div_eq_mul_inv,one_mul,mul_comm] using h4
  have h6 := hlog.trans (mul_le_mul_of_nonneg_left h5 hm0.le)
  have h7 : m^3 * G.L (j/2) ≤ ((1+4*C)*m^2)*G.L (j/2) := by nlinarith only [hA.trans h6]
  have h8 := (mul_le_mul_iff_left₀ hH).mp h7
  nlinarith only [h8, mul_pos (show 0 < m - (1+4*C) by linarith) (sq_pos_of_pos hm0)]

end Geometry

/-- Ready-made schedule, including arbitrary local overhead paid at the ancient tag slots.
The log-gap hypothesis is the form of `Primes.eventually_exists_prime_log_interval`
after rescaling its input by `1 / log(10/9)`. -/
theorem exists_geometry (C : ℝ) (good : ℕ→ℕ→Prop) (A : ℕ→ℕ)
    (gap : ∀ m, ∀ᶠ R:ℝ in atTop, ∃ p:ℕ, p.Prime ∧ good m p ∧ R < Real.log p ∧ Real.log p < C*R) :
    ∃ G : Geometry C, (∀ᶠ j in atTop, good (G.e j) (G.p j)) ∧
       (∀ᶠ j in atTop, G.growthBudget j ≤ j) ∧ (∀ᶠ j in atTop, A (G.e j) ≤ Real.log (G.p (j/2))) ∧
       ∀ᶠ j in atTop, A (G.e j) ≤ j := by
  let ov (m:ℕ) := max (2*(m+1)^4) (4*(m+1)*A m)
  obtain ⟨e,p,he,ht,hh,hO,hp,hS⟩ := exists_prime_chain 1 C good ov (fun m ↦ by simpa using gap m)
  let G : Geometry C := ⟨e,p,hp,he,ht,hh,hS.mono (fun j h ↦ ⟨by simpa using h.2.1.le,h.2.2.le⟩)⟩
  have hB : ∀ᶠ j in atTop, 4*(G.e j+1)*A (G.e j) ≤ j := hO.mono (fun j h ↦ (le_max_right ..).trans h)
  exact ⟨G,hS.mono (fun j h ↦ h.1), hO.mono (fun j h ↦ (le_max_left ..).trans h), G.ancient_prime_large hB,
    hB.mono (fun j hj ↦ by exact (Nat.le_mul_of_pos_left _ (by omega)).trans hj)⟩

end Erdos66.Schedule
