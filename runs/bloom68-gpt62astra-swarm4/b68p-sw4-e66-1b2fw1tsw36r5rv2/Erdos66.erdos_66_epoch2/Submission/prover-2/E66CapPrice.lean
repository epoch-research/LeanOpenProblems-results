import Submission.E66GateMean
import Submission.E66Time

/-!
# A physical half-period bound for the actual macro price

The product is over links, not a choice of representatives modulo prime size. Even repeated
native widths pay their individual primes. `Regular.xmono` and the unique x-slot tiling
are precisely what converts the sum of link widths to the half-length. At large sites the
actual numerical clock makes the model price feasible, not just bounded after clipping.
-/
noncomputable section
open E66Layout E66Layout.SitePlan E66Weight Filter Finset
open scoped Classical Topology
namespace E66NearCaps

/-- Sum of the lengths of a literal tiling of `[lo,hi)`, also for an empty interval. -/
theorem sum_bits_of_tiling {s : Finset Slot} {lo hi : ℕ} (h : Layout.IsTiling s lo hi) :
    ∑ u ∈ s, u.bits = hi-lo := by
  let F (u : Slot) := Ico u.start u.stop
  have cover : s.biUnion F = Ico lo hi := by
    ext b
    constructor
    · intro hb
      obtain ⟨u,hu,hub⟩ := mem_biUnion.mp hb
      have hs := h.1 u hu
      exact mem_Ico.mpr ⟨hs.2.1.trans (mem_Ico.mp hub).1, (mem_Ico.mp hub).2.trans_le hs.2.2⟩
    · intro hb
      obtain ⟨u,⟨hu,hub⟩,_⟩ := h.2 b (mem_Ico.mp hb).1 (mem_Ico.mp hb).2
      exact mem_biUnion.mpr ⟨u,hu,mem_Ico.mpr hub⟩
  have dis : (s : Set Slot).PairwiseDisjoint F := by
    intro u hu v hv huv
    apply disjoint_left.mpr
    intro b hbu hbv
    have hb := mem_Ico.mp (cover ▸ mem_biUnion.mpr ⟨u,hu,hbu⟩ : b ∈ Ico lo hi)
    exact huv ((h.2 b hb.1 hb.2).unique ⟨hu,mem_Ico.mp hbu⟩ ⟨hv,mem_Ico.mp hbv⟩)
  have hcard := card_biUnion dis
  rw [cover] at hcard
  simpa only [Nat.card_Ico, F, Slot.stop, Nat.add_sub_cancel_left] using hcard.symm

theorem sum_link_bits {L : Layout} (hr : L.Regular) : ∑ e ∈ L.links, e.bits = L.half := by
  have h := sum_bits_of_tiling hr.xpos
  rw [Layout.xslots, sum_image hr.xmono] at h
  simpa only [Nat.sub_zero, Link.xs] using h

/-- Square root of the period, with no real rounding. -/
def rootQ (P : SitePlan) (t : ℕ) : ℝ := 2^(P.layout t).half

theorem rootQ_pos (P : SitePlan) (t : ℕ) : 0 < rootQ P t := pow_pos (by norm_num) _

theorem rootQ_sq (P : SitePlan) (t : ℕ) : rootQ P t ^ 2 = ((P.layout t).period : ℝ) := by
  simp only [Layout.period, Nat.cast_pow, Nat.cast_ofNat, rootQ, ← pow_mul, Nat.mul_comm]

theorem primeProduct_le_rootQ {P : SitePlan} {t : ℕ} (hr : (P.layout t).Regular)
    (hp : ∀ e ∈ (P.layout t).links, P.prime e.bits ≤ 2^e.bits) :
    P.primeProduct (P.layout t).links ≤ rootQ P t := calc
  _ ≤ ∏ e ∈ (P.layout t).links, (2:ℝ)^e.bits := prod_le_prod (fun _ _ ↦ Nat.cast_nonneg _) (fun e he ↦ by exact_mod_cast hp e he)
  _ = _ := by rw [prod_pow_eq_pow_sum, sum_link_bits hr]; rfl

/-- Local deterministic inequality on the chance in the *actual* plan. -/
def PriceBound (P : SitePlan) (t j : ℕ) : Prop :=
  (P.chance t j : ℝ) ≤ w ((j+1)*(P.layout t).period) * rootQ P t

theorem macroPrice_le {P : SitePlan} {t : ℕ} (hr : (P.layout t).Regular)
    (hp : ∀ e ∈ (P.layout t).links, P.prime e.bits ≤ 2^e.bits) (j : ℕ) :
    P.macroPrice t j ≤ w ((j+1)*(P.layout t).period) * rootQ P t :=
  mul_le_mul_of_nonneg_left (primeProduct_le_rootQ hr hp) (w_pos _).le

/-- Clipping never invalidates an upper cap; no feasibility or gate equation needed here. -/
theorem model_priceBound {P : SitePlan} {t : ℕ} (hr : (P.layout t).Regular)
    (hp : ∀ e ∈ (P.layout t).links, P.prime e.bits ≤ 2^e.bits) (j : ℕ) :
    PriceBound P.withModelPrices t j := (min_le_left ..).trans (macroPrice_le hr hp j)

theorem priceBound_of_priceAt {P : SitePlan} {t a : ℕ} (hr : (P.layout t).Regular)
    (hp : ∀ e ∈ (P.layout t).links, P.prime e.bits ≤ 2^e.bits) (h : P.PriceAt t a) :
    PriceBound P t (P.idx t a) := h.le.trans (macroPrice_le hr hp _)

theorem rounded_le_site (P : SitePlan) (t a : ℕ) : w ((P.idx t a+1)*(P.layout t).period) ≤ w a :=
  E66Window.w_antitone ((E66Window.nextGrid_upTo (P.layout t).period_pos le_rfl a).1)

theorem PriceBound.le_site {P : SitePlan} {t a H : ℕ} (hp : PriceBound P t (P.idx t a)) (ha : H ≤ a) :
    (P.chance t (P.idx t a) : ℝ) ≤ w H * rootQ P t :=
  hp.trans (mul_le_mul_of_nonneg_right ((rounded_le_site P t a).trans (E66Window.w_antitone ha)) (rootQ_pos P t).le)

theorem logShift_le_dyad {a k : ℕ} (h : a < 2^(k+1)) : logShift a ≤ (k:ℝ)+2 := by
  have hp := Nat.one_le_two_pow (n := k+1)
  have hn : a+2 ≤ 2^(k+2) := by rw [pow_succ (n := k+1)]; omega
  have hl := Real.log_le_log (show 0 < (a:ℝ)+2 by positivity) (show (a:ℝ)+2 ≤ 2^(k+2) by exact_mod_cast hn)
  rw [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at hl
  exact hl.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9]))

/-- A quantitative, reusable feasibility test: the macro index pays the logarithm.
`a=0` and all clipped initial macros are harmless for the eventual application. -/
theorem macroPrice_le_one_of_age {P : SitePlan} {t a : ℕ} (hr : (P.layout t).Regular)
    (hp : ∀ e ∈ (P.layout t).links, P.prime e.bits ≤ 2^e.bits) (hage : logShift a ≤ P.idx t a) :
    P.macroPrice t (P.idx t a) ≤ 1 := by
  apply (macroPrice_le hr hp _).trans
  apply (mul_le_mul_of_nonneg_right (rounded_le_site P t a) (rootQ_pos P t).le).trans
  have hi : ((P.idx t a : ℝ) * (P.layout t).period) ≤ a := by exact_mod_cast Nat.div_mul_le_self a (P.layout t).period
  have hl := (mul_le_mul_of_nonneg_right hage (Nat.cast_nonneg (α := ℝ) (P.layout t).period)).trans hi
  have hs : (w a * rootQ P t)^2 ≤ 1 := by
    rw [mul_pow, rootQ_sq, w, Real.sq_sqrt (div_nonneg (logShift_pos _).le (by positivity)), div_mul_eq_mul_div,
      div_le_one (by positivity)]
    linarith
  nlinarith only [hs, sq_nonneg (w a * rootQ P t - 1)]

/-- Actual f79 age growth makes the model chance **unclipped** eventually at all sites,
without a separate price-feasibility input in each near piece. -/
theorem eventually_priceAt_of_time {P : SitePlan} {C : E66Time.Calendar} {level : ℕ → ℕ}
    (he : P.era = C.era) (hq : ∀ t, (P.layout t).period = C.Q t)
    (h : C.Geometry (E66Time.width level)) (hj : ∀ n, level n ≤ n)
    (hd : E66Time.PolyBound (E66Time.pieces level)) (hN : E66Time.PolyBound C.N) (hL : E66Time.PolyBound C.L)
    (hr : ∀ t, (P.layout t).Regular) (hp : ∀ t e, e ∈ (P.layout t).links → P.prime e.bits ≤ 2^e.bits) :
    ∀ᶠ a in atTop, P.withModelPrices.PriceAt (P.era a) a := by
  filter_upwards [h.age_superpolylog hj hd hN hL 2, eventually_ge_atTop 4] with a ha ha₄
  apply P.withModelPrices_priceAt (macroPrice_le_one_of_age (hr _) (hp _) ?_)
  have hk : 2 ≤ a.log2 := (Nat.le_log2 (by omega)).2 ha₄
  have hl : a.log2+2 ≤ a.log2^2 := by nlinarith only [hk, Nat.zero_le ((a.log2-2)*a.log2), Nat.sub_add_cancel hk]
  apply (logShift_le_dyad (a := a) Nat.lt_log2_self).trans
  change (a.log2:ℝ)+2 ≤ (a / (P.layout (P.era a)).period : ℕ)
  rw [hq, he]
  exact_mod_cast hl.trans ha

end E66NearCaps
