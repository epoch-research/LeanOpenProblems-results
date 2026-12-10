import Submission.E66World
import Submission.LayoutProfile
import Submission.ScheduleLocate
import Submission.ScheduleRates

/-! # Profile entropy on the actual dyadic schedule

The finite set of eras uses closed endpoint tests, so it includes an era whose
right endpoint is *equal* to the real lower threshold. Neither the budget nor
the common-core argument needs monotonicity of the cuts.
-/

namespace Erdos66.ScheduleProfile
open Filter Finset
noncomputable section

variable {C : ℝ} (G : Schedule.Geometry C) (W : World)

/-- Agreement is needed only for field sizes and the two window endpoints. -/
structure Agrees : Prop where
  p_eq (k : ℕ) : W.p k = G.p k
  lo_eq (i : ℕ) : W.lo i = G.lo i
  hi_eq (i : ℕ) : W.hi i = G.hi i

lemma Agrees.period_eq {G : Schedule.Geometry C} {W : World} (h : Agrees G W) (i : ℕ) :
    W.P i = Schedule.period G.p i := by
  simp only [World.P, Window.Radix.period, Window.Radix.width,
    Schedule.period, Nat.zero_add, h.p_eq]

/-- Relative cost per field; no uniformity assumption over moving windows. -/
def SlotCharge : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop,
  ((W.D k).t : ℝ) * (1 + Real.log (W.D k).K) ≤ η * Real.log (G.p k)

/-- The tag/palette bound pays the *whole* logarithmic signature cost of a slot. -/
lemma slot_charge (h : Agrees G W) (hc : SlotCharge G W) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      64 * ((W.D k).t : ℝ) * Real.log (((W.D k).K : ℝ)^2 + 1) ≤ δ * Real.log (W.radix.base k) := by
  filter_upwards [hc (δ / 64) (by positivity)] with k hk
  apply ProfileEntropy.slot_charge
  have hlog : Real.log (2 * ((W.D k).K : ℝ)) ≤ 1 + Real.log (W.D k).K := by
    rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (W.D k).hK.ne')]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (W.D k).t)
  change _ ≤ δ * Real.log (W.p k)
  rw [h.p_eq]
  linarith only [ht, hk]

/-- The reference era on the slab `[2^j,2^(j+1))`. -/
abbrev site (j : ℕ) : ℕ := G.site (2 * 2^j)

private lemma pow_tendsto : Tendsto (fun j : ℕ ↦ (2 : ℕ)^j) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

lemma site_tendsto : Tendsto (site G) atTop atTop := G.dyadic_site_tendsto.comp pow_tendsto

private lemma cap_eq (j : ℕ) : (2 : ℕ)^(j+1) = 2 * 2^j := by rw [pow_succ, mul_comm]

/-- Explicit closed-endpoint eligibility. -/
def eras (N : ℕ) : Finset ℕ := (range (G.site (2*N)+1)).filter fun i ↦
  Schedule.period G.p i ≤ 2*N ∧ (N : ℝ) ^ (1 - G.κ (G.site (2*N))) ≤ Schedule.period G.p (i+1)

lemma mem_eras {i N : ℕ} : i ∈ eras G N ↔ i ≤ G.site (2*N) ∧
    Schedule.period G.p i ≤ 2*N ∧ (N : ℝ) ^ (1 - G.κ (G.site (2*N))) ≤ Schedule.period G.p (i+1) := by
  simp only [eras, mem_filter, mem_range, Nat.lt_succ_iff]

/-- On a positive slab, the visibility condition already implies `i ≤ J`.
This version has exactly the membership predicate of `ScheduleNear.eras`. -/
lemma mem_eras_iff {N i : ℕ} (hN : 1 ≤ N) : i ∈ eras G N ↔
    Schedule.period G.p i ≤ 2*N ∧ (N : ℝ) ^ (1 - G.κ (G.site (2*N))) ≤ Schedule.period G.p (i+1) := by
  rw [mem_eras]
  refine ⟨And.right, fun he ↦ ⟨?_, he⟩⟩
  apply Nat.le_of_lt_succ
  apply G.strictMono_L.lt_iff_lt.mp
  have hp := Schedule.period_pos (fun k ↦ (G.prime k).two_le) i
  exact (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr he.1)).trans_lt
    (G.site_log_bracket (n := 2*N) (by omega)).2

/-- An external eligible finset can be substituted by membership alone. -/
lemma eras_eq_of_mem_iff {N : ℕ} (hN : 1 ≤ N) (E : Finset ℕ)
    (hE : ∀ i, i ∈ E ↔ Schedule.period G.p i ≤ 2*N ∧
      (N : ℝ) ^ (1-G.κ (G.site (2*N))) ≤ Schedule.period G.p (i+1)) : E = eras G N :=
  Finset.ext fun i ↦ (hE i).trans (mem_eras_iff G hN).symm

lemma site_mem_eras {N : ℕ} (hN : 1 ≤ N) : G.site (2*N) ∈ eras G N := by
  refine (mem_eras G).mpr ⟨le_rfl, G.site_spec (by omega), ?_⟩
  calc (N : ℝ) ^ (1 - G.κ (G.site (2*N))) ≤ N :=
        Real.rpow_le_self_of_one_le (by exact_mod_cast hN) (by linarith [(G.rate_pos (3/4) (G.site (2*N))).le])
    _ ≤ (2*N : ℕ) := by exact_mod_cast (show N ≤ 2*N by omega)
    _ ≤ (Schedule.period G.p (G.site (2*N)+1) : ℕ) := by exact_mod_cast (G.site_lt_next (2*N)).le

lemma eras_nonempty (j : ℕ) : (eras G (2^j)).Nonempty :=
  ⟨_, site_mem_eras G (Nat.one_le_pow _ _ (by decide))⟩

/-- Common indices, not common periods: the compression uses the intersection of
all eligible windows, including where two epochs meet. -/
abbrev lower (j : ℕ) := LayoutProfile.lower W.layout (eras G (2^j))
abbrev upper (j : ℕ) := LayoutProfile.upper W.layout (eras G (2^j))

/-- The net covers a nonempty slab, irrespective of the moving endpoints. -/
lemma reps_nonempty (P : ℕ → TagPort.Port) (j : ℕ) :
    (ProfileEntropy.reps W.radix W.D P (lower G W j) (upper G W j) j).Nonempty := by
  obtain ⟨n, hn⟩ := ProfileEntropy.slab_nonempty j
  obtain ⟨m, hm, _⟩ := (ProfileEntropy.reps_spec W.radix W.D P (lower G W j) (upper G W j) j).2.2 n hn
  exact ⟨m, hm⟩

/-- Convert the cut rates relative to `G.L (site G j)` into cut fractions of the
actual cap `2^(j+1)`. The overshoot at the reference site must be charged here. -/
lemma fractions_of_log_close (hC : 0 ≤ C) (hB : ∀ᶠ k in atTop, G.growthBudget k ≤ k)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ 1) :
    ∀ᶠ j : ℕ in atTop, ∀ i ≤ site G j, (1 - 4 * G.κ (site G j))*G.L (site G j) ≤ G.L i →
      G.L (G.lo i) ≤ ζ * Real.log ((2^(j+1) : ℕ) : ℝ) ∧
      (1-ζ) * Real.log ((2^(j+1) : ℕ) : ℝ) ≤ G.L (G.hi i) := by
  have hJ := site_tendsto G
  filter_upwards [hJ.eventually (G.nearby_cut_rates hC hB zero_lt_one),
    hJ.eventually (G.upper_step_on_half hC),
    hJ.eventually ((G.rate_tendsto (s := 1/4) (by norm_num)).eventually_le_const
      (show 0 < ζ / 2 by positivity)),
    hJ.eventually ((G.rate_tendsto (s := 1/2) (by norm_num)).eventually_le_const
      (show 0 < ζ / 4 by positivity)),
    hJ.eventually ((G.rate_tendsto (s := 3/4) (by norm_num)).eventually_le_const
      (show 0 < ζ / 2 by positivity))] with j hcuts hs hf hβ hκ
  let J := site G j
  have hcap := G.site_log_bracket (n := 2*2^j) (show 0 < 2 * (2 : ℕ)^j by positivity)
  rw [cap_eq]
  intro i hi hc
  obtain ⟨_, hlo, hhi, _⟩ := hcuts i hi hc
  refine ⟨hlo.trans ((mul_le_mul_of_nonneg_right (by linarith only [hf] : (1+1)*G.f J ≤ ζ)
    (G.L_nonneg J)).trans (mul_le_mul_of_nonneg_left hcap.1 hζ.le)), ?_⟩
  have hM : Real.log ((2*2^j : ℕ) : ℝ) ≤ (1 + ζ/2) * G.L J :=
    (hcap.2.le.trans (hs J (Nat.div_le_self ..))).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right hκ 1) (G.L_nonneg J))
  calc
    _ ≤ (1-ζ)*((1+ζ/2)*G.L J) := mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hζ')
    _ = ((1-ζ)*(1+ζ/2))*G.L J := (mul_assoc ..).symm
    _ ≤ (1-2*G.β J)*G.L J := mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg ζ, hβ]) (G.L_nonneg J)
    _ ≤ _ := hhi

/-- The closed-endpoint version of log-closeness used by every profile argument. -/
private abbrev LogClose : Prop := ∀ᶠ j : ℕ in atTop, ∀ i ∈ eras G (2^j),
  (1-4*G.κ (site G j))*G.L (site G j) ≤ G.L i

/-- The integer localization API uses `x < Q_(i+1)` at the right boundary,
whereas eligibility only tests `N^(1-κ) ≤ Q_(i+1)`. Apply the published
log-close/one-step lemmas to the *endpoint*, without rounding the threshold. -/
private lemma dyadic_log_close (hC : 0 ≤ C) (hB : ∀ᶠ k in atTop, G.growthBudget k ≤ k) : LogClose G := by
  have hJ := site_tendsto G
  filter_upwards [hJ.eventually (G.nearby_of_log_close hC hB), hJ.eventually (G.upper_step_on_half hC)]
    with j hnear hstep i hi
  let N := (2 : ℕ)^j
  let J := site G j
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hκ := (G.rate_pos (3/4) J).le
  have hκ₁ : 0 ≤ 1-G.κ J := sub_nonneg.mpr (G.rate_le_one (by norm_num) _)
  obtain ⟨hiJ, _, hpow⟩ := (mem_eras G).mp hi
  have hd : G.L J ≤ Real.log 2 + Real.log N := by
    simpa only [Nat.cast_mul, Nat.cast_two, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hn.ne'] using
      (G.site_log_bracket (n := 2*N) (show 0 < 2*N by dsimp [N]; positivity)).1
  have htwo : Real.log 2 ≤ G.κ J * G.L J := by
    have hs : G.L (J+1) ≤ (1+G.κ J)*G.L J := hstep J (Nat.div_le_self ..)
    rw [G.L_succ] at hs
    have hp : Real.log 2 ≤ Real.log (G.p J) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (G.prime J).two_le)
    linarith only [hp, hs, Real.log_natCast_nonneg (G.p J)]
  have hNlog : (1-G.κ J)*G.L J ≤ Real.log N := by linarith only [hd, htwo]
  have hr := Real.log_le_log (Real.rpow_pos_of_pos hn (1-G.κ J)) hpow
  rw [Real.log_rpow hn] at hr
  have hR : (1-2*G.κ J)*G.L J ≤ G.L (i+1) := by
    change _ ≤ Real.log (Schedule.period G.p (i+1))
    nlinarith only [hr, mul_le_mul_of_nonneg_left hNlog hκ₁,
      mul_nonneg (sq_nonneg (G.κ J)) (G.L_nonneg J)]
  have hz := mul_nonneg hκ (G.L_nonneg J)
  have hhalf : J/2 ≤ i := by
    rcases hiJ.eq_or_lt with he | he
    · exact he ▸ Nat.div_le_self J 2
    · have ha := (hnear (i+1) he (by linarith only [hR, hz])).1
      have hcut := (G.lo_le_hi (i+1)).trans (G.hi_le (i+1))
      change J/2 < G.lo (i+1) at ha
      omega
  nlinarith only [hR, hstep i hhalf, mul_le_mul_of_nonneg_left (G.strictMono_L.monotone hiJ) hκ, hz]

section
variable (hC : 0 ≤ C) (hB : ∀ᶠ k in atTop, G.growthBudget k ≤ k) (h : Agrees G W)
include hC hB h

/-- Both index conditions needed for the old scalar ports, for *all* eligible eras. -/
lemma dyadic_sites : ∀ᶠ j : ℕ in atTop, ∀ i ∈ eras G (2^j),
    i ≤ site G j ∧ site G j / 2 < W.lo i := by
  filter_upwards [dyadic_log_close G hC hB, (site_tendsto G).eventually (G.nearby_of_log_close hC hB)] with j hj hn i hi
  have hij := ((mem_eras G).mp hi).1
  exact ⟨hij, h.lo_eq i ▸ (hn i hij (hj i hi)).1⟩

/-- Any fieldwise eventual hypothesis holds uniformly above the low cut of
every eligible era, even on a change of schedule epoch. -/
lemma eventually_on_windows {Q : ℕ → Prop} (hQ : ∀ᶠ k in atTop, Q k) :
    ∀ᶠ j : ℕ in atTop, ∀ i ∈ eras G (2^j), ∀ k ≥ W.lo i, Q k := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hQ
  filter_upwards [dyadic_sites G W hC hB h, (site_tendsto G).eventually_ge_atTop (2*k₀)]
    with j hloc hj i hi k hk
  have hlow := (hloc i hi).2
  exact hk₀ k (by omega)

/-- Eventual local `Good` suffices on the entire common core. -/
lemma dyadic_core_good (err rare : ℕ → ℝ) (hgood : ∀ᶠ k : ℕ in atTop, (W.D k).Good (err k) (rare k)) :
    ∀ᶠ j : ℕ in atTop, ∀ k, lower G W j ≤ k → k < upper G W j → (W.D k).Good (err k) (rare k) := by
  filter_upwards [eventually_on_windows G W hC hB h hgood] with j hj k hk _
  obtain ⟨i, hi⟩ := eras_nonempty G j
  exact hj i hi k ((LayoutProfile.lo_le_lower _ hi).trans hk)

/-- Uniform log fractions in the *world* periods for the original eligible eras. -/
lemma dyadic_fractions {ζ : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ 1) :
    ∀ᶠ j : ℕ in atTop, ∀ i ∈ eras G (2^j),
      Real.log (W.L i) ≤ ζ * Real.log ((2^(j+1) : ℕ) : ℝ) ∧
      (1-ζ) * Real.log ((2^(j+1) : ℕ) : ℝ) ≤ Real.log (W.U i) := by
  filter_upwards [dyadic_log_close G hC hB, fractions_of_log_close G hC hB hζ hζ'] with j hj hf i hi
  change Real.log (W.P (W.lo i)) ≤ _ ∧ _ ≤ Real.log (W.P (W.hi i))
  rw [h.period_eq, h.period_eq, h.lo_eq, h.hi_eq]
  exact hf i ((mem_eras G).mp hi).1 (hj i hi)

/-- Ordering of the core is geometric, not a consequence of the charge estimate. -/
lemma dyadic_ordered : ∀ᶠ j : ℕ in atTop, lower G W j ≤ upper G W j := by
  filter_upwards [dyadic_fractions G W hC hB h (ζ := 1/2) (by norm_num) (by norm_num)] with j hf
  rw [upper, LayoutProfile.upper, dif_pos (eras_nonempty G j)]
  apply Finset.sup_le
  intro i hi
  apply Finset.le_inf'
  intro i' hi'
  change W.lo i ≤ W.hi i'
  rw [h.lo_eq, h.hi_eq, ← G.strictMono_L.le_iff_le]
  have hl := (hf i hi).1
  have hh := (hf i' hi').2
  change Real.log (W.P (W.lo i)) ≤ _ at hl
  change _ ≤ Real.log (W.P (W.hi i')) at hh
  rw [h.period_eq, h.lo_eq] at hl
  rw [h.period_eq, h.hi_eq] at hh
  rw [show (1 : ℝ)-1/2 = 1/2 by norm_num] at hh
  exact hl.trans hh

/-- Geometric fractions and the relative tag charge produce precisely the
`Budget` consumed by `ProfileEntropy.noEntropy_uniform`. -/
lemma dyadic_budget (hc : SlotCharge G W) {ζ : ℝ} (hζ : 0 < ζ) : ∀ᶠ j : ℕ in atTop,
    ProfileEntropy.Budget W.radix W.D (lower G W j) (upper G W j) (2^(j+1)) ζ ζ ζ := by
  let η := min ζ (1/2 : ℝ)
  have hη : 0 < η := lt_min hζ (by norm_num)
  have hη' : η ≤ 1/2 := min_le_right ..
  have hηζ : η ≤ ζ := min_le_left ..
  filter_upwards [dyadic_fractions G W hC hB h hη (by linarith),
    eventually_on_windows G W hC hB h (slot_charge G W h hc hζ)] with j hf hslot
  have hb := LayoutProfile.budget W.layout W.D (eras G (2^j)) (eras_nonempty G j) (2^(j+1))
    η η ζ (by linarith) hζ.le (by positivity) (fun i hi ↦ by
      change W.P i ≤ _
      rw [h.period_eq, cap_eq]
      exact ((mem_eras G).mp hi).2.1) (fun i hi ↦ (hf i hi).1) (fun i hi ↦ (hf i hi).2)
    (fun i hi k hk _ ↦ hslot i hi k hk)
  have hp := Real.log_natCast_nonneg (2^(j+1))
  exact ⟨hb.ordered, hb.ends, hζ.le, by positivity,
    hb.low.trans (mul_le_mul_of_nonneg_right hηζ hp),
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hηζ 1) hp).trans hb.high, hb.slot⟩

/-- Log-cardinality of the genuine dyadic profile net is sublinear in the band index. -/
theorem dyadic_noEntropy (P : ℕ → TagPort.Port) (hc : SlotCharge G W) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      Real.log ((ProfileEntropy.reps W.radix W.D P (lower G W j) (upper G W j) j).card) ≤ ε*j :=
  ProfileEntropy.noEntropy_uniform W.radix W.D P (lower G W) (upper G W)
    (fun _ hζ ↦ dyadic_budget G W hC hB h hc hζ)

/-- Interoperability with an independently defined `E j`: the only hypothesis
about that finset is its elementary membership test, eventually in `j`. -/
theorem dyadic_noEntropy_of_mem_iff (P : ℕ → TagPort.Port) (hc : SlotCharge G W) (E : ℕ → Finset ℕ)
    (hE : ∀ᶠ j : ℕ in atTop, ∀ i, i ∈ E j ↔ Schedule.period G.p i ≤ 2 * 2^j ∧
      ((2^j : ℕ) : ℝ) ^ (1-G.κ (site G j)) ≤ Schedule.period G.p (i+1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      Real.log ((ProfileEntropy.reps W.radix W.D P (LayoutProfile.lower W.layout (E j))
        (LayoutProfile.upper W.layout (E j)) j).card) ≤ ε*j := by
  intro ε hε
  filter_upwards [hE, dyadic_noEntropy G W hC hB h P hc ε hε] with j he hj
  rw [eras_eq_of_mem_iff G (Nat.one_le_pow _ _ (by decide)) _ he]
  exact hj

end
end
end Erdos66.ScheduleProfile
