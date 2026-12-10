import Submission.E66NearCuts

/-!
# The expected mass of the clipped near pool

The analytic model is the original `E66Weight.w`, without masks or macro rounding.
The deterministic mask input is a *single reflected period sum* per represented pair of
epochs, not a bound on individual residues. The terms integrated in the conclusion are
actual realized `Host.mass` terms. See `near_estimate` and `tendsto_leftnear_mean`.
-/
noncomputable section
open E66Layout E66Layout.SitePlan Finset Filter Real MeasureTheory
open E66Weight (w w_pos logShift logShift_pos)
open scoped Topology Classical
namespace E66Near

def ideal (n : ℕ) (S : Finset ℕ) : ℝ := ∑ a ∈ S, w a * w (n-a)
def scale (k : ℕ) : ℝ := 2^(depth k)

theorem scale_pos (k : ℕ) : 0 < scale k := pow_pos (by norm_num) _

theorem tendsto_log2 : Tendsto Nat.log2 atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2^b)] with n hn
  exact (Nat.le_log2 (Nat.ne_of_gt ((pow_pos (by decide : 0<2) b).trans_le hn))).2 hn

theorem dyad_bounds {n : ℕ} (hn : n ≠ 0) : 2^n.log2 ≤ n ∧ n < 2^(n.log2+1) :=
  ⟨(Nat.le_log2 hn).1 le_rfl, (Nat.log2_lt hn).1 (Nat.lt_succ_self _)⟩

theorem tendsto_depth : Tendsto depth atTop atTop :=
  tendsto_atTop_mono (fun k ↦ (Nat.le_succ k.log2).trans (Nat.le_pow (by decide : 0 < 3))) tendsto_log2

/-- The chosen polylogarithmic depth is `o(k)`; this is not a calendar hypothesis. -/
theorem tendsto_depth_div : Tendsto (fun k : ℕ ↦ (depth k : ℝ) / k) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ ↦ (((k.log2+1 : ℕ) : ℝ)^3 / 2^(k.log2+1)) * 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      ((tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ)<2)).comp
        ((tendsto_add_atTop_nat 1).comp tendsto_log2)).mul_const 2
  apply squeeze_zero' (.of_forall (fun _ ↦ by positivity)) _ h
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hp : (2:ℝ)^k.log2 ≤ k := by exact_mod_cast (dyad_bounds (show k ≠ 0 by omega)).1
  calc
    _ ≤ (depth k : ℝ) / 2^k.log2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hp
    _ = _ := by simp only [depth, Nat.cast_pow, pow_succ (2:ℝ)]; ring

theorem eventually_depth_le : ∀ᶠ k in atTop, depth k ≤ k := by
  filter_upwards [tendsto_depth_div.eventually_lt_const (by norm_num : (0:ℝ)<1), eventually_ge_atTop 1] with k h hk
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have h' : (depth k : ℝ) < k := by simpa using (div_lt_iff₀ hk').1 h
  exact_mod_cast h'.le

theorem tendsto_scale : Tendsto scale atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp tendsto_depth

theorem scale_mul_start {k : ℕ} (hk : depth k ≤ k) : 2^depth k * nearStart k = 2^k := by
  rw [nearStart, ← pow_add, Nat.add_sub_of_le hk]

theorem eventually_start_room : ∀ᶠ n : ℕ in atTop, 4 * nearStart n.log2 ≤ n := by
  filter_upwards [tendsto_log2.eventually eventually_depth_le,
    (tendsto_depth.comp tendsto_log2).eventually (eventually_ge_atTop 2), eventually_ge_atTop 1] with n hk hd hn
  have h₄ : 4 ≤ 2^depth n.log2 := (Nat.pow_le_pow_right (by decide : 0<2) hd : 2^2 ≤ _)
  exact (Nat.mul_le_mul_right _ h₄).trans ((scale_mul_start hk).le.trans (dyad_bounds (by omega : n≠0)).1)

theorem tendsto_start_sublinear : Tendsto (fun n : ℕ ↦ (nearStart n.log2 : ℝ) / (n+1)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ 1 / scale n.log2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_scale.comp tendsto_log2)
  apply squeeze_zero' (.of_forall (fun _ ↦ by positivity)) _ h
  filter_upwards [tendsto_log2.eventually eventually_depth_le, eventually_ge_atTop 1] with n hk hn
  have hp := (scale_mul_start hk).le.trans (dyad_bounds (by omega : n≠0)).1
  have hp' : scale n.log2 * (nearStart n.log2 : ℝ) ≤ n := by unfold scale; exact_mod_cast hp
  exact (div_le_div_iff₀ (by positivity) (scale_pos _)).2 (by linarith only [hp'])

theorem tendsto_shift_ratio : Tendsto (fun n : ℕ ↦ logShift n / log n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ (logShift n - log n) / log n) atTop (𝓝 0) :=
    ((tendsto_log_comp_add_sub_log 2).comp tendsto_natCast_atTop_atTop).div_atTop
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h' := h.add_const 1
  rw [zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
  field_simp [hp.ne']; ring

/-- The even target has exactly one diagonal summand; odd targets have none. -/
def diagonal (n : ℕ) : ℝ := if n%2=0 then w (n/2)^2 else 0

theorem ordered_identity (n : ℕ) :
    ideal n (range (n+1)) = 2 * ideal n (range ((n+1)/2)) + diagonal n := by
  let m := (n+1)/2
  have hm : m ≤ n+1 := by dsimp [m]; omega
  have hmid : ideal n (Ico m (n+1-m)) = diagonal n := by
    by_cases he : n%2 = 0
    · have hm' : m = n/2 := by dsimp [m]; omega
      have h₁ : n+1-m = n/2+1 := by dsimp [m]; omega
      have h₂ : n-n/2 = n/2 := by omega
      rw [h₁, hm', Nat.Ico_succ_singleton]
      simp [ideal, diagonal, he, h₂, pow_two]
    · have hm' : n+1-m = m := by dsimp [m]; omega
      simp [ideal, hm', diagonal, he]
  have h₁ := sum_range_add_sum_Ico (fun a ↦ w a * w (n-a)) (show m ≤ n+1-m by dsimp [m]; omega)
  have h₂ := sum_range_add_sum_Ico (fun a ↦ w a * w (n-a)) (Nat.sub_le (n+1) m)
  have h₃ := E66Weight.right_endpoint_eq_left w hm
  change ideal n (range (n+1)) = 2 * ideal n (range m) + diagonal n
  unfold ideal at hmid ⊢
  linarith only [hmid, h₁, h₂, h₃]

theorem tendsto_diagonal : Tendsto (fun n : ℕ ↦ diagonal n / log n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ 1 / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hb (n : ℕ) : diagonal n ∈ Set.Icc 0 1 := by
    by_cases he : n%2 = 0
    · simp only [diagonal, if_pos he, Set.mem_Icc]
      exact ⟨sq_nonneg _, by simpa using pow_le_pow_left₀ (w_pos _).le (E66Weight.w_le_one (n/2)) 2⟩
    · simp [diagonal, he]
  have hl : ∀ᶠ n : ℕ in atTop, 0 ≤ log (n:ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn; exact log_nonneg (by exact_mod_cast hn)
  exact squeeze_zero' (hl.mono fun n hn ↦ div_nonneg (hb n).1 hn)
    (hl.mono fun n hn ↦ div_le_div_of_nonneg_right (hb n).2 hn) h

theorem tendsto_ordered_ideal : Tendsto (fun n : ℕ ↦ ideal n (range ((n+1)/2)) / log n) atTop (𝓝 (π/2)) := by
  have h : Tendsto (fun n : ℕ ↦ (ideal n (range (n+1)) / log n - diagonal n / log n) / 2) atTop (𝓝 (π/2)) := by
    simpa only [ideal, sub_zero] using (E66Weight.tendsto_w_convolution.sub tendsto_diagonal).div_const 2
  exact h.congr fun n ↦ by rw [ordered_identity]; ring

/-- Even if highly correlated, the removed central macro costs little in the *ideal* sum.
This lemma does not estimate the number of realized edges in it. -/
theorem central_ideal_le {P : SitePlan} {n H : ℕ} (hH : H ≤ centralStart P n) :
    ideal n (central P n) / logShift n ≤ (midQ P n : ℝ) / (H+1) := by
  have hH' := hH.trans (centralStart_le P n)
  have hsum : ideal n (central P n) ≤ ((central P n).card : ℝ) * E66Window.edgeScale n H := by
    apply (sum_le_card_nsmul _ _ _ ?_).trans_eq (nsmul_eq_mul ..)
    intro a ha
    obtain ⟨h₀,h₁⟩ := mem_Ico.mp (show a ∈ Ico (centralStart P n) ((n+1)/2) from ha)
    exact E66Window.w_mul_le_edgeScale (by omega) (hH.trans h₀) (by omega)
  have hs : (H:ℝ)+1 ≤ √(((H:ℝ)+1) * ((n-H:ℕ)+1:ℝ)) := by
    apply le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show H+1≤n-H+1 by omega)) (by positivity)
  have hc : ((central P n).card : ℝ) ≤ midQ P n := by exact_mod_cast central_card_le P n
  have hcap := hsum.trans (mul_le_mul hc (div_le_div_of_nonneg_left (logShift_pos n).le
    (show (0:ℝ)<H+1 by positivity) hs) (E66Window.edgeScale_nonneg ..) (Nat.cast_nonneg _))
  calc
    _ ≤ (midQ P n * (logShift n / (H+1))) / logShift n := div_le_div_of_nonneg_right hcap (logShift_pos n).le
    _ = _ := by field_simp [(logShift_pos n).ne']

theorem NearDyad.trim_room {P : SitePlan} {n k : ℕ} (h : NearDyad P k) (hn : n < 2^(k+1))
    (hroom : 4 * nearStart k ≤ n) : nearStart k ≤ centralStart P n ∧
      2^depth k * midQ P n ≤ nearStart k := by
  have hb := h.buffer (n/2) (by omega) (by omega)
  change 2^depth k * midQ P n ≤ nearStart k at hb
  have hq : midQ P n ≤ nearStart k := (Nat.le_mul_of_pos_left _ (by positivity)).trans hb
  have hm := mid_lt_next P n
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hc : midIdx P n * midQ P n ≤ centralStart P n := le_max_right ..
  exact ⟨by omega, hb⟩

theorem tendsto_central_ideal {P : SitePlan} (hcal : ∀ᶠ k in atTop, NearDyad P k) :
    Tendsto (fun n : ℕ ↦ ideal n (central P n) / log n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ ideal n (central P n) / logShift n) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ ↦ 1 / scale n.log2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_scale.comp tendsto_log2)
    apply squeeze_zero' (.of_forall (fun n ↦ div_nonneg (sum_nonneg fun _ _ ↦ mul_nonneg (w_pos _).le (w_pos _).le)
      (logShift_pos n).le)) _ hi
    filter_upwards [tendsto_log2.eventually hcal, eventually_start_room, eventually_ge_atTop 1] with n hc hr hn
    obtain ⟨hH, hb⟩ := hc.trim_room (dyad_bounds (by omega : n≠0)).2 hr
    have hb' : scale n.log2 * (midQ P n : ℝ) ≤ nearStart n.log2 := by unfold scale; exact_mod_cast hb
    exact (central_ideal_le hH).trans ((div_le_div_iff₀ (by positivity) (scale_pos _)).2 (by linarith only [hb']))
  have h' := h.mul tendsto_shift_ratio
  rw [zero_mul] at h'
  exact h'.congr fun n ↦ div_mul_div_cancel₀ (logShift_pos n).ne'

/-- Removing the sublinear prefix and the single clipped central macro preserves
half of the symmetric convolution limit. -/
theorem tendsto_leftnear_ideal {P : SitePlan} (hcal : ∀ᶠ k in atTop, NearDyad P k) :
    Tendsto (fun n : ℕ ↦ ideal n (leftnear P n n.log2 nearStart) / log n) atTop (𝓝 (π/2)) := by
  have hfar := E66Weight.tendsto_w_endpoint_of_sublinear tendsto_start_sublinear
  have h := (tendsto_ordered_ideal.sub hfar).sub (tendsto_central_ideal hcal)
  simp only [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_log2.eventually hcal, eventually_start_room, eventually_ge_atTop 1] with n hc hr hn
  have hL := (hc.trim_room (dyad_bounds (by omega : n≠0)).2 hr).1
  have hU : centralStart P n ≤ (n+1)/2 := (centralStart_le P n).trans (Nat.div_le_div_right (by omega))
  have h₁ := sum_range_add_sum_Ico (fun a ↦ w a * w (n-a)) hL
  have h₂ := sum_range_add_sum_Ico (fun a ↦ w a * w (n-a)) hU
  have he : ideal n (range ((n+1)/2)) = ideal n (range (nearStart n.log2)) +
      ideal n (leftnear P n n.log2 nearStart) + ideal n (central P n) := by
    unfold ideal leftnear central; linarith only [h₁, h₂]
  rw [he]
  unfold ideal
  ring

/-- The common period needed for this represented pair, not for an unused menu entry. -/
def pairQ (P : SitePlan) (s t : ℕ) : ℕ := max (P.layout s).period (P.layout t).period

/-- `common = true` uses one common maximum for the whole dyad. `false` permits
the sharper (and directly available) two-layout `range_normalized` check. -/
def windowQ (P : SitePlan) (k s t : ℕ) (common : Bool) : ℕ :=
  if common then dyadQ P k else pairQ P s t

/-- The two periodicity certificates and exactly one reflected period of the *physical*
normalized inactive masks. In particular this imposes no pointwise closeness to 1. -/
structure PeriodCheck (P : SitePlan) (n s t : ℕ) (δ : ℝ) (q : ℕ := pairQ P s t) : Prop where
  left : P.MaskDivides s q
  right : P.MaskDivides t q
  mass : (∑ r ∈ range q, P.normalizedMask s r * P.normalizedMask t (n-r)) ∈
    Set.Icc ((1-δ)*q) ((1+δ)*q)

/-- Absolute-discrepancy form of the deterministic mask handoff. -/
theorem PeriodCheck.of_abs {P : SitePlan} {n s t q : ℕ} {δ : ℝ}
    (hs : P.MaskDivides s q) (ht : P.MaskDivides t q)
    (hm : |(∑ r ∈ range q, P.normalizedMask s r * P.normalizedMask t (n-r)) - q| ≤ δ*q) :
    PeriodCheck P n s t δ q := by
  have hh := abs_le.mp hm
  exact ⟨hs, ht, by constructor <;> linarith only [hh.1, hh.2]⟩

theorem PeriodCheck.of_slotsFit {P : SitePlan} {n s t : ℕ} {δ : ℝ}
    (hs : P.InactiveSlotsFit s) (ht : P.InactiveSlotsFit t)
    (hms : P.tagMod s ∣ (P.layout s).period) (hmt : P.tagMod t ∣ (P.layout t).period)
    (hm : (∑ r ∈ range (pairQ P s t), P.normalizedMask s r * P.normalizedMask t (n-r)) ∈
      Set.Icc ((1-δ)*pairQ P s t) ((1+δ)*pairQ P s t)) : PeriodCheck P n s t δ := by
  have hd (u v : ℕ) (h : (P.layout u).period ≤ (P.layout v).period) : (P.layout u).period ∣ (P.layout v).period :=
    Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1<2)).1 h)
  have hds : (P.layout s).period ∣ pairQ P s t := by
    unfold pairQ; rcases le_total (P.layout s).period (P.layout t).period with h | h
    · simpa [max_eq_right h] using hd s t h
    · simp [max_eq_left h]
  have hdt : (P.layout t).period ∣ pairQ P s t := by
    unfold pairQ; rcases le_total (P.layout s).period (P.layout t).period with h | h
    · simp [max_eq_right h]
    · simpa [max_eq_left h] using hd t s h
  exact ⟨P.maskDivides_of_slotsFit (hms.trans hds) hs hds, P.maskDivides_of_slotsFit (hmt.trans hdt) ht hdt, hm⟩

def SiteOK (P : SitePlan) (x : ℕ) : Prop :=
  P.DenomsNonzero (P.era x) x (P.activeLinks (P.era x)) ∧ P.PriceAt (P.era x) x

/-- All hypotheses are local. In particular `check` is invoked only with a witness on
this target, and units and prices need only hold on its two endpoint supports. -/
structure LocalMean (P : SitePlan) (n k : ℕ) (δ : ℝ) (common : Bool := false) : Prop where
  sites : ∀ a ∈ leftnear P n k nearStart, SiteOK P a ∧ SiteOK P (n-a)
  check : ∀ s t, (∃ a ∈ leftnear P n k nearStart, P.era a = s ∧ P.era (n-a) = t) →
    PeriodCheck P n s t δ (windowQ P k s t common)

theorem mean_eq_sum_pieces (P : SitePlan) (n k : ℕ) :
    E66BiGate.mean P n (leftnear P n k nearStart) = ∑ i : Side, E66BiGate.mean P n (nearPiece P n k i) := by
  let f (x : P.Master) (a : ℕ) := P.pricedGateAt (P.era a) a x * P.pricedGateAt (P.era (n-a)) (n-a) x
  have ho (i : Side) (a : ℕ) (ha : a ∈ nearPiece P n k i) : a < n-a :=
    leftnear_ordered (P := P) (k := k) (cutoff := nearStart) (mem_nearPiece.mp ha).1
  have h (x : P.Master) : E66BiGate.mass P n (leftnear P n k nearStart) x =
      ∑ i : Side, E66BiGate.mass P n (nearPiece P n k i) x := calc
    _ = ∑ a ∈ leftnear P n k nearStart, f x a := P.poolMass_inter_eq _ _ (fun _ ha ↦ leftnear_ordered ha) x
    _ = ∑ i : Side, ∑ a ∈ nearPiece P n k i, f x a := (sum_nearPiece P n k (f x)).symm
    _ = _ := sum_congr rfl fun i _ ↦ (P.poolMass_inter_eq n _ (ho i) x).symm
  change (∫ x, E66BiGate.mass P n (leftnear P n k nearStart) x ∂P.tableLaw) = _
  simp_rw [h]
  exact integral_finsetSum _ (fun i _ ↦ E66BiGate.integrable_mass (ho i))

theorem piece_estimate {P : SitePlan} (hmono : Monotone P.era) {n k : ℕ} {δ : ℝ} {common : Bool}
    (hc : NearDyad P k) (hn : n < 2^(k+1)) (hm : LocalMean P n k δ common) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (i : Side) :
    |E66BiGate.mean P n (nearPiece P n k i) - ideal n (nearPiece P n k i)| / logShift n ≤
      π*δ + (5*π+4)/scale k := by
  by_cases hne : (nearPiece P n k i).Nonempty
  · let L := pieceLo n (nearStart k) (dyadCut P k) i
    let U := pieceHi n (centralStart P n) (dyadCut P k) i
    let s := whichEra (P.era (nearStart k)) i.1
    let t := whichEra (P.era (nearStart k)) i.2
    have hsub (a : ℕ) (ha : a ∈ Ico L U) : a ∈ leftnear P n k nearStart :=
      (mem_nearPiece (P := P) (n := n) (k := k) (i := i)).mp ha |>.1
    have he (a : ℕ) (ha : a ∈ Ico L U) : P.era a = s ∧ P.era (n-a) = t := nearPiece_eras hmono hc hn (i := i) ha
    have ho (a : ℕ) (ha : a ∈ Ico L U) : a < n-a := leftnear_ordered (hsub a ha)
    obtain ⟨b, hb⟩ := hne
    have hLU : L < U := nonempty_Ico.mp (show (Ico L U).Nonempty from ⟨b,hb⟩)
    have hL : nearStart k ≤ L := (mem_Ico.mp (hsub L (mem_Ico.mpr ⟨le_rfl,hLU⟩))).1
    have hu : U-1 ∈ Ico L U := mem_Ico.mpr ⟨by omega, by omega⟩
    have hhu := ho (U-1) hu
    have hU : U + nearStart k ≤ n+1 := by omega
    have hpair := hm.check s t ⟨b, hsub b hb, he b hb⟩
    have hH : nearStart k ≤ b := (mem_Ico.mp (hsub b hb)).1
    have hob := ho b hb
    let q := windowQ P k s t common
    have hbl := period_le_dyadQ (P := P) hH ((hob.trans_le (Nat.sub_le n b)).trans hn)
    have hbr := period_le_dyadQ (P := P) (hH.trans hob.le) ((Nat.sub_le n b).trans_lt hn)
    rw [(he b hb).1] at hbl
    rw [(he b hb).2] at hbr
    have hpq : pairQ P s t ≤ dyadQ P k := max_le hbl hbr
    have hmin : pairQ P s t ≤ q := by cases common <;> first | exact le_rfl | exact hpq
    have hmax : q ≤ dyadQ P k := by cases common <;> first | exact le_rfl | exact hpq
    have hbuf := (Nat.mul_le_mul_left (2^depth k) hmax).trans hc.buffer_dyadQ
    have hbuf' : scale k * (q : ℝ) ≤ nearStart k := by unfold scale; exact_mod_cast hbuf
    have hQs := (le_max_left (P.layout s).period (P.layout t).period).trans hmin
    have hQt := (le_max_right (P.layout s).period (P.layout t).period).trans hmin
    have hfull := leftnear_sites hmono n k nearStart
    have haddr (a : ℕ) (ha : a ∈ Ico L U) : P.addrAt s a ≠ P.addrAt t (n-a) := by
      rw [← (he a ha).1, ← (he a ha).2]
      exact (E66BiGate.disjoint_iff ..).1 hfull.sep a (hsub a ha) a (hsub a ha)
    have h₀ (a : ℕ) (ha : a ∈ Ico L U) := (hm.sites a (hsub a ha)).1
    have h₁ (a : ℕ) (ha : a ∈ Ico L U) := (hm.sites a (hsub a ha)).2
    change |(∫ x, (P.host (P.shift x)).mass n (Ico L U ∩ (P.host (P.shift x)).pool n) ∂P.tableLaw) -
      ∑ a ∈ Ico L U, w a * w (n-a)| / logShift n ≤ _
    simp_rw [P.poolMass_window_eq s t n L U ho he]
    exact P.integral_windowScore_estimate_buffer (q := q) s t n L U haddr
      (fun a ha ↦ (he a ha).1 ▸ (h₀ a ha).1) (fun a ha ↦ (he a ha).2 ▸ (h₁ a ha).1)
      (fun a ha ↦ (he a ha).1 ▸ (h₀ a ha).2) (fun a ha ↦ (he a ha).2 ▸ (h₁ a ha).2)
      (scale_pos k) ((P.layout s).period_pos.trans_le hQs) hδ hδ₁ hLU hL hU (by linarith only [hbuf'])
      hQs hQt hpair.left hpair.right hpair.mass
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp only [E66BiGate.mean, E66BiGate.mass, empty_inter, E66Certificate.Host.mass, ideal, sum_empty,
      integral_zero, sub_zero, abs_zero, zero_div]
    exact add_nonneg (mul_nonneg pi_pos.le hδ) (div_nonneg (by positivity) (scale_pos _).le)

/-- Quantitative finite-target comparison on the **actual** pool. Empty windows cost
nothing and require no mask hypothesis. The factor 4 is independent of the target,
periods, number of macros, and relative positions of the cuts. -/
theorem near_estimate {P : SitePlan} (hmono : Monotone P.era) {n k : ℕ} {δ : ℝ} {common : Bool}
    (hc : NearDyad P k) (hn : n < 2^(k+1)) (hm : LocalMean P n k δ common) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    |E66BiGate.mean P n (leftnear P n k nearStart) - ideal n (leftnear P n k nearStart)| / logShift n ≤
      4*(π*δ + (5*π+4)/scale k) := by
  have he : ideal n (leftnear P n k nearStart) = ∑ i : Side, ideal n (nearPiece P n k i) :=
    (sum_nearPiece P n k _).symm
  let f (i : Side) := E66BiGate.mean P n (nearPiece P n k i) - ideal n (nearPiece P n k i)
  rw [mean_eq_sum_pieces, he, ← sum_sub_distrib]
  calc
    _ ≤ (∑ i : Side, |f i|) / logShift n := div_le_div_of_nonneg_right (abs_sum_le_sum_abs f _) (logShift_pos n).le
    _ = ∑ i : Side, |f i| / logShift n := sum_div ..
    _ ≤ ∑ _i : Side, (π*δ + (5*π+4)/scale k) := sum_le_sum fun i _ ↦ piece_estimate hmono hc hn hm hδ hδ₁ i
    _ = _ := by simp [Side]; ring

/-- Limit on the original infinite master-table law, with the ordinary `log n`.
The calendar facts and the one-period/pricing inputs are *eventual dyadic* facts,
uniform in the targets of a dyad. There is no estimate of a central raw count here. -/
theorem tendsto_leftnear_mean {P : SitePlan} (hmono : Monotone P.era)
    (hcal : ∀ᶠ k in atTop, NearDyad P k) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h₀ : ∀ᶠ k in atTop, 0 ≤ δ k) {common : Bool}
    (hlocal : ∀ᶠ k in atTop, ∀ n, 2^k ≤ n → n < 2^(k+1) → LocalMean P n k (δ k) common) :
    Tendsto (fun n : ℕ ↦ (∫ x, (P.host (P.shift x)).mass n
      (leftnear P n n.log2 nearStart ∩ (P.host (P.shift x)).pool n) ∂P.tableLaw) / log n)
      atTop (𝓝 (π/2)) := by
  let M (n : ℕ) := E66BiGate.mean P n (leftnear P n n.log2 nearStart)
  let I (n : ℕ) := ideal n (leftnear P n n.log2 nearStart)
  have rhs : Tendsto (fun n : ℕ ↦ 4*(π*δ n.log2 + (5*π+4)/scale n.log2)) atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ ↦ (5*π+4) / scale n.log2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_scale.comp tendsto_log2)
    simpa only [Function.comp_apply, mul_zero, add_zero] using (((hδ.comp tendsto_log2).const_mul π).add hs).const_mul 4
  have herr : Tendsto (fun n : ℕ ↦ (M n - I n) / logShift n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero' (.of_forall (fun _ ↦ abs_nonneg _)) _ rhs
    filter_upwards [tendsto_log2.eventually hcal, tendsto_log2.eventually hlocal,
      tendsto_log2.eventually h₀, (hδ.comp tendsto_log2).eventually_lt_const zero_lt_one,
      eventually_ge_atTop 1] with n hc hl h₀' h₁' hn
    obtain ⟨hlo,hhi⟩ := dyad_bounds (by omega : n≠0)
    rw [abs_div, abs_of_pos (logShift_pos n)]
    exact near_estimate hmono hc hhi (hl n hlo hhi) h₀' h₁'.le
  have he : Tendsto (fun n : ℕ ↦ (M n - I n) / log n) atTop (𝓝 0) := by
    have h := herr.mul tendsto_shift_ratio
    rw [zero_mul] at h
    exact h.congr fun n ↦ div_mul_div_cancel₀ (logShift_pos n).ne'
  have h := he.add (tendsto_leftnear_ideal hcal)
  rw [zero_add] at h
  exact h.congr fun n ↦ by change (M n-I n)/log n + I n/log n = M n/log n; ring

end E66Near
