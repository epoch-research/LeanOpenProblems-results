import Submission.Spacetime

/-!
# Extremal event density per unit line cost

A wire of intercept `b` pays `max 0 (1 - |b|)`, and the cost is obtained by taking a
limit of finite patch sums. Choose an extreme invariant law with optimal density to
cost ratio. Among the nonempty extreme optimizers we require density less than twice
the infimum. This suffices to preclude splitting into two nonempty optimizers by a
measurable coloring constant along each marked meeting.
-/

/- Local finiteness of fine scenes and stabilization of their patch bills. -/
namespace Four.Scene
noncomputable section
open Filter MeasureTheory

variable {g : ℝ} {x : Scene g}

lemma Fine.shift (hx : x.Fine) (j : Z) : ((act g).shift j x).Fine := by
  intro i
  simpa only [(act g).add] using hx (i+j)

lemma measurableSet_fine : MeasurableSet {x : Scene g | x.Fine} := by
  have h : ∀ x : Scene g, x.Fine ↔
      ∀ j : Z, ∃ k : ℕ, ∀ n : ℕ, bill n ((act g).shift j x) ≤ (k : ℝ) := by
    intro x
    refine forall_congr' fun j => ?_
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨k, hk⟩ := exists_nat_ge b
      exact ⟨k, fun n => (hb ⟨n, rfl⟩).trans hk⟩
    · rintro ⟨k, hk⟩
      refine ⟨(k : ℝ), ?_⟩
      rintro _ ⟨n, rfl⟩
      exact hk n
  simp only [h, Set.ofPred_forall, Set.ofPred_exists]
  refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun k =>
    MeasurableSet.iInter fun n => ?_
  exact measurableSet_le ((cont_bill n).comp ((act g).cont j)).measurable measurable_const

lemma eventually_patch (x : Scene g) (S : Finset Wire) (hs : (S : Set Wire) ⊆ x.lines) :
    ∀ᶠ n : ℕ in atTop, S ⊆ x.patch (sq n) := by
  change ∀ᶠ n : ℕ in atTop, ∀ l ∈ S, l ∈ x.patch (sq n)
  refine (eventually_all_finset S).mpr fun l hl => ?_
  obtain ⟨i, hi, k, hk⟩ := hs hl
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖i‖)] with n hn
  exact x.mem_patch.mpr ⟨i, mem_sq.mpr hn, hi, k, hk⟩

-- In the central half-window every wire costs at least half a unit.
private lemma finite_half (hx : x.Fine) : (x.window (1/2)).Finite := by
  have h0 := hx 0
  rw [(act g).zero] at h0
  obtain ⟨B, hB⟩ := h0
  by_contra h
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * B)
  obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq h N
  obtain ⟨n, hn⟩ := (x.eventually_patch S (fun _ hl => (hS hl).1)).exists
  have hbound : (N : ℝ) * (1/2) ≤ B := calc
    (N : ℝ) * (1/2) = ∑ _l ∈ S, (1/2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ ∑ l ∈ S, tent l.b := by
      refine Finset.sum_le_sum fun l hl => le_max_of_le_right ?_
      linarith [(hS hl).2]
    _ ≤ bill n x := Finset.sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => tent_nn _
    _ ≤ B := hB ⟨n, rfl⟩
  linarith

lemma Fine.finite (hx : x.Fine) (R : ℝ) : (x.window R).Finite := by
  -- Take the inverse images of half-windows under vertical translations.
  let W : ℤ → Set Wire := fun k =>
    Wire.move (0,k) ⁻¹' ((act g).shift (0,k) x).window (1/2)
  have hw : ∀ k, (W k).Finite := fun k =>
    (finite_half (hx.shift (0,k))).preimage (Wire.move_inj (0,k)).injOn
  refine ((Set.finite_Icc ⌈-(R+1/2)⌉ ⌊R+1/2⌋).biUnion (t := W) fun k _ => hw k).subset ?_
  rintro l ⟨hl, hb⟩
  have hr := abs_sub_round l.b
  have hk : round l.b ∈ Set.Icc ⌈-(R+1/2)⌉ ⌊R+1/2⌋ := by
    rw [Set.mem_Icc, Int.ceil_le, Int.le_floor]
    constructor <;> linarith [abs_le.mp hb, abs_le.mp hr]
  refine Set.mem_biUnion hk ?_
  change l.move (0, round l.b) ∈ ((act g).shift (0, round l.b) x).window (1/2)
  refine ⟨?_, ?_⟩
  · rw [lines_shift]
    exact ⟨l, hl, rfl⟩
  · simpa [Wire.b, Wire.move, Wire.off, up] using hr

lemma Fine.mem (hx : x.Fine) {R : ℝ} {l : Wire} :
    l ∈ x.win R ↔ l ∈ x.lines ∧ |l.b| ≤ R := by
  rw [win, dif_pos (hx.finite R)]
  exact (hx.finite R).mem_toFinset

lemma Fine.win_eventually (hx : x.Fine) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, x.win R ⊆ x.patch (sq n) :=
  x.eventually_patch (x.win R) fun _ hl => (hx.mem.mp hl).1

lemma Fine.bill_eventually (hx : x.Fine) :
    ∀ᶠ n : ℕ in atTop, bill n x = read (fun _ => 1) x := by
  filter_upwards [hx.win_eventually 1] with n hn
  rw [read, if_pos hx]
  simp only [bill, mul_one]
  refine (Finset.sum_subset hn ?_).symm
  intro l hl h
  exact tent_eq_zero (le_of_not_ge fun hb => h (hx.mem.mpr ⟨x.patch_sub _ hl, hb⟩))

lemma Fine.bill_le (hx : x.Fine) (n : ℕ) : bill n x ≤ read (fun _ => 1) x := by
  obtain ⟨m, hm, he⟩ := ((eventually_ge_atTop n).and hx.bill_eventually).exists
  exact (x.bill_mono hm).trans_eq he

end
end Four.Scene

/- Integer translates of the tent function and their sums along wires in a lattice square. -/
namespace Four
noncomputable section
open Finset

/-- Only the floor and its successor can contribute, with complementary weights. -/
private lemma tent_sum_union (s : Finset ℤ) (b : ℝ) :
    ∑ i ∈ s ∪ {⌊b⌋, ⌊b⌋ + 1}, tent (b - i) = 1 := by
  calc
    _ = ∑ i ∈ ({⌊b⌋, ⌊b⌋ + 1} : Finset ℤ), tent (b - i) := by
      symm
      refine sum_subset subset_union_right ?_
      intro i _ hi
      apply tent_eq_zero
      refine le_of_not_gt fun h => hi ?_
      obtain ⟨h₁, h₂⟩ := abs_lt.mp h
      have hlo : ⌊b⌋ < i + 1 := Int.floor_lt.mpr (by push_cast; linarith)
      have hhi : i - 1 ≤ ⌊b⌋ := Int.le_floor.mpr (by push_cast; linarith)
      simp only [mem_insert, mem_singleton]
      omega
    _ = 1 := by
      have h₀ := Int.fract_nonneg b
      have h₁ := (Int.fract_lt_one b).le
      rw [sum_pair (by omega : ⌊b⌋ ≠ ⌊b⌋ + 1), Int.cast_add, Int.cast_one,
        ← sub_sub, Int.self_sub_floor]
      unfold tent
      rw [abs_of_nonneg h₀, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h₁),
        max_eq_right (sub_nonneg.mpr h₁), sub_sub_cancel, max_eq_right h₀, sub_add_cancel]

lemma tent_sum_le (s : Finset ℤ) (b : ℝ) : ∑ i ∈ s, tent (b - i) ≤ 1 := by
  rw [← tent_sum_union s b]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => tent_nn _

lemma tent_sum_eq (s : Finset ℤ) (b : ℝ) (h : ∀ i : ℤ, |b - i| < 1 → i ∈ s) :
    ∑ i ∈ s, tent (b - i) = 1 := by
  rw [← tent_sum_union s b]
  exact sum_subset subset_union_left fun i _ hi =>
    tent_eq_zero (le_of_not_gt fun h' => hi (h i h'))

lemma tent_sum_Icc {n : ℕ} {b : ℝ} (h : |b| ≤ (n : ℝ)) :
    ∑ i ∈ Icc (-(n : ℤ)) (n : ℤ), tent (b - i) = 1 := by
  apply tent_sum_eq
  intro i hi
  have hi' : |(i : ℝ)| < (n : ℝ) + 1 := by
    simpa only [sub_sub_cancel] using
      (abs_sub b (b - i)).trans_lt (add_lt_add_of_le_of_lt h hi)
  rw [mem_Icc, ← abs_le, ← Int.lt_add_one_iff]
  exact_mod_cast hi'

private lemma sum_Icc_one (n : ℕ) :
    ∑ _i ∈ Icc (-(n : ℤ)) (n : ℤ), (1 : ℝ) = 2 * (n : ℝ) + 1 := by
  have hc : (Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  simp [hc]

private lemma Wire.tent_columns (l : Wire) (n : ℕ) :
    ∑ j ∈ sq n, tent (l.off (up j)) =
      ∑ i ∈ Icc (-(n : ℤ)) (n : ℤ), ∑ k ∈ Icc (-(n : ℤ)) (n : ℤ),
        tent (l.b + i * l.v - k) := by
  simp only [sq, Icc_prod_def, sum_product, Wire.off, up]

lemma Wire.tent_upper (l : Wire) (n : ℕ) :
    ∑ j ∈ sq n, tent (l.off (up j)) ≤ 2 * (n : ℝ) + 1 := by
  rw [l.tent_columns, ← sum_Icc_one]
  exact sum_le_sum fun _ _ => tent_sum_le _ _

lemma Wire.tent_lower (l : Wire) {n m : ℕ} (hm : m ≤ n) (h : |l.b| + (m : ℝ) ≤ n) :
    2 * (m : ℝ) + 1 ≤ ∑ j ∈ sq n, tent (l.off (up j)) := by
  rw [l.tent_columns, ← sum_Icc_one]
  have hmn : (m : ℤ) ≤ n := Int.ofNat_le.mpr hm
  have hsub := Icc_subset_Icc (neg_le_neg hmn) hmn
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    sum_nonneg fun _ _ => tent_nn _)
  refine sum_le_sum fun i hi => (tent_sum_Icc ?_).ge
  have hi' : |(i : ℝ)| ≤ (m : ℝ) := by exact_mod_cast (abs_le.mpr (mem_Icc.mp hi))
  refine (abs_add_le ..).trans (le_trans ?_ h)
  rw [abs_mul]
  exact add_le_add le_rfl ((mul_le_of_le_one_right (abs_nonneg _) l.hue.bound).trans hi')

end
end Four

/- Finite spending gives almost sure fineness and identifies the limiting charge. -/
namespace Four.Scene
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

variable {g a : ℝ} {μ : Law g}

private lemma integrable_bill (μ : Law g) (n : ℕ) :
    Integrable (bill n) (μ : Measure (Scene g)) :=
  (cont_bill n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

-- Take the supremum in the extended nonnegative reals before knowing finiteness.
private def billSup (x : Scene g) : ℝ≥0∞ := ⨆ n, ENNReal.ofReal (bill n x)

private lemma measurable_billSup : Measurable (billSup (g := g)) :=
  Measurable.iSup fun n => (cont_bill n).measurable.ennreal_ofReal

private lemma Spend.lintegral_billSup_ne_top (h : Spend μ a) :
    (∫⁻ x, billSup x ∂(μ : Measure (Scene g))) ≠ ∞ := by
  have hm : Monotone (fun n (x : Scene g) => ENNReal.ofReal (bill n x)) :=
    fun _ _ hnm x => ENNReal.ofReal_le_ofReal (x.bill_mono hnm)
  unfold billSup
  rw [lintegral_iSup (fun n => (cont_bill n).measurable.ennreal_ofReal) hm]
  refine ne_of_lt (lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := a)))
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_bill μ n)
    (Eventually.of_forall fun x => x.bill_nn n)]
  exact ENNReal.ofReal_le_ofReal (h n)

theorem Spend.fine (h : Spend μ a) (hi : μ ∈ Invar g) :
    ∀ᵐ x ∂(μ : Measure (Scene g)), Fine x := by
  have hf := ae_lt_top measurable_billSup h.lintegral_billSup_ne_top
  unfold Fine
  refine ae_all_iff.mpr fun j => ?_
  filter_upwards [(hi j).quasiMeasurePreserving.ae hf] with x hx
  let y := (act g).shift j x
  refine ⟨(billSup y).toReal, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp
    (le_iSup (fun m => ENNReal.ofReal (bill m y)) n)

theorem Spend.integrable (h : Spend μ a) (hi : μ ∈ Invar g) :
    Integrable (read (fun _ => 1)) (μ : Measure (Scene g)) := by
  refine (integrable_toReal_of_lintegral_ne_top measurable_billSup.aemeasurable
    h.lintegral_billSup_ne_top).congr ?_
  filter_upwards [h.fine hi] with x hx
  obtain ⟨n, hn⟩ := hx.bill_eventually.exists
  have he : billSup x = ENNReal.ofReal (bill n x) := by
    refine le_antisymm (iSup_le fun m => ?_) (le_iSup (fun m => ENNReal.ofReal (bill m x)) n)
    exact ENNReal.ofReal_le_ofReal ((hx.bill_le m).trans_eq hn.symm)
  change (billSup x).toReal = read (fun _ => 1) x
  rw [he, ENNReal.toReal_ofReal (x.bill_nn n), hn]

theorem Spend.charge_limit (h : Spend μ a) (hi : μ ∈ Invar g) :
    Tendsto (charge μ) atTop (𝓝 (∫ x, read (fun _ => 1) x ∂(μ : Measure (Scene g)))) := by
  refine integral_tendsto_of_tendsto_of_monotone (integrable_bill μ) (h.integrable hi)
    (Eventually.of_forall fun x => x.bill_mono) ?_
  filter_upwards [h.fine hi] with x hx
  exact tendsto_const_nhds.congr' (EventuallyEq.symm hx.bill_eventually)

theorem Spend.le (h : Spend μ a) (hi : μ ∈ Invar g) :
    (∫ x, read (fun _ => 1) x ∂(μ : Measure (Scene g))) ≤ a :=
  le_of_tendsto' (h.charge_limit hi) h

end
end Four.Scene

/- Finite-patch observations and measurable readings of a scene. -/
namespace Four.Scene
noncomputable section
open MeasureTheory Filter Topology Finset

variable {g : ℝ}

def obs (f : Hue → ℝ) (n : ℕ) (x : Scene g) :=
  ∑ l ∈ x.patch (sq n), tent l.b * f l.hue

@[fun_prop] theorem cont_obs (n : ℕ) {f : Hue → ℝ} (hf : Continuous f) :
    Continuous (obs (g := g) f n) :=
  continuous_patch_sum (sq n) (x := id) continuous_id (F := fun _ l => tent l.b * f l.hue)
    ((cont_tent.comp continuous_snd.snd.fst).mul (hf.comp continuous_snd.fst))

lemma Fine.obs_eventually {x : Scene g} (hx : x.Fine) (f : Hue → ℝ) :
    ∀ᶠ n : ℕ in atTop, obs f n x = read f x := by
  filter_upwards [hx.win_eventually 1] with n hn
  rw [read, if_pos hx, obs]
  refine (sum_subset hn ?_).symm
  intro l hl h
  have hb : 1 ≤ |l.b| := le_of_not_ge fun hb => h (hx.mem.mpr ⟨x.patch_sub _ hl, hb⟩)
  rw [tent_eq_zero hb, zero_mul]

private lemma abs_sum_tent_le (s : Finset Wire) (f : C(Hue, ℝ)) :
    |∑ l ∈ s, tent l.b * f l.hue| ≤ ‖f‖ * ∑ l ∈ s, tent l.b := by
  rw [mul_comm ‖f‖, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [abs_mul, abs_of_nonneg (tent_nn _), ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (tent_nn _)

lemma Fine.obs_diff {x : Scene g} (hx : x.Fine) (f : C(Hue, ℝ)) (n : ℕ) :
    |read f x - obs f n x| ≤ ‖f‖ * (read (fun _ => 1) x - bill n x) := by
  classical
  obtain ⟨m, hnm, ho, hb⟩ :=
    ((eventually_ge_atTop n).and ((hx.obs_eventually f).and hx.bill_eventually)).exists
  have hsq : sq n ⊆ sq m := fun i hi => mem_sq.mpr ((mem_sq.mp hi).trans (by exact_mod_cast hnm))
  have hs := x.patch_mono hsq
  rw [← ho, ← hb]
  unfold obs bill
  rw [← sum_sdiff_eq_sub hs, ← sum_sdiff_eq_sub hs]
  exact abs_sum_tent_le _ f

theorem measurable_read {f : Hue → ℝ} (hf : Continuous f) : Measurable (read (g := g) f) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n => {x : Scene g | x.Fine}.indicator (obs f n))
    (fun n => (cont_obs n hf).measurable.indicator measurableSet_fine) ?_
  refine tendsto_pi_nhds.mpr fun x => tendsto_nhds_of_eventually_eq ?_
  by_cases hx : x.Fine
  · filter_upwards [hx.obs_eventually f] with n hn
    simp [Set.indicator, hx, hn]
  · exact Eventually.of_forall fun n => by simp [Set.indicator, hx, read]

theorem read_nn (x : Scene g) : 0 ≤ read (fun _ => 1) x := by
  by_cases hx : x.Fine
  · exact (x.bill_nn 0).trans (hx.bill_le 0)
  · simp [read, hx]

theorem read_sub_le (f h : C(Hue, ℝ)) (x : Scene g) :
    |read f x - read h x| ≤ ‖f - h‖ * read (fun _ => 1) x := by
  by_cases hx : x.Fine
  · simpa only [read, if_pos hx, mul_one, ContinuousMap.sub_apply, mul_sub, sum_sub_distrib]
      using abs_sum_tent_le (x.win 1) (f - h)
  · simp [read, hx]

theorem read_le (f : C(Hue, ℝ)) (x : Scene g) : |read f x| ≤ ‖f‖ * read (fun _ => 1) x := by
  have hzero : read (0 : C(Hue, ℝ)) x = 0 := by simp [read]
  simpa only [hzero, sub_zero] using read_sub_le f 0 x

theorem integrable_read {μ : Measure (Scene g)} (h : Integrable (read (fun _ => 1)) μ)
    (f : C(Hue, ℝ)) : Integrable (read f) μ := by
  refine (h.const_mul ‖f‖).mono' (measurable_read f.continuous).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using read_le f x

end
end Four.Scene

/- Obtain an invariant scene law from arbitrarily large dense spaced tables. -/
namespace Four
noncomputable section
open MeasureTheory Filter Topology Finset

/-- Averaging a point mass tests a function by its orbit average. -/
lemma Act.integral_boxLaw_dirac {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [MeasurableSingletonClass X]
    (T : Act X) (n : ℕ) (x : X) {f : X → ℝ} (hf : Continuous f) :
    (∫ y, f y ∂(T.boxLaw n (diracProba x) : Measure X)) = T.avg n f x :=
  (T.integral_boxLaw n (diracProba x) ⟨f, hf⟩).trans (integral_dirac (T.avg n f) x)

namespace Scene
variable {g : ℝ}

private lemma initial_density {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (x : Scene g) (he : δ * (n : ℝ)^2 ≤ ((sq n).filter x.live).card) :
    δ / 9 ≤ density ((act g).boxLaw n (diracProba x)) := by
  rw [density, Act.integral_boxLaw_dirac _ _ _ cont_event, Act.avg]
  have hsum : ∑ j ∈ sq n, event ((act g).shift j x) = (((sq n).filter x.live).card : ℝ) := by
    simp only [event, live_shift, zero_add, sum_boole]
  rw [hsum, le_div_iff₀ (by exact_mod_cast sq_card_pos n)]
  refine le_trans ?_ he
  rw [sq_card]
  push_cast
  have hr : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ δ / 9 * (3 * (n : ℝ))^2 := by gcongr; linarith
    _ = _ := by ring

-- A patch in a translate only charges wires from the original finite list.
private lemma initial_bill (x : Scene g) (L : Finset Wire) (hL : x.lines = ↑L) (m : ℕ) (j : Z) :
    bill m ((act g).shift j x) ≤ ∑ l ∈ L, tent (l.off (up j)) := by
  classical
  have hs : ((act g).shift j x).patch (sq m) ⊆ L.image (Wire.move j) := by
    intro l hl
    have h := ((act g).shift j x).patch_sub (sq m) hl
    rw [lines_shift, hL] at h
    exact mem_image.mpr h
  calc
    _ ≤ ∑ l ∈ L.image (Wire.move j), tent l.b :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => tent_nn _
    _ = _ := sum_image (Wire.move_inj j).injOn

private lemma initial_spend (x : Scene g) (L : Finset Wire) (hL : x.lines = ↑L)
    {n : ℕ} (hcard : L.card ≤ 4*n) : Spend ((act g).boxLaw n (diracProba x)) 10 := by
  intro m
  rw [charge, Act.integral_boxLaw_dirac _ _ _ (cont_bill m), Act.avg,
    div_le_iff₀ (by exact_mod_cast sq_card_pos n)]
  calc
    _ ≤ ∑ j ∈ sq n, ∑ l ∈ L, tent (l.off (up j)) :=
      sum_le_sum fun j _ => initial_bill x L hL m j
    _ = ∑ l ∈ L, ∑ j ∈ sq n, tent (l.off (up j)) := sum_comm
    _ ≤ ∑ _l ∈ L, (2 * (n : ℝ) + 1) := sum_le_sum fun l _ => l.tent_upper n
    _ = (L.card : ℝ) * (2 * (n : ℝ) + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 4 * (n : ℝ) * (2 * (n : ℝ) + 1) := by gcongr; exact_mod_cast hcard
    _ ≤ _ := by
      rw [sq_card]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Dense spaced tables yield an invariant scene law of positive density
with a uniform bound for all the finite charges. -/
theorem startLemma : StartLemma := by
  rintro ⟨δ, g, hδ, hg, h⟩
  refine ⟨g, hg, ?_⟩
  have hfreq : ∃ᶠ n : ℕ in atTop, ∃ ν : Law g,
      δ / 9 ≤ density ((act g).boxLaw n ν) ∧ Spend ((act g).boxLaw n ν) 10 := by
    refine frequently_atTop.mpr fun N => ?_
    obtain ⟨n, hn, T, hb, hband, hspace⟩ := h (max N 1)
    obtain ⟨x, L, hL, hcard, he⟩ := Four.embed T hb hband hspace
    refine ⟨n, (le_max_left _ _).trans hn, diracProba x, ?_, initial_spend x L hL hcard⟩
    exact initial_density hδ ((le_max_right _ _).trans hn) x (hb.2.trans (by exact_mod_cast he))
  obtain ⟨r, hr, hgood⟩ := extraction_of_frequently_atTop hfreq
  choose ν hd hs using hgood
  -- Reindex the starting laws by radius, extending arbitrarily off the chosen radii.
  obtain ⟨laws, rfl⟩ := hr.injective.surjective_comp_right' ν ν
  obtain ⟨μ, φ, hφ, ht⟩ :=
    CompactSpace.tendsto_subseq (fun k => (act g).boxLaw (r k) (laws (r k)))
  refine ⟨μ, ?_, ?_, ?_⟩
  · exact (act g).boxLaw_limit_inv (l := Filter.map (r ∘ φ) atTop)
      (hr.comp hφ).tendsto_atTop laws (tendsto_map'_iff.mpr ht)
  · have hden : δ / 9 ≤ density μ := ge_of_tendsto ((cont_density.tendsto μ).comp ht)
      (Eventually.of_forall fun k => hd (φ k))
    exact lt_of_lt_of_le (by positivity) hden
  · intro m
    exact le_of_tendsto (((cont_charge m).tendsto μ).comp ht)
      (Eventually.of_forall fun k => hs (φ k) m)

end Scene
end
end Four

/- A quadratic density bound for extreme invariant scene laws. -/
namespace Four.Scene
noncomputable section
open Finset Filter Topology MeasureTheory

variable {g : ℝ}

private lemma eq_of_two_hits {l m p q : P} (hv : l.1 < m.1)
    (hp : Hits l p) (hp' : Hits m p) (hq : Hits l q) (hq' : Hits m q) : p = q := by
  unfold Hits at hp hp' hq hq'
  have ht : p.1 = q.1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hv.ne)
    rw [mul_sub, mul_sub]
    linarith only [hp, hp', hq, hq']
  exact Prod.ext ht (by rw [hp, hq, ht])

/-- Each live site is determined by the two incident wires in slots 0 and 1. -/
private lemma live_count_le (hg : 0 < g) (x : Scene g) (s : Finset Z) :
    (s.filter x.live).card ≤ (x.patch s).card ^ 2 := by
  rw [pow_two, ← card_product]
  refine card_le_card_of_injOn (fun i => (x.line i 0, x.line i 1)) ?_ ?_
  · intro i hi
    obtain ⟨his, hi⟩ := mem_filter.mp hi
    exact mem_product.mpr ⟨x.mem_patch.mpr ⟨i, his, hi, 0, rfl⟩,
      x.mem_patch.mpr ⟨i, his, hi, 1, rfl⟩⟩
  · intro i hi j hj h
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    obtain ⟨h₀, h₁⟩ := Prod.mk.inj h
    have hv : (x.line i 0).v < (x.line i 1).v :=
      (lt_add_of_pos_right _ hg).trans_le (x.gap (x.line_mem hi' 0) (x.line_mem hi' 1)
        (show (0 : Slot) < 1 by decide))
    have hp : x.pos i = x.pos j := eq_of_two_hits (l := (x.line i 0).pt)
      (m := (x.line i 1).pt) hv (x.hits i 0) (x.hits i 1)
      (by rw [h₀]; exact x.hits j 0) (by rw [h₁]; exact x.hits j 1)
    by_contra hne
    have hs : 3 ≤ ‖x.pos i - x.pos j‖ := x.good.sep i hi' j hj' hne
    rw [hp, sub_self, norm_zero] at hs
    norm_num at hs

private lemma sqrt_avg_event_le (hg : 0 < g) (x : Scene g) (n : ℕ) :
    √((act g).avg n event x) ≤ (x.patch (sq n)).card / (2 * (n : ℝ) + 1) := by
  have hs : ∑ i ∈ sq n, event ((act g).shift i x) ≤ ((x.patch (sq n)).card : ℝ)^2 := by
    simp only [event, live_shift, zero_add, sum_boole]
    exact_mod_cast live_count_le hg x (sq n)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [Act.avg, sq_card, div_pow]
  push_cast
  exact div_le_div_of_nonneg_right hs (by positivity)

private lemma patch_intercept (x : Scene g) {n : ℕ} {l : Wire} (hl : l ∈ x.patch (sq n)) :
    |l.b| ≤ 2 * ((n : ℝ) + 1) := by
  obtain ⟨i, hi, _, k, rfl⟩ := x.mem_patch.mp hl
  have hp : ‖x.pos i‖ ≤ (n : ℝ) + 1 := by
    have h := norm_add_le (x.pos i - up i) (up i)
    rw [sub_add_cancel, up_norm] at h
    linarith only [h, x.bound i, mem_sq.mp hi]
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hp
  change |(x.pos i).2 - (x.pos i).1 * (x.line i k).v| ≤ _
  rw [two_mul]
  refine (abs_sub _ _).trans (add_le_add hp.2 ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (x.line i k).hue.bound).trans hp.1

-- All wires of the original patch still appear in the larger shifted patch.
private lemma shifted_bill_lower (x : Scene g) {n : ℕ} {j : Z} (hj : j ∈ sq (8*n)) :
    ∑ l ∈ x.patch (sq n), tent (l.off (up j)) ≤ bill (10*n) ((act g).shift j x) := by
  classical
  have hs : sq n ⊆ (sq (10*n)).map (Equiv.addRight j).toEmbedding := by
    intro i hi
    refine mem_map.mpr ⟨i-j, mem_sq.mpr ?_, sub_add_cancel i j⟩
    refine (norm_sub_le_of_le (mem_sq.mp hi) (mem_sq.mp hj)).trans ?_
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [bill, patch_shift, sum_image (Wire.move_inj j).injOn]
  exact sum_le_sum_of_subset_of_nonneg (x.patch_mono hs) fun _ _ _ => tent_nn _

/-- Summing bills over shifts collects at least `2*n+1` per original wire. -/
private lemma sum_bill_lower (x : Scene g) {n : ℕ} (hn : 1 ≤ n) :
    (x.patch (sq n)).card * (2 * (n : ℝ) + 1) ≤
      ∑ j ∈ sq (8*n), bill (10*n) ((act g).shift j x) := by
  calc
    _ = ∑ _l ∈ x.patch (sq n), (2 * (n : ℝ) + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ l ∈ x.patch (sq n), ∑ j ∈ sq (8*n), tent (l.off (up j)) := by
      refine sum_le_sum fun l hl => l.tent_lower (by omega) ?_
      have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast
      linarith only [patch_intercept x hl, hn']
    _ = ∑ j ∈ sq (8*n), ∑ l ∈ x.patch (sq n), tent (l.off (up j)) := sum_comm
    _ ≤ _ := sum_le_sum fun _ hj => shifted_bill_lower x hj

private lemma sqrt_avg_event_le_bill (hg : 0 < g) (x : Scene g) {n : ℕ} (hn : 1 ≤ n) :
    √((act g).avg n event x) ≤ 300 * (act g).avg (8*n) (bill (10*n)) x := by
  refine (sqrt_avg_event_le hg x n).trans ?_
  rw [Act.avg, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (sq_card_pos _))]
  have hc : ((sq (8*n)).card : ℝ) ≤ 300 * (2 * (n : ℝ) + 1)^2 := by
    rw [sq_card]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ (x.patch (sq n)).card * (300 * (2 * (n : ℝ) + 1)^2) :=
      mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
    _ = 300 * ((x.patch (sq n)).card * (2 * (n : ℝ) + 1)) * (2 * (n : ℝ) + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_bill_lower x hn)
      (by norm_num)) (by positivity)

-- Compare the target density with the local event average, keeping an L¹ error.
private lemma density_comparison (d e : ℝ) : d ≤ |e - d| + √d * √e := by
  have h (r : ℝ) : r ≤ √r * √r := by
    rw [← pow_two, Real.sq_sqrt']
    exact le_max_left ..
  rcases le_total d e with hde | hed
  · refine (h d).trans (le_add_of_nonneg_of_le (abs_nonneg _) ?_)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hde) (Real.sqrt_nonneg _)
  · have hm : e ≤ √d * √e := (h e).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hed) (Real.sqrt_nonneg _))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hed)]
    linarith only [hm]

private lemma density_le_sqrt (hg : 0 < g) {μ : Law g} (hμ : Extremal (Invar g) μ)
    {a : ℝ} (ha : Spend μ a) : density μ ≤ √(density μ) * 300 * a := by
  have he : Integrable event (μ : Measure (Scene g)) :=
    cont_event.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlim := ((act g).avg_L1 hμ he).add_const (√(density μ) * 300 * a)
  rw [zero_add] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hb : Integrable (bill (10*n)) (μ : Measure (Scene g)) :=
    (cont_bill _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun x => |(act g).avg n event x - density μ|) (μ : Measure (Scene g)) :=
    (((act g).integrable_avg n hμ.1 he).sub (integrable_const _)).abs
  have hi' : Integrable (fun x => √(density μ) * 300 * (act g).avg (8*n) (bill (10*n)) x)
      (μ : Measure (Scene g)) := ((act g).integrable_avg _ hμ.1 hb).const_mul _
  calc
    density μ = ∫ _x, density μ ∂(μ : Measure (Scene g)) := by
      rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ x, |(act g).avg n event x - density μ| +
        √(density μ) * 300 * (act g).avg (8*n) (bill (10*n)) x ∂(μ : Measure (Scene g)) := by
      refine integral_mono (integrable_const _) (hi.add hi') fun x => ?_
      refine (density_comparison _ _).trans (add_le_add le_rfl ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sqrt_avg_event_le_bill hg x hn) (Real.sqrt_nonneg _)
    _ = (∫ x, |(act g).avg n event x - density μ| ∂(μ : Measure (Scene g))) +
        √(density μ) * 300 * charge μ (10*n) := by
      rw [integral_add hi hi', integral_const_mul, (act g).integral_avg _ hμ.1 hb, charge]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (ha (10*n)) (by positivity))

/-- Under an extreme invariant law, a uniform bound on charges controls the
    event density quadratically, with a constant independent of the gap. -/
theorem quadLemma : QuadLemma := by
  intro g hg
  refine ⟨(300 : ℝ)^2, by norm_num, ?_⟩
  intro μ hμ a ha
  have h := density_le_sqrt hg hμ ha
  have hd : 0 ≤ density μ := integral_nonneg (fun x => by unfold event; split <;> simp)
  nlinarith only [h, Real.sq_sqrt hd, sq_nonneg (√(density μ) - 300 * a)]

end
end Four.Scene

/-
# Optimizing the price

At a fixed price, maximize the uniform lower bound on density minus price times
charge. The maximizing laws form a compact face because the charges increase
with the window. An extreme law in this face lets us apply the quadratic bound
when optimizing over prices.
-/

namespace Four
noncomputable section
namespace Scene

open Set

variable {g r b : ℝ}

private def margin (r : ℝ) (μ : Law g) (n : ℕ) := density μ - r * charge μ n

private def Q (r b : ℝ) (μ : Law g) : Prop := ∀ n, b ≤ margin r μ n

private lemma closed_Q {X : Type*} [TopologicalSpace X] {r b : X → ℝ} {μ : X → Law g}
    (hr : Continuous r) (hb : Continuous b) (hμ : Continuous μ) :
    IsClosed {x | Q (r x) (b x) (μ x)} := by
  unfold Q
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun n ↦ isClosed_le hb
    ((cont_density.comp hμ).sub (hr.mul ((cont_charge n).comp hμ)))

private lemma zero_Q_iff (hr : 0 < r) (μ : Law g) :
    Q r 0 μ ↔ Spend μ (density μ / r) := by
  simp only [Q, margin, Spend, sub_nonneg, le_div_iff₀' hr]

private lemma margin_anti (hr : 0 < r) (μ : Law g) : Antitone (margin r μ) :=
  fun _ _ h ↦ sub_le_sub_left (mul_le_mul_of_nonneg_left (charge_mono μ h) hr.le) _

private lemma margin_mix {μ ν ξ : Law g} {t : ℝ} (hmix : Mix t μ ν ξ) (r : ℝ) (n : ℕ) :
    margin r μ n = t * margin r ν n + (1 - t) * margin r ξ n := by
  have hd : density μ = t * density ν + (1 - t) * density ξ := hmix ⟨event, cont_event⟩
  have hc : charge μ n = t * charge ν n + (1 - t) * charge ξ n := hmix ⟨bill n, cont_bill n⟩
  unfold margin
  rw [hd, hc]
  ring

/-- A deficit in one component at window `n` forces a uniform improvement
in the other: compare both windows at `max n m`. -/
private lemma Q_first {μ ν ξ : Law g} (hr : 0 < r) (hμ : Q r b μ)
    (hmax : ∀ c, Q r c ξ → c ≤ b) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hmix : Mix t μ ν ξ) : Q r b ν := by
  intro n
  by_contra! hn
  have ht₁ := sub_pos.mpr ht'
  have hh : b < (b - t * margin r ν n) / (1 - t) := by
    apply (lt_div_iff₀ ht₁).2
    linarith only [mul_lt_mul_of_pos_left hn ht]
  refine hh.not_ge (hmax _ ?_)
  intro m
  apply (div_le_iff₀' ht₁).2
  apply sub_le_iff_le_add'.2
  have hk := hμ (max n m)
  rw [margin_mix hmix] at hk
  exact hk.trans (add_le_add
    (mul_le_mul_of_nonneg_left (margin_anti hr ν (le_max_left n m)) ht.le)
    (mul_le_mul_of_nonneg_left (margin_anti hr ξ (le_max_right n m)) ht₁.le))

private lemma max_margin (hr : 0 < r) {ρ : Law g} (hρ : ρ ∈ Invar g) (hq : Q r 0 ρ) :
    ∃ b : ℝ, 0 ≤ b ∧ (Invar g ∩ {μ | Q r b μ}).Nonempty ∧
      ∀ ξ ∈ Invar g, ∀ c, Q r c ξ → c ≤ b := by
  let K := (Icc (0 : ℝ) 1 ×ˢ Invar g) ∩ {p : ℝ × Law g | Q r p.1 p.2}
  have hc : IsCompact K := (isCompact_Icc.prod (act g).compact_inv).inter_right
    (closed_Q continuous_const continuous_fst continuous_snd)
  have hne : K.Nonempty := ⟨(0, ρ), ⟨⟨le_rfl, zero_le_one⟩, hρ⟩, hq⟩
  obtain ⟨⟨b, μ⟩, ⟨⟨⟨hb, _⟩, hμ⟩, hbm⟩, htop⟩ :=
    hc.exists_isMaxOn hne continuous_fst.continuousOn
  refine ⟨b, hb, ⟨μ, hμ, hbm⟩, ?_⟩
  intro ξ hξ c hξc
  rcases le_total c 0 with h | h
  · exact h.trans hb
  have hc₁ : c ≤ 1 := (hξc 0).trans
    ((sub_le_self _ (mul_nonneg hr.le (charge_nn ξ 0))).trans (density_le_one ξ))
  exact isMaxOn_iff.mp htop (c, ξ) ⟨⟨⟨h, hc₁⟩, hξ⟩, hξc⟩

/-- If the price is feasible at positive density, it is feasible on an extreme
law of positive density. Break ties in the maximum margin by maximizing density. -/
private lemma exists_best (hr : 0 < r) {ρ : Law g} (hρ : ρ ∈ Invar g)
    (hp : 0 < density ρ) (hq : Q r 0 ρ) : ∃ μ : Law g, Best μ r := by
  obtain ⟨b, hb, hne, hm⟩ := max_margin hr hρ hq
  let B := Invar g ∩ {μ | Q r b μ}
  have hc : IsCompact B := (act g).compact_inv.inter_right
    (closed_Q continuous_const continuous_const continuous_id)
  have hf : Face (Invar g) B := by
    refine ⟨inter_subset_left, ?_⟩
    intro μ ν ξ hμ hν hξ t ht ht' hmix
    have hswap : Mix (1 - t) μ ξ ν := by
      intro f
      rw [hmix f, sub_sub_cancel, add_comm]
    exact ⟨⟨hν, Q_first hr hμ.2 (hm ξ hξ) ht ht' hmix⟩,
      ⟨hξ, Q_first hr hμ.2 (hm ν hν) (sub_pos.mpr ht') (sub_lt_self _ ht) hswap⟩⟩
  obtain ⟨μ, hμ, hmax⟩ := hc.exists_isMaxOn hne cont_density.continuousOn
  have hpos : 0 < density μ := by
    rcases hb.eq_or_lt with h | h
    · have hρB : ρ ∈ B := ⟨hρ, h ▸ hq⟩
      exact hp.trans_le (isMaxOn_iff.mp hmax ρ hρB)
    · exact h.trans_le ((hμ.2 0).trans (sub_le_self _ (mul_nonneg hr.le (charge_nn μ 0))))
  have hf' : Face (Invar g) (B ∩ {ν | density ν = density μ}) :=
    hf.integral_max ⟨event, cont_event⟩ (isMaxOn_iff.mp hmax)
  obtain ⟨ξ, ⟨hξB, hξd⟩, he⟩ := face_has_extremal
    (hc.inter_right (isClosed_eq cont_density (continuous_const (y := density μ))))
    ⟨μ, hμ, rfl⟩ hf'
  exact ⟨ξ, he, hpos.trans_eq (Eq.symm hξd),
    (zero_Q_iff hr ξ).1 fun n ↦ hb.trans (hξB.2 n)⟩

private lemma Q_of_spend {μ : Law g} {a : ℝ} (hr : 0 < r) (ha : Spend μ a)
    (h : r * a ≤ density μ) : Q r 0 μ := fun n ↦
  sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (ha n) hr.le).trans h)

/-- Any violation of the price inequality gives a strictly higher feasible
price, even in the case of zero spend. -/
private lemma better_price {ν : Law g} {a : ℝ} (hr : 0 < r) (hν : ν ∈ Invar g)
    (ha : Spend ν a) (h : r * a < density ν) : ∃ s, r < s ∧ ∃ μ : Law g, Best μ s := by
  have ha₀ := (charge_nn ν 0).trans (ha 0)
  have hp := (mul_nonneg hr.le ha₀).trans_lt h
  obtain ⟨s, hs, hsν⟩ : ∃ s : ℝ, r < s ∧ s * a ≤ density ν := by
    rcases ha₀.eq_or_lt with hz | hpos
    · refine ⟨r + 1, lt_add_one _, ?_⟩
      rw [← hz, mul_zero]
      exact hp.le
    · exact ⟨density ν / a, (lt_div_iff₀ hpos).2 h, (div_mul_cancel₀ _ hpos.ne').le⟩
  exact ⟨s, hs, exists_best (hr.trans hs) hν hp (Q_of_spend (hr.trans hs) ha hsν)⟩

private lemma sq_bound {C d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (h : d ≤ C * (d / r) ^ 2) : r ^ 2 ≤ C * d := by
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hr)] at h
  apply (mul_le_mul_iff_left₀ hd).1
  calc
    r ^ 2 * d = d * r ^ 2 := mul_comm _ _
    _ ≤ C * d ^ 2 := h
    _ = C * d * d := by rw [pow_two, mul_assoc]

/-- Optimize over a compact set of pairs of prices and laws. The additional
closed constraint `s² ≤ C * density ν` prevents loss of positive density at
the maximum; every feasible positive price has an extreme witness satisfying it. -/
private lemma max_price {C : ℝ} (hC : 0 < C)
    (hbound : ∀ {s : ℝ} {ν : Law g}, 0 < s → Best ν s → s ^ 2 ≤ C * density ν)
    {ρ : Law g} (hρ : ρ ∈ Invar g) (hp : 0 < density ρ) (hsp : Spend ρ 10) :
    ∃ r, Price g r ∧ ∃ μ : Law g, Best μ r := by
  let r₀ := density ρ / 10
  have hr₀ : 0 < r₀ := div_pos hp (by norm_num)
  have hq : Q r₀ 0 ρ := Q_of_spend hr₀ hsp (div_mul_cancel₀ _ (by norm_num : (10 : ℝ) ≠ 0)).le
  let K := (Icc r₀ (C + 1) ×ˢ Invar g) ∩
    ({p : ℝ × Law g | Q p.1 0 p.2} ∩ {p | p.1 ^ 2 ≤ C * density p.2})
  have hc : IsCompact K := (isCompact_Icc.prod (act g).compact_inv).inter_right
    ((closed_Q continuous_fst continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.pow 2) (continuous_const.mul (cont_density.comp continuous_snd))))
  have mem {s : ℝ} {ν : Law g} (hs : r₀ ≤ s) (hν : Best ν s) : (s, ν) ∈ K := by
    have hs₀ := hr₀.trans_le hs
    have hs₂ := hbound hs₀ hν
    have hsC := hs₂.trans (mul_le_of_le_one_right hC.le (density_le_one ν))
    have hu : s ≤ C + 1 := by linarith only [hsC, sq_nonneg (s - 1 / 2)]
    exact ⟨⟨⟨hs, hu⟩, hν.ext.1⟩, (zero_Q_iff hs₀ ν).2 hν.spend, hs₂⟩
  obtain ⟨ν, hν⟩ := exists_best hr₀ hρ hp hq
  obtain ⟨⟨r, μ⟩, ⟨⟨⟨hl, _⟩, hμ⟩, hqm, hb⟩, hm⟩ :=
    hc.exists_isMaxOn ⟨_, mem le_rfl hν⟩ continuous_fst.continuousOn
  have hr : 0 < r := hr₀.trans_le hl
  have hpos : 0 < density μ := pos_of_mul_pos_right ((sq_pos_of_pos hr).trans_le hb) hC.le
  refine ⟨r, ⟨hr, ?_⟩, exists_best hr hμ hpos hqm⟩
  intro ξ hξ a ha
  by_contra! h
  obtain ⟨s, hs, η, hη⟩ := better_price hr hξ ha h
  exact hs.not_ge (isMaxOn_iff.mp hm (s, η) (mem (hl.trans hs.le) hη))

/-- A positive lower bound on all the densities allows a strict factor-two
approximation to their infimum, with no compactness assumption on extreme laws. -/
private lemma exists_chosen {L : ℝ} (hL : 0 < L)
    (hl : ∀ ν : Law g, Best ν r → L ≤ density ν) (he : ∃ ν : Law g, Best ν r) :
    ∃ μ : Law g, Chosen μ r := by
  let D := density '' {ν : Law g | Best ν r}
  obtain ⟨ν, hν⟩ := he
  have hn : D.Nonempty := ⟨_, ν, hν, rfl⟩
  have hb : L ∈ lowerBounds D := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact hl ξ hξ
  have hp : 0 < sInf D := hL.trans_le (le_csInf hn hb)
  obtain ⟨_, ⟨μ, hμ, rfl⟩, hm⟩ := exists_lt_of_csInf_lt hn (lt_two_mul_self hp)
  refine ⟨μ, hμ, ?_⟩
  intro ξ hξ
  have hle : sInf D ≤ density ξ := csInf_le ⟨L, hb⟩ ⟨ξ, hξ, rfl⟩
  exact hm.trans_le (mul_le_mul_of_nonneg_left hle zero_le_two)

/-- There is an optimal positive price with an extreme witness whose density
is less than twice that of every other extreme witness at this price. -/
theorem priceLemma (hs : StartLemma) (hq : QuadLemma) : PriceLemma := by
  intro hd
  obtain ⟨g, hg, ρ, hρ, hp, hsp⟩ := hs hd
  obtain ⟨C, hC, hquad⟩ := hq g hg
  have hb {s : ℝ} {ν : Law g} (h : 0 < s) (hν : Best ν s) : s ^ 2 ≤ C * density ν :=
    sq_bound h hν.pos (hquad ν hν.ext _ hν.spend)
  obtain ⟨r, hprice, hex⟩ := max_price hC hb hρ hp hsp
  refine ⟨g, r, hg, hprice, exists_chosen (div_pos (sq_pos_of_pos hprice.pos) hC) ?_ hex⟩
  intro ν hν
  exact (div_le_iff₀' hC).2 (hb hprice.pos hν)

end Scene
end
end Four

/- A chosen law cannot split along a measurable two-coloring of line hues. -/
namespace Four.Scene
noncomputable section
open MeasureTheory Filter Topology

variable {g : ℝ}

/-- Retain the events whose first port has color `b`. -/
private def colorPart (c : Hue → Bool) (b : Bool) (x : Scene g) : Scene g :=
  x.keep fun i => decide (c (x.line i 0).hue = b)

private lemma colorPart_live (c : Hue → Bool) (b : Bool) (x : Scene g) (i : Z) :
    (colorPart c b x).live i ↔ x.live i ∧ c (x.line i 0).hue = b := by
  simp only [colorPart, keep_live, decide_eq_true_eq]

private lemma measurable_colorPart {c : Hue → Bool} (hc : Measurable c) (b : Bool) :
    Measurable (colorPart (g := g) c b) := by
  have ht : Measurable (fun a : Bool => decide (a = b)) := measurable_of_finite _
  have hm : Measurable (fun (x : Scene g) (i : Z) => decide (c (x.line i 0).hue = b)) :=
    measurable_pi_lambda _ fun i => ht.comp (hc.comp (cont_line i 0).fst.measurable)
  exact cont_keep.measurable.comp (measurable_id.prodMk hm)

private lemma colorPart_shift (c : Hue → Bool) (b : Bool) (j : Z) (x : Scene g) :
    colorPart c b ((act g).shift j x) = (act g).shift j (colorPart c b x) := by
  exact Subtype.ext (keep_roll (x := x) (y := (act g).shift j x) j rfl
    (fun i => decide (c (x.line i 0).hue = b)))

private lemma event_colorPart (c : Hue → Bool) (x : Scene g) :
    (colorPart c true x).event + (colorPart c false x).event = x.event := by
  cases hb : c (x.line 0 0).hue <;> simp [event, colorPart_live, hb]

/-- Monochromaticity at every live event ensures that a wire cannot be charged
in both retained patches, even if it occurs at multiple events. -/
private lemma bill_colorPart {c : Hue → Bool} {x : Scene g}
    (he : ∀ i, x.live i → ∀ k m, c (x.line i k).hue = c (x.line i m).hue) (n : ℕ) :
    bill n (colorPart c true x) + bill n (colorPart c false x) ≤ bill n x := by
  classical
  have hsub (b : Bool) {l : Wire} (hl : l ∈ (colorPart c b x).patch (sq n)) :
      l ∈ x.patch (sq n) ∧ c l.hue = b := by
    obtain ⟨i, hi, ha, k, hk⟩ := (colorPart c b x).mem_patch.mp hl
    obtain ⟨hlive, hb⟩ := (colorPart_live c b x i).mp ha
    change x.line i k = l at hk
    subst l
    exact ⟨x.mem_patch.mpr ⟨i, hi, hlive, k, rfl⟩, (he i hlive k 0).trans hb⟩
  have hd : Disjoint ((colorPart c true x).patch (sq n)) ((colorPart c false x).patch (sq n)) :=
    Finset.disjoint_left.mpr fun _ hl hr => Bool.noConfusion <|
      (hsub true hl).2.symm.trans (hsub false hr).2
  unfold bill
  rw [← Finset.sum_union hd]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.union_subset (fun _ h => (hsub true h).1) (fun _ h => (hsub false h).1))
    (fun _ _ _ => tent_nn _)

private lemma colorPart_scores {μ : Law g} {ν : Bool → Law g} {c : Hue → Bool}
    (hm : ∀ b, MeasurePreserving (colorPart c b) (μ : Measure (Scene g)) (ν b : Measure (Scene g)))
    (he : ∀ᵐ x ∂(μ : Measure (Scene g)), ∀ i, x.live i → ∀ k m, c (x.line i k).hue = c (x.line i m).hue) :
    density (ν true) + density (ν false) = density μ ∧
    ∀ n, charge (ν true) n + charge (ν false) n ≤ charge μ n := by
  have hi {f : Scene g → ℝ} (hf : Continuous f) (b : Bool) :
      Integrable (fun x => f (colorPart c b x)) (μ : Measure (Scene g)) :=
    (hm b).integrable_comp_of_integrable
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hadd {f : Scene g → ℝ} (hf : Continuous f) :
      (∫ x, f x ∂(ν true : Measure (Scene g))) + (∫ x, f x ∂(ν false : Measure (Scene g))) =
      ∫ x, f (colorPart c true x) + f (colorPart c false x) ∂(μ : Measure (Scene g)) := by
    rw [← (hm true).map_eq, ← (hm false).map_eq,
      integral_map (hm true).measurable.aemeasurable hf.aestronglyMeasurable,
      integral_map (hm false).measurable.aemeasurable hf.aestronglyMeasurable]
    exact (integral_add (hi hf true) (hi hf false)).symm
  constructor
  · unfold density
    rw [hadd cont_event]
    exact integral_congr_ae (Eventually.of_forall (event_colorPart c))
  · intro n
    unfold charge
    rw [hadd (cont_bill n)]
    refine integral_mono_ae ((hi (cont_bill n) true).add (hi (cont_bill n) false))
      ((cont_bill n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
    filter_upwards [he] with x hx
    exact bill_colorPart hx n

/-- Reserve a fixed patch charge for `ν`; the remaining budget pays for `ξ`
at every radius. Its price bound then limits the amount reserved. -/
private lemma spend_of_split {r : ℝ} {μ ν ξ : Law g} (h : Best μ r) (hp : Price g r)
    (hi : ξ ∈ Invar g) (hd : density ν + density ξ = density μ)
    (hc : ∀ n, charge ν n + charge ξ n ≤ charge μ n) : Spend ν (density ν / r) := by
  intro k
  have hs : Spend ξ (density μ / r - charge ν k) := by
    intro n
    apply le_sub_iff_add_le'.mpr
    exact (add_le_add (charge_mono ν (le_max_left k n)) (charge_mono ξ (le_max_right k n))).trans
      ((hc _).trans (h.spend _))
  have hb := (div_le_iff₀' hp.pos).mpr (hp.bound ξ hi _ hs)
  rw [← hd, add_div] at hb
  linarith only [hb]

private lemma event_nn : 0 ≤ event (g := g) := by
  intro x
  change 0 ≤ x.event
  unfold event
  split <;> simp

private lemma ae_no_live {ν : Law g} (hi : ν ∈ Invar g) (hd : density ν = 0) :
    ∀ᵐ x ∂(ν : Measure (Scene g)), ∀ i, ¬ x.live i := by
  have hzero : event =ᵐ[(ν : Measure (Scene g))] 0 :=
    (integral_eq_zero_iff_of_nonneg event_nn
      (cont_event.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hd
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [(hi i).quasiMeasurePreserving.ae hzero] with x hx
  intro hl
  change ((act g).shift i x).event = 0 at hx
  simp [event, hl] at hx

/-- If the incident lines agree in color at almost every live event, a single
color occurs across all lines of almost every scene. -/
theorem Chosen.mono {g r : ℝ} {μ : Law g} (h : Chosen μ r) (hp : Price g r)
    (c : Hue → Bool) (hc : Measurable c)
    (he : ∀ᵐ x ∂(μ : Measure (Scene g)), ∀ i, x.live i → ∀ k m, c (x.line i k).hue = c (x.line i m).hue) :
    ∃ b : Bool, ∀ᵐ x ∂(μ : Measure (Scene g)), ∀ l ∈ x.lines, c l.hue = b := by
  let ν (b : Bool) : Law g := μ.map (measurable_colorPart hc b).aemeasurable
  have hm (b : Bool) : MeasurePreserving (colorPart c b) (μ : Measure (Scene g))
      (ν b : Measure (Scene g)) := ⟨measurable_colorPart hc b, rfl⟩
  have hext (b : Bool) : Extremal (Invar g) (ν b) :=
    (act g).factor (act g) h.ext _ (hm b) (colorPart_shift c b)
  obtain ⟨hd, hs⟩ := colorPart_scores (ν := ν) hm he
  -- If both factors have positive density, both are best, contradicting smallness.
  have hz : ∃ b : Bool, density (ν b) = 0 := by
    by_contra! hn
    have pos (b : Bool) : 0 < density (ν b) :=
      lt_of_le_of_ne (integral_nonneg event_nn) (hn b).symm
    have h₁ := h.small (ν true) ⟨hext true, pos true,
      spend_of_split h.toBest hp (hext false).1 hd hs⟩
    have h₂ := h.small (ν false) ⟨hext false, pos false,
      spend_of_split h.toBest hp (hext true).1 ((add_comm ..).trans hd)
        (fun n => (add_comm ..).trans_le (hs n))⟩
    linarith only [hd, h₁, h₂]
  obtain ⟨b, hb⟩ := hz
  refine ⟨!b, ?_⟩
  have hnone := (hm b).quasiMeasurePreserving.ae (ae_no_live (hext b).1 hb)
  filter_upwards [he, hnone] with x hx ho
  rintro _ ⟨i, hi, k, rfl⟩
  rw [hx i hi k 0]
  exact Bool.eq_not_of_ne fun heq => ho i ((colorPart_live c b x i).mpr ⟨hi, heq⟩)

end
end Four.Scene
