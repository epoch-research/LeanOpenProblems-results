import Submission.ClockBridge11Ordinary
import Submission.Scratch7Birkhoff.Main

/-! # Controlling moving clock failures across an observed intercept slab

A clock eventually succeeds on each fixed healthy line. To discard only `o(R)` labels in the
*moving* strip we average each decreasing clock-tail envelope under the two vertical observers.
No independence of different lines, uniform rate on lines, or ergodicity of the individual
vertical observer is required. All filters for the two actual clocks use the same named layout.
-/
namespace Erdos101.VerticalWindows11

open Filter Set MeasureTheory Function Ordinary29 TrueClocks11OrdinaryUse
open scoped Topology
noncomputable section

section Max
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit mΩ in
private theorem avg_nonneg (T : Ω → Ω) {u : Ω → ℝ} (hu : ∀ x, 0 ≤ u x) (l : ℕ) (x : Ω) :
    0 ≤ birkhoffAverage ℝ T u l x := by
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => hu _))

omit mΩ in
private theorem avg_mono (T : Ω → Ω) {f g : Ω → ℝ} (hfg : ∀ x, f x ≤ g x) (l : ℕ) (x : Ω) :
    birkhoffAverage ℝ T f l x ≤ birkhoffAverage ℝ T g l x := by
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => hfg _)) (by positivity)

/-- Moving tail averages: both the averaging length and the cutoff may grow on any diagonal. -/
theorem moving_averages (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (f : ℕ → Ω → ℝ)
    (hn : ∀ n x, 0 ≤ f n x) (ha : ∀ x, Antitone (f · x))
    (hi : ∀ n, Integrable (f n) μ) (hz : ∀ᵐ x ∂μ, Tendsto (f · x) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ l M : ℕ → ℕ, Tendsto l atTop atTop → Tendsto M atTop atTop →
     Tendsto (fun n => birkhoffAverage ℝ T (f (M n)) (l n) x) atTop (𝓝 0) := by
  have hm : MeasurableSpace.invariants T ≤ mΩ := MeasurableSpace.invariants_le _
  have hzero := tendsto_condExpL1_of_dominated_convergence (μ := μ) (f := (0 : Ω → ℝ))
    hm (f 0) (fun n => (hi n).1) (hi 0) (fun n => ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hn n x)]; exact ha x (Nat.zero_le n))) hz
  rw [condExpL1_zero] at hzero
  obtain ⟨s, -, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hzero).exists_seq_tendsto_ae
  have hb : ∀ᵐ x ∂μ, ∀ j, Tendsto (fun l => birkhoffAverage ℝ T (f (s j)) l x) atTop
      (𝓝 ((condExpL1 hm μ (f (s j))) x)) := by
    apply ae_all_iff.2; intro j
    filter_upwards [LeanPool.PointwiseBirkhoff.birkhoffErgodicTheorem' μ hT (hi (s j)),
      condExp_ae_eq_condExpL1 hm (μ := μ) (f (s j))] with x hx he
    exact he ▸ hx
  filter_upwards [hs, Lp.coeFn_zero (E := ℝ) (p := 1) (μ := μ), hb] with x hxs h0 hb
  change (0 : Lp ℝ 1 μ) x = 0 at h0
  rw [h0] at hxs
  intro l M hl hM
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨j, hj⟩ := (hxs.eventually_lt_const hε).exists
  have hev := ((hb j).comp hl).eventually_lt_const hj
  have hbnd : ∀ᶠ n in atTop, dist (birkhoffAverage ℝ T (f (M n)) (l n) x) 0 < ε := by
    filter_upwards [hev, hM.eventually_ge_atTop (s j)] with n hn' hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (avg_nonneg _ (hn _) _ _)]
    exact (avg_mono T (fun y => ha y hk) (l n) x).trans_lt hn'
  exact eventually_atTop.mp hbnd

end Max

variable {Ω Γ : Type*} [MeasurableSpace Ω]

/-- Genuine names with bounded intercept selected by a named predicate. -/
def masked (D : Layout Ω) (F : Ω → ℕ → Prop) (x : Ω) (R : ℝ) : Finset ℕ :=
  open Classical in (D.slab x R).filter (F x)

@[simp] theorem mem_masked {D : Layout Ω} {F : Ω → ℕ → Prop} {x : Ω} {R : ℝ} {i : ℕ} :
    i ∈ masked D F x R ↔ i ∈ D.line x ∧ |D.b x i| ≤ R ∧ F x i := by
  classical
  simp only [masked,Finset.mem_filter,Layout.mem_slab,and_assoc]

theorem measurable_masked (D : Layout Ω) {F : Ω → ℕ → Prop} (hF : ∀ i, MeasurableSet {x | F x i})
    (R : ℝ) : Measurable (fun x => masked D F x R) := by
  apply measurable_finset_iff.mpr; intro i
  simp only [mem_masked]
  apply measurableSet_setOfPred.mp
  exact (D.hline i).inter ((measurableSet_le (D.hb i).abs measurable_const).inter (hF i))

/-- Unit-observer count; overlaps of endpoint cells only cause overcounting. -/
def load (D : Layout Ω) (F : Ω → ℕ → Prop) (x : Ω) : ℝ := ((masked D F x 1).card : ℝ)

def length (R : ℝ) : ℕ := ⌈R⌉₊ + 1

theorem length_pos (R : ℝ) : 0 < length R := Nat.succ_pos _

theorem length_gt (R : ℝ) : R < (length R : ℝ) := by
  dsimp [length]; push_cast; linarith [Nat.le_ceil R]

theorem length_bound {R : ℝ} (hR : 0 ≤ R) : (length R : ℝ) ≤ R + 2 := by
  dsimp [length]; push_cast; linarith [Nat.ceil_lt_add_one hR]

variable [AddGroup Γ] [MeasurableSpace Γ] [StandardBorelSpace Ω] [AddAction Γ Ω]
    {v : Γ →+ Plane} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Vertical observer group, both ordinary lattice and full plane versions satisfy the interface. -/
abbrev Vertical (v : Γ →+ Plane) (V : ℤ →+ Γ) : Prop := ∀ k : ℤ, v (V k) = (0,(k : ℝ))

private def step (V : ℤ →+ Γ) (d : ℤ) (x : Ω) : Ω := V d +ᵥ x

omit [MeasurableSpace Ω] [MeasurableSpace Γ] [StandardBorelSpace Ω] in
private theorem it_step (V : ℤ →+ Γ) (d : ℤ) (j : ℕ) (x : Ω) :
    (step V d)^[j] x = V ((j:ℤ)*d) +ᵥ x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]; simp only [step, ← add_vadd, ← map_add, Nat.cast_succ]
    ring_nf

/-- Named membership may move with the integer vertical observer, just like physical labels. -/
abbrev Cov (O : OrdinaryModel v P) (V : ℤ →+ Γ) (F : Ω → ℕ → Prop) : Prop :=
  ∀ k x i, F ((V k) +ᵥ x) (O.lineMove.perm (V k) x i) ↔ F x i

theorem integrable_load (O : OrdinaryModel v P) {F : Ω → ℕ → Prop}
    (hF : ∀ i, MeasurableSet {x | F x i}) : Integrable (load O.layout F) P := by
  classical
  have hm : Measurable fun x => (masked O.layout F x 1).card :=
    (measurable_of_countable Finset.card).comp (measurable_masked _ hF 1)
  apply (O.finite_first 1).mono' (((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hm).aestronglyMeasurable)
  refine ae_of_all _ (fun x => ?_)
  change ‖((masked _ _ x 1).card : ℝ)‖ ≤ ((O.layout.slab x (1:ℕ)).card : ℝ)
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Finset.card_filter_le (O.layout.slab x 1) (F x)

/-- A two-sided strip is covered by unit windows along the same orbit, with exact ID transport. -/
theorem card_le_sums (O : OrdinaryModel v P) (V : ℤ →+ Γ) (hV : Vertical v V)
    {F : Ω → ℕ → Prop} (hF : Cov O V F) (x : Ω) (R : ℝ) :
    ((masked O.layout F x R).card : ℝ) ≤ birkhoffSum (step V 1) (load O.layout F) (length R) x +
      birkhoffSum (step V (-1)) (load O.layout F) (length R) x := by
  classical
  let L := length R
  let A (k : ℤ) := (masked O.layout F (V k +ᵥ x) 1).map (O.lineMove.perm (V k) x).symm.toEmbedding
  have mem {k : ℤ} {i : ℕ} (hi : i ∈ O.layout.line x) (hf : F x i) (hb : |O.layout.b x i-k| ≤ 1) :
      i ∈ A k := by
    apply Finset.mem_map.mpr
    refine ⟨O.lineMove.perm (V k) x i, mem_masked.mpr
      ⟨(O.lineMove.live _ _ _).2 hi, ?_,(hF _ _ _).2 hf⟩,?_⟩
    · simpa only [O.b_cov _ _ _ hi,hV,mul_zero,add_zero] using hb
    · simp
  have cover : masked O.layout F x R ⊆
      (Finset.range L).biUnion (fun j => A (j:ℤ)) ∪ (Finset.range L).biUnion (fun j => A (-(j:ℤ))) := by
    intro i hi
    obtain ⟨hline,hb,hf⟩ := mem_masked.mp hi
    let j := ⌊|O.layout.b x i|⌋₊
    have hlo : (j:ℝ) ≤ |O.layout.b x i| := Nat.floor_le (abs_nonneg _)
    have hhi : |O.layout.b x i| < (j:ℝ)+1 := Nat.lt_floor_add_one _
    have hj : j ∈ Finset.range L := Finset.mem_range.mpr (by
      exact_mod_cast hlo.trans_lt (hb.trans_lt (length_gt R)))
    rcases le_or_gt 0 (O.layout.b x i) with hz | hz
    · apply Finset.mem_union_left; apply Finset.mem_biUnion.mpr
      refine ⟨j,hj,mem hline hf ?_⟩
      simp only [abs_of_nonneg hz] at hlo hhi
      rw [Int.cast_natCast,abs_le]; constructor <;> linarith
    · apply Finset.mem_union_right; apply Finset.mem_biUnion.mpr
      refine ⟨j,hj,mem hline hf ?_⟩
      simp only [abs_of_neg hz] at hlo hhi
      rw [Int.cast_neg,Int.cast_natCast,abs_le]; constructor <;> linarith
  have hcard := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
  simp only [A,Finset.card_map] at hcard
  simp only [birkhoffSum,it_step,mul_one,mul_neg_one,load]
  exact_mod_cast hcard

private theorem avg_to_sum {α : Type*} (T : α → α) (f : α → ℝ) {l : ℕ} (hl : 0 < l) (x : α) :
    (l:ℝ)*birkhoffAverage ℝ T f l x = birkhoffSum T f l x := by
  simp only [birkhoffAverage, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (show (l:ℝ) ≠ 0 by exact_mod_cast hl.ne'),one_mul]

private theorem norm_bound (O : OrdinaryModel v P) (V : ℤ →+ Γ) (hV : Vertical v V)
    {F : Ω → ℕ → Prop} (hF : Cov O V F) (x : Ω) {w R : ℝ} (hw : 0 ≤ w) (hR : 1 ≤ R) :
    let l := length (w*R)
    ((masked O.layout F x (w*R)).card : ℝ)/R ≤ (w+2)*
      (birkhoffAverage ℝ (step V 1) (load O.layout F) l x +
       birkhoffAverage ℝ (step V (-1)) (load O.layout F) l x) := by
  dsimp only
  have hr := zero_lt_one.trans_le hR
  rw [div_le_iff₀ hr]
  let A := birkhoffAverage ℝ (step V 1) (load O.layout F) (length (w*R)) x +
       birkhoffAverage ℝ (step V (-1)) (load O.layout F) (length (w*R)) x
  have hA : 0 ≤ A := add_nonneg (avg_nonneg _ (fun _ => Nat.cast_nonneg _) _ _)
    (avg_nonneg _ (fun _ => Nat.cast_nonneg _) _ _)
  calc _ ≤ _ := card_le_sums O V hV hF x (w*R)
       _ = (length (w*R):ℝ)*A := by rw [show (length (w*R):ℝ)*A = _ from
         mul_add _ _ _,avg_to_sum _ _ (length_pos _) _,avg_to_sum _ _ (length_pos _) _]
       _ ≤ ((w+2)*R)*A := mul_le_mul_of_nonneg_right ((length_bound (mul_nonneg hw hr.le)).trans (by linarith)) hA
       _ = _ := by ring

private theorem length_tendsto {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun n => length (w*R n)) atTop atTop := by
  refine tendsto_atTop.mpr fun L => ?_
  filter_upwards [hR.eventually_ge_atTop ((L:ℝ)/w)] with n hn
  have h := (div_le_iff₀ hw).mp hn
  exact_mod_cast le_of_lt (lt_of_le_of_lt (h.trans_eq (mul_comm _ _)) (length_gt _))

/-- Needing more lines for a larger strip does not preserve pointwise convergence by itself.
Here all decreasing envelopes are tested in the single integrable unit-cell observer first. -/
theorem ae_moving_error (O : OrdinaryModel v P) (V : ℤ →+ Γ) (hV : Vertical v V)
    (F : ℕ → Ω → ℕ → Prop) (hm : ∀ n i, MeasurableSet {x | F n x i}) (hc : ∀ n, Cov O V (F n))
    (ha : ∀ {m n}, m ≤ n → ∀ x i, F n x i → F m x i)
    (hz : ∀ᵐ x ∂P, ∀ i : ℕ, ∀ᶠ n in atTop, ¬ F n x i) :
    ∀ᵐ x ∂P, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop → Tendsto M atTop atTop →
    ∀ w : ℝ, 0 < w → Tendsto (fun n => ((masked O.layout (F (M n)) x (w*R n)).card : ℝ)/R n)
        atTop (𝓝 0) := by
  classical
  let f := (fun n => load O.layout (F n))
  have fz : ∀ᵐ x ∂P, Tendsto (f · x) atTop (𝓝 0) := by
    filter_upwards [hz] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Finset.eventually_all _).mpr (fun i (_ : i ∈ O.layout.slab x 1) => hx i)] with n hn
    have he : masked O.layout (F n) x 1 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hi' := mem_masked.mp hi
      exact hn i (O.layout.mem_slab.mpr ⟨hi'.1,hi'.2.1⟩) hi'.2.2
    simp [f,load,he]
  have fa (x : Ω) : Antitone (f · x) := by
    intro m n hmn
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro i hi; have := mem_masked.mp hi
    exact mem_masked.mpr ⟨this.1,this.2.1,ha hmn _ _ this.2.2⟩
  have H (k : ℤ) := moving_averages (step V k) (O.preserving (V k)) f
    (fun _ _ => Nat.cast_nonneg _) fa (fun n => integrable_load O (hm n)) fz
  filter_upwards [H 1,H (-1)] with x hx hy
  intro R M hR hM w hw
  have hℓ := length_tendsto hR hw
  apply squeeze_zero' _ _ (by simpa using ((hx _ M hℓ hM).add (hy _ M hℓ hM)).const_mul (w+2))
  · filter_upwards [hR.eventually_ge_atTop 1] with n hn
    exact div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hn)
  · filter_upwards [hR.eventually_ge_atTop 1] with n hn using norm_bound O V hV (hc _) x hw.le hn

/-- For a possibly nonergodic vertical shift the slab-size bound is sample-dependent. It is
simultaneous over all diverging widths, and costs only the first (unit-width) line intensity. -/
theorem ae_slab_size (O : OrdinaryModel v P) (V : ℤ →+ Γ) (hV : Vertical v V) :
    ∀ᵐ x ∂P, ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
      ∀ᶠ n in atTop, ((O.layout.slab x (R n)).card : ℝ) ≤ C * R n := by
  classical
  let K : Ω → ℕ → Prop := fun _ _ => True
  let f := load O.layout K
  have hf : Integrable f P := integrable_load O (fun _ => MeasurableSet.univ)
  have h (z : ℤ) := LeanPool.PointwiseBirkhoff.birkhoffErgodicTheorem' P (O.preserving (V z)) hf
  filter_upwards [h 1, h (-1)] with x hp hn
  let u := LeanPool.PointwiseBirkhoff.invCondexp P (step V 1) f x
  let d := LeanPool.PointwiseBirkhoff.invCondexp P (step V (-1)) f x
  refine ⟨3*(|u|+|d|+1),by positivity,?_⟩
  intro R hR
  have hℓ := length_tendsto (w := 1) hR zero_lt_one
  have hav := ((hp.comp hℓ).add (hn.comp hℓ)).eventually_lt_const
    (show u+d < |u|+|d|+1 by linarith [le_abs_self u,le_abs_self d])
  filter_upwards [hav,hR.eventually_ge_atTop 1] with n hn' hRn
  have b := norm_bound O V hV (F := K) (fun _ _ _ => Iff.rfl) x (w := 1) zero_le_one hRn
  have hb := b.trans (mul_le_mul_of_nonneg_left hn'.le (by norm_num))
  have := (div_le_iff₀ (zero_lt_one.trans_le hRn)).mp hb
  simpa [masked,K,show (1:ℝ)+2=3 by norm_num] using this

open TrueClocks11 ClockBridge11Ordinary ClockBridge11

/-- Common moving width and four sign-neutral clock tests. `ρ` is the desired count per unit
width in each clock. The bad set is a vertical-equivariant *tail*, clipped to the thick slab. -/
def tail (D : Layout Ω) (q a ρ : ℝ) (n : ℕ) : Ω → ℕ → Prop :=
  (roster D).badTail a (fun j => q^j) (fun j => ρ*q^j) n

def badNames (D : Layout Ω) (q a β ρ : ℝ) (n : ℕ) (x : Ω) : Finset ℕ :=
  masked D (tail D q a ρ n) x ((1+β)*q^n)

omit [StandardBorelSpace Ω] in
theorem measurable_badNames (D : Layout Ω) (q a β ρ : ℝ) (n : ℕ) :
    Measurable (badNames D q a β ρ n) :=
  measurable_masked _ (fun _ => (roster D).measurableSet_badTail _ _ _ _ _) _

/-- This rate predicate is just the two actual raw-hit cardinality limits. A positive Palm
pruner may additionally supply the finite-cell clause; no stationarity assumptions on the
heights or IID tags are used in the rate-to-window step. -/
abbrev RateData (D : Layout Ω) (c : ℝ) (x : Ω) : Prop :=
  ∀ i ∈ D.line x, ∃ r : ℝ, c ≤ r ∧
    Tendsto (fun n : ℕ => (nHits D x i 0 n : ℝ) / n) atTop (𝓝 r) ∧
    Tendsto (fun n : ℕ => (nHits D x i (1-n) 1 : ℝ) / n) atTop (𝓝 r)

/-- Explicit Borel exception, true finite-window hypotheses on one common conull set. -/
theorem ae_windows (O : OrdinaryModel v P) (V : ℤ →+ Γ) (hV : Vertical v V)
    {q a β ρ c : ℝ} (hr : ∀ᵐ x ∂P, RateData O.layout c x) (hc : 0 < c) (ha : 0 < a)
    (hρ : ρ < c*a) (hq : 1 < q) (hw : 0 < 1 + β) :
    ∀ᵐ x ∂P, let B := badNames O.layout q a β ρ
      Tendsto (fun n => ((B n x).card : ℝ)/q^n) atTop (𝓝 0) ∧
      (∀ i : ℕ, ∀ᶠ n in atTop, i ∉ B n x) ∧ ∃ C : ℝ, 0 < C ∧
      (∀ᶠ n in atTop, ((O.layout.slab x (q^n)).card : ℝ) ≤ C*q^n) ∧
      ∀ n, ∀ i ∈ O.layout.slab x ((1+β)*q^n), i ∉ B n x →
        Good ((roster O.layout).hit x i) ((roster O.layout).time x) a (q^n) (ρ*q^n) := by
  let F := tail O.layout q a ρ
  have H : Tendsto (fun n : ℕ => q^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq
  have hz : ∀ᵐ x ∂P, ∀ i : ℕ, ∀ᶠ n in atTop, ¬ F n x i := by
    simpa only [F,tail,add_zero] using ae_badTail_of_coreRates P O.layout hr hc ha hρ 0 H
  have hM := ae_moving_error O V hV F
    (fun _ _ => (roster O.layout).measurableSet_badTail _ _ _ _ _)
    (fun _ k x i => badTail_cov O (V k) (by rw [hV]) _ _ _ _ _ i)
    (fun hk _ _ => (roster O.layout).badTail_anti hk) hz
  filter_upwards [hM,hz,ae_slab_size O V hV] with x hM' hz' hsize
  obtain ⟨C,hC,hS⟩ := hsize
  refine ⟨hM' _ id H tendsto_id _ hw, fun i => (hz' i).mono ?_, C,hC,hS _ H,?_⟩
  · intro n hn h; exact hn (mem_masked.mp h).2.2
  · intro n i hi hb
    by_contra h
    have hh := O.layout.mem_slab.mp hi
    apply hb (mem_masked.mpr ⟨hh.1,hh.2,n,le_rfl,hh.1,h⟩)

/-- Actual f558 → the shared f539 velocity/f500 ruler interface, on the same law and
with one Borel sequence of ambient-ID exception rosters, not merely sample-dependent subsets. -/
theorem ae_movingSlabs (O : OrdinaryModel v P) (V : ℤ →+ Γ) (hV : Vertical v V)
    {q a β ρ c : ℝ} (hr : ∀ᵐ x ∂P, RateData O.layout c x) (hc : 0 < c) (ha : 0 < a)
    (hρ : ρ < c*a) (hq : 1 < q) (hw : 0 < 1+β) :
    ∀ᵐ x ∂P, ∃ C : ℝ, 0 < C ∧ MovingSlabs (O.geometry x)
      (fun n => liveNames O.layout x (O.layout.slab x (q^n)))
      (fun n => liveNames O.layout x (badNames O.layout q a β ρ n x)) q a β ρ C := by
  filter_upwards [ae_windows O V hV hr hc ha hρ hq hw] with x hx
  obtain ⟨hbad,heach,C,hC,hsize,hgood⟩ := hx
  exact ⟨C,hC,movingSlabs O x _ (zero_lt_one.trans hq) hbad (fun i _ => heach i) hsize
    (Eventually.of_forall hgood)⟩

/-- Clock, geometric growth, and count rate selected *before* the sample. -/
theorem exists_windows (O : OrdinaryModel v P) (V : ℤ →+ Γ) (hV : Vertical v V)
    {c : ℝ} (hr : ∀ᵐ x ∂P, RateData O.layout c x) (hc : 0 < c) :
    ∃ q a β ρ : ℝ, 1 < q ∧ 0 < a ∧ 0 < β ∧ 0 < ρ ∧
    (∀ x, Parameters (O.geometry x) q a β ρ O.Δ O.M) ∧
    ∀ᵐ x ∂P, ∃ C : ℝ, 0 < C ∧ MovingSlabs (O.geometry x)
      (fun n => liveNames O.layout x (O.layout.slab x (q^n)))
      (fun n => liveNames O.layout x (badNames O.layout q a β ρ n x)) q a β ρ C := by
  obtain ⟨a,β,q,ha,hβ,hq,hnext,hsmall,henter⟩ := exists_scales O.Δ O.M O.gap_pos
  have hρ := half_pos (mul_pos hc ha)
  refine ⟨q,a,β,_,hq,ha,hβ,hρ,fun x => parameters O x hq hnext.le ha hρ hsmall henter,?_⟩
  exact ae_movingSlabs O V hV hr hc ha (half_lt_self (mul_pos hc ha)) hq (by linarith)

/-- Canonical vertical translations in the lattice action. -/
def intUp : ℤ →+ Site := (0 : ℤ →+ ℤ).prod (AddMonoidHom.id ℤ)
theorem intUp_spec : Vertical lattice intUp := fun _ => Prod.ext (by simp [lattice,intUp]) rfl

/-- Canonical vertical translations in the real plane action. -/
def realUp : ℤ →+ Plane := (0 : ℤ →+ ℝ).prod (Int.castAddHom ℝ)
theorem realUp_spec : Vertical (AddMonoidHom.id Plane) realUp := fun _ => rfl

end
end Erdos101.VerticalWindows11
