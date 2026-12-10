import Submission.KernelGlue
import Submission.Chart
import Submission.PeriodWeighted13

/-! # Averaging normalized periodic near rows against frozen activation probabilities -/
namespace Erdos66.Frozen
open Filter Function AdditiveCombinatorics Finset Kernel Glue Roll
open scoped Topology BigOperators
noncomputable section

/-- The normalized weight agrees on each of the four stage-pair rectangles with a
nonnegative periodic row of period ≤ Q and one-period average within ε of σ. -/
def Periods (n m p Q : ℕ) (f : ℕ → ℝ) (σ ε : ℝ) : Prop :=
  ∀ u v : Bool, ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ F : ℕ → ℝ, Periodic F q ∧ (∀ i, 0 ≤ F i) ∧
    (∀ i ∈ piece n m p u v, f i = F i) ∧ |(∑ i ∈ range q, F i)/q - σ| ≤ ε

def Prefixes (n m p : ℕ) (f : ℕ → ℝ) (σ ε E : ℝ) : Prop :=
  ∀ u v : Bool, ∃ T : ℝ, |T-σ| ≤ ε ∧ ∀ j ∈ Finset.Icc (start n m p u v) (stop n m p u v),
    |∑ i ∈ Ico (start n m p u v) j, (f i-T)| ≤ E

theorem Periods.pref {n m p Q : ℕ} {f : ℕ → ℝ} {σ ε : ℝ} (hf : Periods n m p Q f σ ε) :
    Prefixes n m p f σ ε ((|σ| + ε) * Q) := by
  intro u v
  obtain ⟨q,hq,hq',F,hper,h0,ha,hb⟩ := hf u v
  let M := ∑ i ∈ range q, F i
  have hu : M/q ≤ |σ| + ε := by have := (abs_le.mp hb).2; dsimp [M]; linarith [le_abs_self σ]
  have hq0 : 0 < (q:ℝ) := by positivity
  have hnn : 0 ≤ |σ| + ε := by
    have := (abs_nonneg _).trans hb; positivity
  refine ⟨M/q,hb,?_⟩; intro j hj
  have he := PeriodWeighted.prefix_err hq hper h0 (start n m p u v) (j-start n m p u v)
  change |_ - _| ≤ _ at hb
  rw [←sum_Ico_eq_sum_range (fun i => F i-M/q)] at he
  calc |∑ i ∈ Ico (start n m p u v) j, (f i-M/q)| = |∑ i ∈ Ico (start n m p u v) j, (F i-M/q)| := by
         congr 1; apply sum_congr rfl; intro i hi
         rw [ha i ((Ico_subset_Ico_right (mem_Icc.mp hj).2) hi)]
       _ ≤ M := he
       _ ≤ (|σ| + ε)*q := (div_le_iff₀ hq0).mp hu
       _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hq') hnn

/-- Symmetric near interval. -/
theorem mem_window {a n m : ℕ} : a ∈ window n m ↔ a ≤ n ∧ m ≤ a ∧ m ≤ n-a := by
  simp only [window,mem_Ico]; omega

/-- A stage can round endpoints down to cells of varying width, even for nonsupported values. -/
def base (H : ℕ → ℕ) (a : ℕ) : ℕ := (a / H a) * H a

def near (n m : ℕ) (f : ℕ → ℝ) : ℝ := ∑ a ∈ window n m, product n a * f a

def frozen (n m : ℕ) (H : ℕ → ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ a ∈ window n m, model (base H a)*model (base H (n-a))*f a

private theorem freezeOne {a m q Q : ℕ} (hm : 0 < m) (hq : 0 < q) (h : 2*Q ≤ m) (ha : m ≤ a) (hQ : q ≤ Q) :
    model a ≤ model (a/q*q) ∧ model (a/q*q) ≤ (1+2*((Q:ℝ)/m))*model a := by
  have ha0 := Nat.div_mul_le_self a q
  have hb := Nat.lt_div_mul_add (a:=a) hq
  apply freeze (by omega) ha0
  have hm' : 0 < (m:ℝ) := by positivity
  have hc : (m:ℝ) ≤ 2*(↑(a/q*q):ℝ) := by exact_mod_cast (show m ≤ 2*(a/q*q) by omega)
  have hd : (a:ℝ) ≤ (↑(a/q*q):ℝ)+Q := by exact_mod_cast (show a ≤ a/q*q+Q by omega)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) Q),mul_le_mul_of_nonneg_right hd hm'.le]

theorem frozen_bounds {n m Q : ℕ} (H : ℕ → ℕ) (f : ℕ → ℝ) (hm : 0 < m) (hQ : 2*Q ≤ m)
    (hcell : ∀ a, m ≤ a → a ≤ n → 0 < H a ∧ H a ≤ Q) (hf : ∀ a ∈ window n m, 0 ≤ f a) :
    near n m f ≤ frozen n m H f ∧ frozen n m H f ≤ (1+2*((Q:ℝ)/m))^2 * near n m f := by
  let s := 1+2*((Q:ℝ)/m)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have ht (a : ℕ) (h : m ≤ a) (h' : a ≤ n) : model a ≤ model (base H a) ∧ model (base H a) ≤ s*model a :=
    freezeOne hm (hcell a h h').1 hQ h (hcell a h h').2
  unfold near frozen; rw [mul_sum]; constructor <;> apply sum_le_sum <;> intro a ha
  all_goals
    have h := mem_window.mp ha
    have h1 := ht a h.2.1 h.1
    have h2 := ht (n-a) h.2.2 (Nat.sub_le ..)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul h1.1 h2.1 (model_nonneg _) (model_nonneg _)) (hf _ ha)
  · have hu := mul_le_mul h1.2 h2.2 (model_nonneg _) (mul_nonneg hs (model_nonneg _))
    have := mul_le_mul_of_nonneg_right hu (hf _ ha)
    change _ ≤ s^2 * (model a * model (n-a) * f a); linarith

private theorem d_le_log (n : ℕ) : d n ≤ Real.log n + 3 := by
  have := d_le n; have := harmonic_le_one_add_log n; have hn : 0 ≤ 2/((n:ℝ)+1) := by positivity
  linarith

/-- Quantitative heavy-row bound: the error is proportional to ε (not ε plus o(1)). -/
theorem frozen_marked_le {n m p Q : ℕ} (hwin : 2*m ≤ n+1) (hm : 0 < m) (hp : 0 < p) (hQ : 2*Q ≤ m)
    (H : ℕ → ℕ) (f : ℕ → ℝ) (hcell : ∀ a, m ≤ a → a ≤ n → 0 < H a ∧ H a ≤ Q)
    (hf : ∀ a ∈ window n m, 0 ≤ f a) {ε : ℝ} (hε : 0 ≤ ε) (hrow : Prefixes n m p f 0 ε (ε*Q)) :
    frozen n m H f ≤ 16*ε*(Real.log n+3) := by
  have hne := near_error hm hp hwin hε (by positivity : 0 ≤ ε*(Q:ℝ)) f hrow
  simp only [zero_mul,sub_zero,abs_zero,add_zero] at hne
  have h' := (le_abs_self _).trans hne
  have hdf := d_le_log n
  have hc' := (model_bounds n).2
  have hm' : (0:ℝ) < m := by positivity
  have hQ' : 2*(Q:ℝ) ≤ m := by exact_mod_cast hQ
  have hnn := d_nonneg n
  have hnear : near n m f ≤ 4*ε*(Real.log n+3) := by
    have he1 : 12*(ε*Q)*d n /(4*((m:ℝ)+1)) ≤ 3*(ε*d n) := by
      field_simp; nlinarith [mul_le_mul_of_nonneg_right (show (Q:ℝ) ≤ m+1 by linarith [Nat.cast_nonneg (α:=ℝ) Q]) (mul_nonneg hε hnn)]
    change near n m f ≤ _ at h'
    linarith [mul_le_mul_of_nonneg_left hdf hε,mul_le_mul_of_nonneg_left hc' hε,mul_nonneg hε (show 0 ≤ Real.log n+3 by linarith)]
  have hm0 : 0 ≤ near n m f := sum_nonneg (fun a ha => mul_nonneg (product_nonneg ..) (hf a ha))
  have hs : (1+2*((Q:ℝ)/m))^2 ≤ 4 := by
    have h' : (Q:ℝ)/m ≤ 1/2 := (div_le_iff₀ hm').mpr (by linarith)
    have : 0 ≤ (Q:ℝ)/m := by positivity
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1+2*((Q:ℝ)/m)+2) (show 0 ≤ 2-(1+2*((Q:ℝ)/m)) by linarith)]
  exact ((frozen_bounds H f hm hQ hcell hf).2.trans (mul_le_mul_of_nonneg_right hs hm0)).trans (by linarith)
/-- Direct nonasymptotic bound on the pointwise shape. -/
theorem model_le_shape (n : ℕ) (hn : 1 ≤ Real.log n) : model n ≤ Real.sqrt (Real.log n / n) := by
  apply Real.le_sqrt_of_sq_le
  have hn' : 0 < (n:ℝ) := by
    by_contra! h; have : n = 0 := by exact_mod_cast Nat.le_zero.mp (show n ≤ 0 by exact_mod_cast h)
    norm_num [this] at hn
  rw [le_div_iff₀ hn']
  nlinarith [model_sq_cap n n n le_rfl le_rfl,sq_nonneg (model n),d_le_log n]

/-- The finite convergence criterion with arbitrary row discrepancy E. -/
theorem frozen_limit (m p Q H : ℕ → ℕ) (ε E : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (σ : ℝ)
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 0))
    (hQ : Tendsto (fun n => (Q n:ℝ)/m n) atTop (𝓝 0))
    (hE : Tendsto (fun n => E n/((m n:ℝ)+1)) atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hrows : ∀ᶠ n in atTop, 0 < m n ∧ 0 < p n ∧ 0 ≤ ε n ∧ 0 ≤ E n ∧ Prefixes n (m n) (p n) (f n) σ (ε n) (E n))
    (hcell : ∀ᶠ n in atTop, ∀ a, m n ≤ a → a ≤ n → 0 < H a ∧ H a ≤ Q n)
    (hf : ∀ᶠ n in atTop, ∀ a ∈ window n (m n), 0 ≤ f n a) :
    Tendsto (fun n => frozen n (m n) H (f n) / Real.log n) atTop (𝓝 (σ/4)) := by
  have hnear := near_limit m p E ε f σ hm hE hε hrows
  have hmul : Tendsto (fun n => (1+2*((Q n:ℝ)/m n))^2) atTop (𝓝 1) := by
    simpa using (((hQ.const_mul 2).const_add 1).pow 2)
  have hupper := hmul.mul hnear
  simp only [one_mul] at hupper
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hnear hupper
  all_goals
    filter_upwards [hrows,hcell,hf,hQ.eventually_le_const (by norm_num : (0:ℝ)<1/2),ht.eventually_gt_atTop 0] with n hpos hc hf hQ' hlog
    have hpos' : 0 < (m n:ℝ) := by exact_mod_cast hpos.1
    have h' := (div_le_iff₀ hpos').mp hQ'
    have hc' : 2*Q n ≤ m n := by exact_mod_cast (show (2:ℝ)*(Q n) ≤ m n by linarith)
    have hh := frozen_bounds H (f n) hpos.1 hc' hc hf
  · exact div_le_div_of_nonneg_right hh.1 hlog.le
  · simpa only [near,←mul_div_assoc] using div_le_div_of_nonneg_right hh.2 hlog.le

/-- Equivalent criterion using periodic rows. -/
theorem frozen_limit_periodic (m p Q H : ℕ → ℕ) (ε : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (σ : ℝ)
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 0))
    (hQ : Tendsto (fun n => (Q n:ℝ)/m n) atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hrows : ∀ᶠ n in atTop, 0 < m n ∧ 0 < p n ∧ 0 ≤ ε n ∧ Periods n (m n) (p n) (Q n) (f n) σ (ε n))
    (hcell : ∀ᶠ n in atTop, ∀ a, m n ≤ a → a ≤ n → 0 < H a ∧ H a ≤ Q n)
    (hf : ∀ᶠ n in atTop, ∀ a ∈ window n (m n), 0 ≤ f n a) :
    Tendsto (fun n => frozen n (m n) H (f n) / Real.log n) atTop (𝓝 (σ/4)) := by
  apply frozen_limit m p Q H ε (fun n => (|σ| + ε n)*Q n) f σ hm hQ _ hε _ hcell hf
  · have hq' : Tendsto (fun n => (Q n:ℝ)/((m n:ℝ)+1)) atTop (𝓝 0) := by
      apply squeeze_zero' (by filter_upwards with n; positivity) _ hQ
      filter_upwards [hrows] with n nh
      apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast nh.1) (by linarith)
    simpa only [mul_div_assoc,add_zero,mul_zero] using (hε.const_add (|σ|)).mul hq'
  · filter_upwards [hrows] with n nh
    exact ⟨nh.1,nh.2.1,nh.2.2.1,mul_nonneg (add_nonneg (abs_nonneg _) nh.2.2.1) (Nat.cast_nonneg _),nh.2.2.2.pref⟩

/-- Low cutoff, middle stage break, largest period of a near row and its two cells. -/
def lower (c : Chart) (n : ℕ) := c.place (c.stage n-1)
def pivot (c : Chart) (n : ℕ) := c.place (c.stage n)
def size (c : Chart) (a : ℕ) := c.place (c.hi (c.stage a))
def periodBound (c : Chart) (n : ℕ) := max (c.place (c.hi (c.stage n-1))) (c.place (c.hi (c.stage n)))

theorem nearby_stage (c : Chart) {n a : ℕ} (ha : lower c n ≤ a) (hn : a ≤ n) :
    c.stage a = c.stage n-1 ∨ c.stage a = c.stage n := by
  have ha0 : 0 < a := (c.place_pos _).trans_le ha
  by_cases hp : a < c.place (c.stage n)
  · left; apply (c.stage_eq_iff ha0).2; refine ⟨ha,?_⟩
    have hk : c.stage n ≠ 0 := by intro hk; rw [hk,c.place_zero] at hp; omega
    rwa [show c.stage n-1+1 = c.stage n by omega]
  · right; exact (c.stage_eq_iff ha0).2 ⟨Nat.le_of_not_gt hp,hn.trans_lt (c.lt_place_succ_stage _)⟩

theorem bound_cells (c : Chart) (n a : ℕ) (ha : lower c n ≤ a) (hn : a ≤ n) :
    0 < size c a ∧ size c a ≤ periodBound c n := by
  refine ⟨c.place_pos _,?_⟩
  rcases nearby_stage c ha hn with h|h <;> dsimp only [size,periodBound] <;> rw [h]
  · apply le_max_left
  · apply le_max_right

theorem lower_grows (c : Chart) : Tendsto (lower c) atTop atTop := by
  have h : Tendsto (fun n => c.stage n-1) atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    filter_upwards [c.tendsto_stage.eventually_ge_atTop (N+1)] with n hn; omega
  exact c.strictMono_place.tendsto_atTop.comp h

/-- Marginal presence probability of an actual integer given the activation probability for its key. -/
def marginal (c : Chart) (q : Key → ℝ) (a : ℕ) : ℝ := (c.key a).elim 0 q

open scoped Classical in
def normalized (c : Chart) (D : ℕ → ℝ) (a : ℕ) : ℝ := if c.support a then (D (c.stage a))⁻¹ else 0

def row (c : Chart) (D : ℕ → ℝ) (flag : ℕ → ℕ → ℝ) (n a : ℕ) : ℝ :=
  (normalized c D a * normalized c D (n-a)) * flag n a

def fakeMean (c : Chart) (q : Key → ℝ) (flag : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ window n (lower c n), (marginal c q a * marginal c q (n-a)) * flag n a

def Unclipped (c : Chart) (D : ℕ → ℝ) (q : Key → ℝ) (a : ℕ) : Prop :=
  c.support a → q (c.keyAt (c.stage a) a) = model (base (size c) a) / D (c.stage a)

theorem marginal_eq (c : Chart) {D : ℕ → ℝ} {q : Key → ℝ} {a : ℕ} (h : Unclipped c D q a) :
    marginal c q a = model (base (size c) a) * normalized c D a := by
  classical
  by_cases hs : c.support a <;> simp [marginal, Chart.key,normalized,hs]
  simpa [div_eq_mul_inv] using h hs

theorem fake_eq_frozen (c : Chart) (D : ℕ → ℝ) (q : Key → ℝ) (flag : ℕ → ℕ → ℝ) (n : ℕ)
    (hq : ∀ a, lower c n ≤ a → a ≤ n → Unclipped c D q a) :
    fakeMean c q flag n = frozen n (lower c n) (size c) (row c D flag n) := by
  apply sum_congr rfl
  intro a ha
  obtain ⟨han,hla,hlb⟩ := mem_window.mp ha
  rw [marginal_eq c (hq _ hla han),marginal_eq c (hq _ hlb (Nat.sub_le ..))]; dsimp [row]; ring

theorem fake_eventually (c : Chart) (D : ℕ → ℝ) (q : Key → ℝ) (flag : ℕ → ℕ → ℝ) (hq : ∀ᶠ a in atTop, Unclipped c D q a) :
    ∀ᶠ n in atTop, fakeMean c q flag n = frozen n (lower c n) (size c) (row c D flag n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hq
  filter_upwards [(lower_grows c).eventually_ge_atTop N] with n hn
  exact fake_eq_frozen c D q flag n (fun a ha _ => hN _ (hn.trans ha))

private theorem row_nonneg (c : Chart) {D : ℕ → ℝ} {flag : ℕ → ℕ → ℝ} (hD : ∀ i, 0 ≤ D i) (hflag : ∀ n a, 0 ≤ flag n a) (n a : ℕ) :
    0 ≤ row c D flag n a := by
  classical
  have h (a : ℕ) : 0 ≤ normalized c D a := by dsimp only [normalized]; split <;> simp [hD]
  exact mul_nonneg (mul_nonneg (h a) (h (n-a))) (hflag ..)

/-- Main chart adapter with prefix sums supplied by the digit-row layer. -/
theorem fake_limit (c : Chart) (D : ℕ → ℝ) (q : Key → ℝ) (flag : ℕ → ℕ → ℝ) (σ : ℝ) (ε E : ℕ → ℝ)
    (hD : ∀ i, 0 ≤ D i) (hflag : ∀ n a, 0 ≤ flag n a) (hq : ∀ᶠ a in atTop, Unclipped c D q a)
    (hcut : Tendsto (fun n => (lower c n:ℝ)/n) atTop (𝓝 0))
    (hperiod : Tendsto (fun n => (periodBound c n:ℝ)/lower c n) atTop (𝓝 0))
    (hE : Tendsto (fun n => E n/((lower c n:ℝ)+1)) atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hrows : ∀ᶠ n in atTop, 0 ≤ ε n ∧ 0 ≤ E n ∧ Prefixes n (lower c n) (pivot c n) (row c D flag n) σ (ε n) (E n)) :
    Tendsto (fun n => fakeMean c q flag n / Real.log n) atTop (𝓝 (σ/4)) := by
  apply Tendsto.congr' _ (frozen_limit (lower c) (pivot c) (periodBound c) (size c) ε E (row c D flag) σ hcut hperiod hE hε _
    (.of_forall (bound_cells c)) (.of_forall (fun n a _ => row_nonneg c hD hflag n a)))
  · filter_upwards [fake_eventually c D q flag hq] with n hn; rw [hn]
  · filter_upwards [hrows] with n hn; exact ⟨c.place_pos _,c.place_pos _,hn⟩

/-- Main chart adapter with period masses. -/
theorem fake_limit_periodic (c : Chart) (D : ℕ → ℝ) (q : Key → ℝ) (flag : ℕ → ℕ → ℝ) (σ : ℝ) (ε : ℕ → ℝ)
    (hD : ∀ i, 0 ≤ D i) (hflag : ∀ n a, 0 ≤ flag n a) (hq : ∀ᶠ a in atTop, Unclipped c D q a)
    (hcut : Tendsto (fun n => (lower c n:ℝ)/n) atTop (𝓝 0))
    (hperiod : Tendsto (fun n => (periodBound c n:ℝ)/lower c n) atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hrows : ∀ᶠ n in atTop, 0 ≤ ε n ∧ Periods n (lower c n) (pivot c n) (periodBound c n) (row c D flag n) σ (ε n)) :
    Tendsto (fun n => fakeMean c q flag n / Real.log n) atTop (𝓝 (σ/4)) := by
  apply Tendsto.congr' _ (frozen_limit_periodic (lower c) (pivot c) (periodBound c) (size c) ε (row c D flag) σ hcut hperiod hε _
    (.of_forall (bound_cells c)) (.of_forall (fun n a _ => row_nonneg c hD hflag n a)))
  · filter_upwards [fake_eventually c D q flag hq] with n hn; rw [hn]
  · filter_upwards [hrows] with n hn; exact ⟨c.place_pos _,c.place_pos _,hn⟩
/-- Two removed high slots suffice for the deterministic mean and freeze estimates. -/
theorem separation (c : Chart) (hradix : Tendsto (fun i => (c.slot i).r) atTop atTop)
    (hhi : ∀ᶠ i in atTop, c.hi i+2 ≤ i) :
    Tendsto (fun n => (lower c n:ℝ)/n) atTop (𝓝 0) ∧
    Tendsto (fun n => (periodBound c n:ℝ)/lower c n) atTop (𝓝 0) := by
  have hstage (t : ℕ) : Tendsto (fun n => c.stage n-t) atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    filter_upwards [c.tendsto_stage.eventually_ge_atTop (N+t)] with n hn; omega
  have hinv (t : ℕ) : Tendsto (fun n => 1/((c.slot (c.stage n-t)).r:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (hradix.comp (hstage t))).const_div_atTop (1:ℝ)
  constructor
  · apply squeeze_zero' (by filter_upwards with n; positivity) _ (hinv 1)
    filter_upwards [c.tendsto_stage.eventually_ge_atTop 1,eventually_ge_atTop 1] with n hn hn'
    have hpos : 0 < (n:ℝ) := by exact_mod_cast hn'
    have hrpos : 0 < ((c.slot (c.stage n-1)).r:ℝ) := by exact_mod_cast (c.slot _).pos
    have hp := c.place_succ (c.stage n-1)
    rw [show c.stage n-1+1=c.stage n by omega] at hp
    have h : (c.place (c.stage n-1) : ℝ)* (c.slot (c.stage n-1)).r ≤ n :=
      by exact_mod_cast (le_trans hp.symm.le (c.place_stage_le hn'))
    exact (div_le_div_iff₀ hpos hrpos).mpr (by simpa [lower] using h)
  · apply squeeze_zero' (by filter_upwards with n; positivity) _ (hinv 2)
    filter_upwards [c.tendsto_stage.eventually_ge_atTop 2,(hstage 1).eventually hhi,c.tendsto_stage.eventually hhi] with n hk h₁ h₂
    have hmax : periodBound c n ≤ c.place (c.stage n-2) := by
      dsimp only [periodBound]; apply max_le <;> apply c.strictMono_place.monotone <;> omega
    have hm : lower c n = c.place (c.stage n-2)*(c.slot (c.stage n-2)).r := by
      have h := c.place_succ (c.stage n-2); rwa [show c.stage n-2+1=c.stage n-1 by omega] at h
    have hr : 0 < ((c.slot (c.stage n-2)).r:ℝ) := by exact_mod_cast (c.slot _).pos
    have hm0 : 0 < (lower c n:ℝ) := by exact_mod_cast c.place_pos _
    apply (div_le_div_iff₀ hm0 hr).mpr
    rw [one_mul,hm,Nat.cast_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmax) hr.le

/-- Quantitative heavy row estimate for the physical clipped probability, including freezing
and arbitrary huge later exponential tilts. -/
theorem fake_marked_le (c : Chart) (D : ℕ → ℝ) (q : Key → ℝ) (flag : ℕ → ℕ → ℝ) (n : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (hD : ∀ i, 0 ≤ D i) (hflag : ∀ n a, 0 ≤ flag n a)
    (hq : ∀ a, lower c n ≤ a → a ≤ n → Unclipped c D q a)
    (hcut : 2*lower c n ≤ n+1) (hper : 2*periodBound c n ≤ lower c n)
    (hrows : Prefixes n (lower c n) (pivot c n) (row c D flag n) 0 ε (ε * periodBound c n)) :
    fakeMean c q flag n ≤ 16*ε*(Real.log n+3) := by
  rw [fake_eq_frozen c D q flag n hq]
  exact frozen_marked_le hcut (c.place_pos _) (c.place_pos _) hper _ _ (bound_cells c n)
    (fun a _ => row_nonneg c hD hflag n a) hε hrows

/-- An arbitrary positive amplification `B n` of a marked physical mean still costs `o(log n)`
if the similarly amplified full-period relative rate tends to zero. -/
theorem fake_marked_limit (c : Chart) (D : ℕ → ℝ) (q : Key → ℝ) (flag : ℕ → ℕ → ℝ) (ε B : ℕ → ℝ)
    (hD : ∀ i, 0 ≤ D i) (hflag : ∀ n a, 0 ≤ flag n a) (hq : ∀ᶠ a in atTop, Unclipped c D q a)
    (hcut : ∀ᶠ n in atTop, 2*lower c n ≤ n+1) (hper : ∀ᶠ n in atTop, 2*periodBound c n ≤ lower c n)
    (hB : ∀ᶠ n in atTop, 0 ≤ B n) (hε : Tendsto (fun n => B n * ε n) atTop (𝓝 0))
    (hrows : ∀ᶠ n in atTop, 0 ≤ ε n ∧ Periods n (lower c n) (pivot c n) (periodBound c n) (row c D flag n) 0 (ε n)) :
    Tendsto (fun n => B n * fakeMean c q flag n / Real.log n) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hq
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ (show Tendsto (fun n => 32*(B n*ε n)) atTop (𝓝 0) by simpa using hε.const_mul 32)
  all_goals
    filter_upwards [hcut,hper,hB,hrows,(lower_grows c).eventually_ge_atTop N,ht.eventually_ge_atTop 3] with n hc hp hB' hrow hn hlog
    have hq' : ∀ a, lower c n ≤ a → a ≤ n → Unclipped c D q a := fun _ ha _ => hN _ (hn.trans ha)
    have hlog' : 0 < Real.log n := by linarith
  · apply div_nonneg _ hlog'.le; apply mul_nonneg hB'
    rw [fake_eq_frozen c D q flag n hq']
    exact sum_nonneg (fun a _ => mul_nonneg (mul_nonneg (model_nonneg _) (model_nonneg _)) (row_nonneg c hD hflag n a))
  · have hrow' := hrow.2.pref
    simp only [abs_zero,zero_add] at hrow'
    have hh := fake_marked_le c D q flag n hrow.1 hD hflag hq' hc hp hrow'
    rw [div_le_iff₀ hlog']; nlinarith [mul_le_mul_of_nonneg_left hh hB', mul_nonneg (mul_nonneg hB' hrow.1) (sub_nonneg.mpr hlog)]

end
end Erdos66.Frozen
