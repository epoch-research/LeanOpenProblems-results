import Submission.Base

/-!
The harmonic weights and an auxiliary Dickman function, by the method of steps.
All three functions are extended constantly to the left. To keep the integrands
continuous on the whole line, we use `max 1 v` in place of the denominator `v`;
this makes no difference on the intervals of integration.
-/

set_option autoImplicit false

noncomputable section
namespace E970.Harm.LawAux
open Set Filter Topology

/-- An operator that only consults the input at points of `[0,x-1]` when
computing the value at `x` has a fixed point. Its iterates actually stabilize
on every interval bounded above, so there are no convergence issues. -/
private theorem steps {E : Type*} [TopologicalSpace E] (e : E)
    (F : (ℝ → E) → ℝ → E)
    (hc : ∀ u, Continuous u → Continuous (F u))
    (hd : ∀ u v x, (∀ y : ℝ, 0 ≤ y → y ≤ x - 1 → u y = v y) → F u x = F v x) :
    ∃ u, Continuous u ∧ u = F u := by
  let U : ℕ → ℝ → E := fun n => F^[n] (fun _ => e)
  have step (n : ℕ) : U (n+1) = F (U n) := Function.iterate_succ_apply' _ _ _
  have c (n : ℕ) : Continuous (U n) := by
    induction n with
    | zero => exact continuous_const
    | succ n ih => rw [step]; exact hc _ ih
  have stable (n : ℕ) (x : ℝ) (hx : x ≤ n) : U (n+1) x = U (n+2) x := by
    induction n generalizing x with
    | zero =>
      rw [step 1, step 0]
      apply hd
      intro y hy hyx
      norm_num at hx
      linarith
    | succ n ih =>
      rw [step (n+1), step (n+2)]
      apply hd
      intro y _ hy
      apply ih
      push_cast at hx
      linarith
  let u (x : ℝ) := U (⌈x⌉₊ + 1) x
  have agree (x : ℝ) (n : ℕ) (h : x ≤ n) : u x = U (n+1) x := by
    have hn : ⌈x⌉₊ ≤ n := Nat.ceil_le.mpr h
    clear h
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (stable n x (Nat.ceil_le.mp hn))
  refine ⟨u, continuous_iff_continuousAt.mpr ?_, ?_⟩
  · intro x
    obtain ⟨n, hn⟩ := exists_nat_gt x
    apply (c (n+1)).continuousAt.congr
    filter_upwards [Iio_mem_nhds hn] with y hy
    exact (agree y n (le_of_lt hy)).symm
  · funext x
    obtain ⟨n, hn⟩ := exists_nat_gt x
    rw [agree x (n+1) (by push_cast; linarith), step (n+1)]
    apply hd
    intro y _ hy
    exact (agree y n (by linarith)).symm

/-! ### Scalar delay equations -/

/-- Prescribe the constant `c` up to `a+1` and subtract a delayed primitive. -/
def delay (a c : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  c - ∫ v in a..max a (x-1), H v

variable {H K : ℝ → ℝ} {a c x y : ℝ}

lemma primitive_deriv (hH : Continuous H) (a x : ℝ) :
    HasDerivAt (fun t => ∫ v in a..t, H v) (H x) x :=
  intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable _ _)
    (hH.stronglyMeasurableAtFilter _ _) hH.continuousAt

lemma primitive_cont (hH : Continuous H) (a : ℝ) :
    Continuous (fun t => ∫ v in a..t, H v) :=
  continuous_iff_continuousAt.mpr fun x => (primitive_deriv hH a x).continuousAt

lemma delay_cont (hH : Continuous H) (a c : ℝ) : Continuous (delay a c H) :=
  continuous_const.sub ((primitive_cont hH a).comp
    (continuous_const.max (continuous_id'.sub continuous_const)))

lemma delay_init (h : x - 1 ≤ a) : delay a c H x = c := by
  simp [delay, max_eq_left h]

lemma delay_congr (ha : 0 ≤ a) (h : ∀ v : ℝ, 0 ≤ v → v ≤ x - 1 → H v = K v) :
    delay a c H x = delay a c K x := by
  rcases le_total (x-1) a with hx|hx
  · rw [delay_init hx, delay_init hx]
  · unfold delay
    rw [max_eq_right hx]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    exact fun v hv => h v (ha.trans hv.1) hv.2

lemma delay_deriv (hH : Continuous H) (hx : a < x - 1) :
    HasDerivAt (delay a c H) (-(H (x-1))) x := by
  apply (((primitive_deriv hH a (x-1)).comp_sub_const x 1).const_sub c).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show a + 1 < x by linarith)] with t ht
  have hta : a ≤ t - 1 := by change a + 1 < t at ht; linarith
  simp only [delay, max_eq_right hta]

lemma delay_sub (hH : Continuous H) (hx : a ≤ x - 1) (hxy : x ≤ y) :
    delay a c H x - delay a c H y = ∫ v in (x-1)..(y-1), H v := by
  unfold delay
  rw [max_eq_right hx, max_eq_right (show a ≤ y - 1 by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hH.intervalIntegrable a (x-1))
      (hH.intervalIntegrable _ (y-1))]
  ring

lemma delay_antitone (hH : Continuous H) (hn : ∀ v, a ≤ v → 0 ≤ H v) :
    Antitone (delay a c H) := by
  intro x y hxy
  let u := max a (x-1)
  let v := max a (y-1)
  have huv : u ≤ v := max_le_max_left _ (sub_le_sub_right hxy _)
  have hi : 0 ≤ ∫ t in u..v, H t := intervalIntegral.integral_nonneg huv
    (fun t ht => hn t ((le_max_left _ _).trans ht.1))
  unfold delay
  rw [← intervalIntegral.integral_add_adjacent_intervals (hH.intervalIntegrable a u)
    (hH.intervalIntegrable u v)]
  exact sub_le_sub_left (le_add_of_nonneg_right hi) _

/-! ### The system for f, g and D -/

def den (v : ℝ) := max 1 v
def kernel (h : ℝ → ℝ) (v : ℝ) := ((v+1)/den v^2) * h v
def back (h : ℝ → ℝ) (v : ℝ) := h v / den v

lemma den_eq {v : ℝ} (hv : 1 ≤ v) : den v = v := max_eq_right hv
lemma den_pos (v : ℝ) : 0 < den v := zero_lt_one.trans_le (le_max_left _ _)
lemma den_cont : Continuous den := continuous_const.max continuous_id'

lemma kernel_cont (hh : Continuous H) : Continuous (kernel H) :=
  ((continuous_id'.add continuous_const).div (den_cont.pow 2)
    (fun v => pow_ne_zero _ (den_pos v).ne')).mul hh

lemma back_cont (hh : Continuous H) : Continuous (back H) :=
  hh.div den_cont (fun v => (den_pos v).ne')

private def next (u : ℝ → ℝ × ℝ × ℝ) (x : ℝ) : ℝ × ℝ × ℝ :=
  (delay 1 2 (kernel (fun v => (u v).2.1)) x,
   delay 2 1 (kernel (fun v => (u v).1)) x,
   delay 1 1 (back (fun v => (u v).2.2)) x)

private theorem solution : ∃ u, Continuous u ∧ u = next u := by
  apply steps ((0,0,0) : ℝ × ℝ × ℝ) next
  · intro u hu
    exact (delay_cont (kernel_cont hu.snd.fst) 1 2).prodMk
      ((delay_cont (kernel_cont hu.fst) 2 1).prodMk (delay_cont (back_cont hu.snd.snd) 1 1))
  · intro u v x h
    apply Prod.ext
    · apply delay_congr (by norm_num)
      intro y hy hyx
      simp only [kernel, h y hy hyx]
    · apply Prod.ext
      · apply delay_congr (by norm_num)
        intro y hy hyx
        simp only [kernel, h y hy hyx]
      · apply delay_congr (by norm_num)
        intro y hy hyx
        simp only [back, h y hy hyx]

private def U : ℝ → ℝ × ℝ × ℝ := solution.choose
private lemma U_cont : Continuous U := solution.choose_spec.1
private lemma U_eq (x : ℝ) : U x = next U x := congrFun solution.choose_spec.2 x

def f (x : ℝ) := (U x).1
def g (x : ℝ) := (U x).2.1
def D (x : ℝ) := (U x).2.2

lemma f_cont : Continuous f := U_cont.fst
lemma g_cont : Continuous g := U_cont.snd.fst
lemma D_cont : Continuous D := U_cont.snd.snd

lemma f_eq : f = delay 1 2 (kernel g) :=
  funext fun x => congrArg Prod.fst (U_eq x)
lemma g_eq : g = delay 2 1 (kernel f) :=
  funext fun x => congrArg (fun u => u.2.1) (U_eq x)
lemma D_eq : D = delay 1 1 (back D) :=
  funext fun x => congrArg (fun u => u.2.2) (U_eq x)

lemma f_init (hx : x ≤ 2) : f x = 2 := by
  rw [f_eq]; exact delay_init (by linarith)
lemma g_init (hx : x ≤ 3) : g x = 1 := by
  rw [g_eq]; exact delay_init (by linarith)
lemma D_init (hx : x ≤ 2) : D x = 1 := by
  rw [D_eq]; exact delay_init (by linarith)

lemma f_deriv (hx : 2 < x) : HasDerivAt f (-(x/(x-1)^2 * g (x-1))) x := by
  rw [f_eq]
  simpa only [kernel, den_eq (show 1 ≤ x-1 by linarith), sub_add_cancel] using
    delay_deriv (c := 2) (kernel_cont g_cont) (show 1 < x - 1 by linarith)

lemma g_deriv (hx : 3 < x) : HasDerivAt g (-(x/(x-1)^2 * f (x-1))) x := by
  rw [g_eq]
  simpa only [kernel, den_eq (show 1 ≤ x-1 by linarith), sub_add_cancel] using
    delay_deriv (c := 1) (kernel_cont f_cont) (show 2 < x - 1 by linarith)

lemma D_deriv (hx : 2 < x) : HasDerivAt D (-(D (x-1)/(x-1))) x := by
  have h := delay_deriv (c := 1) (back_cont D_cont) (show 1 < x - 1 by linarith)
  rw [← D_eq] at h
  simpa only [back, den_eq (show 1 ≤ x-1 by linarith)] using h

lemma kernel_integral (H : ℝ → ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) :
    (∫ v in x..y, kernel H v) = ∫ v in x..y, ((v+1)/v^2) * H v := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hxy]
  intro v hv
  simp only [kernel, den_eq (hx.trans hv.1)]

lemma f_sub (hx : 2 ≤ x) (hxy : x ≤ y) :
    f x - f y = ∫ v in (x-1)..(y-1), ((v+1)/v^2) * g v := by
  rw [f_eq, delay_sub (kernel_cont g_cont) (by linarith) hxy,
    kernel_integral g (by linarith) (by linarith)]

lemma g_sub (hx : 3 ≤ x) (hxy : x ≤ y) :
    g x - g y = ∫ v in (x-1)..(y-1), ((v+1)/v^2) * f v := by
  rw [g_eq, delay_sub (kernel_cont f_cont) (by linarith) hxy,
    kernel_integral f (by linarith) (by linarith)]

end E970.Harm.LawAux
