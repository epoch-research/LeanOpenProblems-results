import Mathlib
import Submission.HN3.Envelope

/-! # Nine vertices and eighteen analytic unit-summand phases

The vertices are the center, five consecutive spokes of the unit hexagon, and a small
rotated equilateral triangle.  All nine are translated along the *same* vector `v`.
The counterclockwise sheet is indexed by `true`.
-/

noncomputable section
namespace HNMask9Geometry

open ComplexConjugate Filter Set
open scoped Topology ContDiff

abbrev PhaseIdx := Fin 9 × Bool

def ang (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)
def R : ℂ := ang (Real.pi / 3)
def h : ℂ := ⟨5 / 6, Real.sqrt 11 / 6⟩
def v : ℂ := 1 + 2 * Complex.I

def spoke (k : Fin 5) : Fin 9 := ⟨k.val + 1, by omega⟩
def tip (k : Fin 3) : Fin 9 := ⟨k.val + 6, by omega⟩
def Q (k : ℕ) : ℂ := (1 - h) * R ^ (2*k)
def p (j : Fin 9) : ℂ :=
  if j = 0 then 0 else if j.val ≤ 5 then R^(j.val-1) else Q (j.val-6)

def moving (j : Fin 9) (t : ℝ) : ℂ := p j + (t : ℂ) * v

@[simp] theorem p_zero : p 0 = 0 := by simp [p]
@[simp] theorem p_spoke (k : Fin 5) : p (spoke k) = R ^ k.val := by
  have h₀ : spoke k ≠ 0 := by
    intro he; have hh := congrArg Fin.val he; change k.val + 1 = 0 at hh; omega
  rw [p, if_neg h₀, if_pos (show (spoke k).val ≤ 5 by dsimp [spoke]; omega)]
  simp [spoke]
@[simp] theorem p_tip (k : Fin 3) : p (tip k) = Q k.val := by
  have h₀ : tip k ≠ 0 := by
    intro he; have hh := congrArg Fin.val he; change k.val + 6 = 0 at hh; omega
  rw [p, if_neg h₀, if_neg (show ¬ (tip k).val ≤ 5 by dsimp [tip]; omega)]
  simp [tip]

@[simp] theorem moving_zero (j : Fin 9) : moving j 0 = p j := by simp [moving]
@[simp] theorem norm_ang (x : ℝ) : ‖ang x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem ang_zero : ang 0 = 1 := by simp [ang]
theorem ang_add (x y : ℝ) : ang (x+y) = ang x * ang y := by
  simp [ang, add_mul, Complex.exp_add]
theorem ang_arg {z : ℂ} (hz : ‖z‖ = 1) : ang z.arg = z := by
  simpa [ang, hz] using Complex.norm_mul_exp_arg_mul_I z

theorem R_coords : R = ⟨1/2, Real.sqrt 3/2⟩ := by
  apply Complex.ext <;> simp only [R, ang, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
theorem h_formula : h = (5 + Complex.I * (Real.sqrt 11 : ℂ))/6 := by
  apply Complex.ext <;> norm_num [h, Complex.div_re, Complex.div_im, Complex.normSq_apply]
theorem R_primitive : IsPrimitiveRoot R 6 := by
  convert Complex.isPrimitiveRoot_exp 6 (by decide) using 2
  unfold R ang
  congr 1
  push_cast
  ring
@[simp] theorem R_pow_six : R^6 = 1 := R_primitive.pow_eq_one
@[simp] theorem norm_R : ‖R‖ = 1 := norm_ang _
@[simp] theorem normSq_R : Complex.normSq R = 1 := by simp [Complex.normSq_eq_norm_sq]
@[simp] theorem normSq_h : Complex.normSq h = 1 := by
  simp only [h, Complex.normSq_mk]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 11 by norm_num)]
@[simp] theorem normSq_one_sub_h : Complex.normSq (1-h) = 1/3 := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, h]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 11 by norm_num)]
@[simp] theorem normSq_Q (k : ℕ) : Complex.normSq (Q k) = 1/3 := by simp [Q, map_mul, map_pow]

/-- Cases on the three geometrically different sorts of vertex. -/
private theorem vertex_cases (j : Fin 9) : j = 0 ∨ (∃ k, j = spoke k) ∨ ∃ k, j = tip k := by
  by_cases h₀ : j.val = 0
  · exact Or.inl (Fin.ext h₀)
  by_cases hs : j.val ≤ 5
  · exact Or.inr (Or.inl ⟨⟨j.val-1, by omega⟩, Fin.ext (by dsimp [spoke]; omega)⟩)
  · exact Or.inr (Or.inr ⟨⟨j.val-6, by omega⟩, Fin.ext (by dsimp [tip]; omega)⟩)

theorem p_injective : Function.Injective p := by
  intro i j hij
  have hn := congrArg Complex.normSq hij
  rcases vertex_cases i with rfl | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases vertex_cases j with rfl | ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
    simp only [p_zero, Complex.normSq_zero, p_spoke, map_pow, normSq_R, one_pow,
      p_tip, normSq_Q] at hn hij <;> try norm_num at hn <;> try rfl
  · exact congrArg spoke (Fin.ext (R_primitive.pow_inj (by omega) (by omega) hij))
  · have hne : 1-h ≠ 0 := Complex.normSq_pos.mp (by rw [normSq_one_sub_h]; norm_num)
    have he := R_primitive.pow_inj (i := 2*a.val) (j := 2*b.val) (by omega) (by omega)
      (mul_left_cancel₀ hne hij)
    exact congrArg tip (Fin.ext (by omega))

private theorem normSq_p_lt (j : Fin 9) : Complex.normSq (p j) < 4 := by
  rcases vertex_cases j with rfl | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> norm_num [map_pow]
private theorem normSq_p_pos {j : Fin 9} (hj : j ≠ 0) : 0 < Complex.normSq (p j) :=
  Complex.normSq_pos.mpr fun he ↦ hj (p_injective (he.trans p_zero.symm))

/-- The algebraic intersection of two unit circles.  Its angular coordinate is lifted
on the chart *relative to the initial unit summand*, so the negative real axis is harmless. -/
private def height (z : ℂ) : ℝ := Real.sqrt (1 / Complex.normSq z - 1/4)
private def sheet (z : ℂ) (b : Bool) : ℂ := z * ⟨1/2, if b then height z else -height z⟩

private theorem height_pos_arg {z : ℂ} (hp : 0 < Complex.normSq z) (hlt : Complex.normSq z < 4) :
    0 < 1 / Complex.normSq z - 1/4 := by
  rw [sub_pos, div_lt_div_iff₀ (by norm_num) hp]
  linarith

private theorem sheet_norm {z : ℂ} (hp : 0 < Complex.normSq z) (hlt : Complex.normSq z < 4)
    (b : Bool) : ‖sheet z b‖ = 1 := by
  have hh : height z ^ 2 = 1 / Complex.normSq z - 1/4 :=
    Real.sq_sqrt (height_pos_arg hp hlt).le
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  rw [Complex.sq_norm, sheet, Complex.normSq_mul, Complex.normSq_mk (1/2)]
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, ← sq, neg_sq, hh] <;>
    field_simp [hp.ne'] <;> ring

private theorem sheet_sum (z : ℂ) : sheet z true + sheet z false = z := by
  rw [sheet, sheet, ← mul_add]
  have he : ((⟨1/2, height z⟩ : ℂ) + ⟨1/2,-height z⟩) = 1 := by
    apply Complex.ext <;> norm_num
  simp only [Bool.false_eq_true, if_false, if_true, he, mul_one]

private def sheetPhi (j : Fin 9) (b : Bool) (t : ℝ) :=
  (sheet (p j) b).arg + (sheet (moving j t) b / sheet (p j) b).arg

/-- Real-valued lifts, not circle-valued angles. At the center we use a signed radius
`t * ‖v‖`, rather than `|t| * ‖v‖`, to extend analytically *through* zero. -/
def phi (a : PhaseIdx) (t : ℝ) : ℝ :=
  if a.1 = 0 then v.arg + (if a.2 then 1 else -1) * Real.arccos (t * ‖v‖ / 2)
  else sheetPhi a.1 a.2 t

private theorem ang_sheetPhi {j : Fin 9} (hj : j ≠ 0) (b : Bool) {t : ℝ}
    (hp : 0 < Complex.normSq (moving j t)) (hlt : Complex.normSq (moving j t) < 4) :
    ang (phi (j,b) t) = sheet (moving j t) b := by
  have h₀ := sheet_norm (normSq_p_pos hj) (normSq_p_lt j) b
  have ht := sheet_norm hp hlt b
  simp only [phi, hj, if_false, sheetPhi, ang_add, ang_arg h₀,
    ang_arg (show ‖sheet (moving j t) b / sheet (p j) b‖ = 1 by simp [ht, h₀])]
  exact mul_div_cancel₀ _ (norm_ne_zero_iff.mp (h₀.symm ▸ one_ne_zero))

private theorem ang_sheetPhi_zero {j : Fin 9} (hj : j ≠ 0) (b : Bool) :
    ang (phi (j,b) 0) = sheet (p j) b := by
  simpa using ang_sheetPhi hj b (t := 0) (by simpa using normSq_p_pos hj)
    (by simpa using normSq_p_lt j)

@[fun_prop] private theorem analytic_ofReal (x : ℝ) : AnalyticAt ℝ ((↑) : ℝ → ℂ) x :=
  Complex.ofRealCLM.analyticAt _
@[fun_prop] private theorem analytic_re (z : ℂ) : AnalyticAt ℝ Complex.re z := Complex.reCLM.analyticAt _
@[fun_prop] private theorem analytic_im (z : ℂ) : AnalyticAt ℝ Complex.im z := Complex.imCLM.analyticAt _
@[fun_prop] private theorem analytic_normSq (z : ℂ) : AnalyticAt ℝ (fun w : ℂ ↦ Complex.normSq w) z := by
  simp only [Complex.normSq_apply]; fun_prop
@[fun_prop] private theorem analytic_moving (j : Fin 9) (t : ℝ) : AnalyticAt ℝ (moving j) t := by
  unfold moving; fun_prop

private theorem analytic_sheet {z : ℂ} (hp : 0 < Complex.normSq z) (hlt : Complex.normSq z < 4)
    (b : Bool) : AnalyticAt ℝ (fun w ↦ sheet w b) z := by
  have hs : AnalyticAt ℝ Real.sqrt (1 / Complex.normSq z - 1/4) :=
    (Real.contDiffAt_sqrt (height_pos_arg hp hlt).ne').analyticAt
  have ha : AnalyticAt ℝ (fun w : ℂ ↦ 1 / Complex.normSq w - 1/4) z := by
    fun_prop (disch := exact hp.ne')
  have hh : AnalyticAt ℝ height z := hs.comp (f := fun w : ℂ ↦ 1 / Complex.normSq w - 1/4) ha
  cases b <;> simp only [sheet, Bool.false_eq_true, if_false, if_true, Complex.mk_eq_add_mul_I] <;>
    fun_prop

private theorem analytic_arg {z : ℂ} (hz : z ∈ Complex.slitPlane) : AnalyticAt ℝ Complex.arg z := by
  have hl : AnalyticAt ℝ Complex.log z := (analyticAt_clog hz).restrictScalars
  simpa only [Function.comp_def, Complex.log_im] using (analytic_im _).comp hl

theorem analyticAt_phi_zero (a : PhaseIdx) : AnalyticAt ℝ (phi a) 0 := by
  rcases a with ⟨j,b⟩
  unfold phi
  dsimp only
  by_cases hj : j = 0
  · simp only [hj, if_true]
    have hc : AnalyticAt ℝ Real.arccos ((0:ℝ)*‖v‖/2) :=
      (Real.contDiffAt_arccos (by norm_num) (by norm_num)).analyticAt
    exact analyticAt_const.fun_add (analyticAt_const.fun_mul (hc.comp (f := fun t : ℝ ↦ t*‖v‖/2) (by fun_prop (disch := norm_num))))
  · simp only [hj, if_false, sheetPhi]
    have hs := analytic_sheet (normSq_p_pos hj) (normSq_p_lt j) b
    have hm : AnalyticAt ℝ (fun t ↦ sheet (moving j t) b) 0 :=
      (show AnalyticAt ℝ (fun w ↦ sheet w b) (moving j 0) by simpa using hs).comp (analytic_moving ..)
    have hn := sheet_norm (normSq_p_pos hj) (normSq_p_lt j) b
    have hne : sheet (p j) b ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    have hp : sheet (moving j 0) b / sheet (p j) b ∈ Complex.slitPlane := by simp [hne]
    exact analyticAt_const.fun_add ((analytic_arg hp).comp (f := fun t ↦ sheet (moving j t) b / sheet (p j) b) (hm.fun_div analyticAt_const hne))

theorem continuousAt_phi_zero (a : PhaseIdx) : ContinuousAt (phi a) 0 := (analyticAt_phi_zero a).continuousAt

theorem center_phase_diff : phi (0,true) 0 - phi (0,false) 0 = Real.pi := by
  simp [phi, Real.arccos_zero]

private theorem sum_center {t : ℝ} (hm : -1 ≤ t*‖v‖/2) (hp : t*‖v‖/2 ≤ 1) :
    ang (phi (0,true) t) + ang (phi (0,false) t) = moving 0 t := by
  let x := Real.arccos (t*‖v‖/2)
  have ha : ang x + ang (-x) = (2 * Real.cos x : ℝ) := by
    apply Complex.ext <;> simp only [ang, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg] <;> ring
  have hv : (‖v‖ : ℂ) * ang v.arg = v := Complex.norm_mul_exp_arg_mul_I _
  change ang (v.arg + 1*x) + ang (v.arg + -1*x) = moving 0 t
  rw [one_mul, neg_one_mul, ang_add, ang_add, ← mul_add, ha, moving, p_zero, zero_add]
  rw [show Real.cos x = t*‖v‖/2 from Real.cos_arccos hm hp]
  push_cast
  linear_combination (t:ℂ) * hv

theorem eventually_sum (j : Fin 9) : ∀ᶠ t in 𝓝 (0:ℝ),
    ang (phi (j,true) t) + ang (phi (j,false) t) = moving j t := by
  by_cases hj : j = 0
  · subst j
    have hc : Continuous (fun t : ℝ ↦ t*‖v‖/2) := by fun_prop
    filter_upwards [hc.continuousAt (Ioo_mem_nhds (a := -1) (x := (0:ℝ)*‖v‖/2) (b := 1)
      (by norm_num) (by norm_num))] with t ht using sum_center ht.1.le ht.2.le
  · have hc : Continuous (fun t ↦ Complex.normSq (moving j t)) := by unfold moving; fun_prop
    have H : Complex.normSq (moving j 0) ∈ Ioo 0 4 := by simpa using And.intro (normSq_p_pos hj) (normSq_p_lt j)
    filter_upwards [hc.continuousAt (isOpen_Ioo.mem_nhds H)] with t ht
    rw [ang_sheetPhi hj true ht.1 ht.2, ang_sheetPhi hj false ht.1 ht.2, sheet_sum]

private theorem height_spoke (k : ℕ) : height (R^k) = Real.sqrt 3 / 2 := by
  rw [height, map_pow, normSq_R, one_pow]
  rw [show (1:ℝ)/1 - 1/4 = 3/4 by norm_num, Real.sqrt_div (by norm_num)]
  norm_num
private theorem height_Q (k : ℕ) : height (Q k) = Real.sqrt 11 / 2 := by
  rw [height, normSq_Q, show (1:ℝ)/(1/3) - 1/4 = 11/4 by norm_num, Real.sqrt_div (by norm_num)]
  norm_num

private theorem conj_R_eq : conj R = R^5 := by
  apply mul_right_cancel₀ (show R ≠ 0 from norm_ne_zero_iff.mp (by simp))
  rw [mul_comm (conj R), Complex.mul_conj, normSq_R, Complex.ofReal_one, ← pow_succ, R_pow_six]

theorem spoke_plus_zero (k : Fin 5) : ang (phi (spoke k, true) 0) = R^(k.val+1) := by
  rw [ang_sheetPhi_zero (show spoke k ≠ 0 by
    intro H; have hh := congrArg Fin.val H; change k.val + 1 = 0 at hh; omega), p_spoke,
    sheet, height_spoke, pow_succ]
  simp only [if_true, ← R_coords]

theorem spoke_minus_zero (k : Fin 5) : ang (phi (spoke k, false) 0) = R^(k.val+5) := by
  rw [ang_sheetPhi_zero (show spoke k ≠ 0 by
    intro H; have hh := congrArg Fin.val H; change k.val + 1 = 0 at hh; omega), p_spoke,
    sheet, height_spoke, pow_add, ← conj_R_eq]
  congr 1
  rw [R_coords]
  rfl

/-- The counterclockwise sheet of every small-triangle vertex ends at a hexagon ray. -/
theorem tip_plus_zero (k : Fin 3) : ang (phi (tip k, true) 0) = R^(2*k.val) := by
  rw [ang_sheetPhi_zero (show tip k ≠ 0 by
    intro H; have hh := congrArg Fin.val H; change k.val + 6 = 0 at hh; omega), p_tip,
    sheet, height_Q, Q]
  have he : (1-h) * (⟨1/2, Real.sqrt 11/2⟩ : ℂ) = 1 := by
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, h] <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 11 by norm_num)]
  calc (1 - h) * R^(2*k.val) * _ = ((1-h) * (⟨1/2, Real.sqrt 11/2⟩ : ℂ)) * R^(2*k.val) := by
          simp only [if_true]; ring
       _ = _ := by rw [he, one_mul]

/-! ## Rigidity of unit chords on parallel tracks

If the relative angle of two selected summands is constant, rotate one of the tracks
by this fixed angle. The circles centered at `0`, `n(t)`, `m(t)` then share a unit
point `u`. Eliminating `u` gives a polynomial identity in the real parameter: the
triangle has circumradius one (in a form that does *not* divide by its area).
The identity continues to large `t`, where the tracks must coincide. This argument
handles all derivative ties at the base point without case-by-case radical bounds.
-/

private def chordL (n m : ℂ) : ℂ := n*m*conj (n-m)
private def chordD (n m : ℂ) : ℂ := m*conj n - n*conj m

private theorem circle_dot {n u : ℂ} (hu : ‖u‖ = 1) (hn : ‖n-u‖ = 1) :
    n*conj n = n*conj u + u*conj n := by
  have unit {w : ℂ} (hw : ‖w‖ = 1) : w*conj w = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
  have hh := unit hn
  rw [map_sub] at hh
  linear_combination hh - unit hu

private theorem chord_identity {n m u : ℂ} (hu : ‖u‖ = 1) (hn : ‖n-u‖ = 1) (hm : ‖m-u‖ = 1) :
    Complex.normSq (chordL n m) = Complex.normSq (chordD n m) := by
  have e : chordL n m = chordD n m * u := by
    unfold chordL chordD
    rw [map_sub]
    linear_combination m * (circle_dot hu hn) - n * (circle_dot hu hm)
  rw [e, Complex.normSq_mul, Complex.normSq_eq_norm_sq u, hu, one_pow, mul_one]

private theorem eq_of_far_chord {n m : ℂ} (hn : 2 < ‖n‖) (hm : 0 < ‖m‖)
    (h : Complex.normSq (chordL n m) = Complex.normSq (chordD n m)) : n = m := by
  have he := (sq_eq_sq₀ (norm_nonneg (chordL n m)) (norm_nonneg (chordD n m))).1
    (by simpa only [Complex.sq_norm] using h)
  have hD : ‖chordD n m‖ ≤ 2*(‖m‖*‖n-m‖) := calc
    ‖chordD n m‖ = ‖m*conj (n-m) - (n-m)*conj m‖ := by unfold chordD; rw [map_sub]; congr 1; ring
    _ ≤ ‖m*conj (n-m)‖ + ‖(n-m)*conj m‖ := norm_sub_le ..
    _ = _ := by simp only [norm_mul, Complex.norm_conj]; ring
  by_contra hne
  have hp : 0 < ‖m‖ * ‖n-m‖ := mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hle : ‖n‖ * (‖m‖*‖n-m‖) ≤ 2*(‖m‖*‖n-m‖) := by
    simpa only [chordL, norm_mul, Complex.norm_conj, mul_assoc] using he.trans_le hD
  exact hn.not_ge ((mul_le_mul_iff_left₀ hp).mp hle)

@[fun_prop] private theorem analytic_conj (z : ℂ) : AnalyticAt ℝ (fun w : ℂ ↦ conj w) z :=
  Complex.conjCLE.analyticAt _

private theorem eventually_far (q w : ℂ) (hw : w ≠ 0) :
    ∀ᶠ t : ℝ in atTop, 2 < ‖q+(t:ℂ)*w‖ := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  filter_upwards [eventually_gt_atTop ((2+‖q‖)/‖w‖), eventually_ge_atTop (0:ℝ)] with t ht ht₀
  have hl : 2+‖q‖ < t*‖w‖ := (div_lt_iff₀ hw').mp ht
  have hh := norm_sub_le (q+(t:ℂ)*w) q
  simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀] at hh
  linarith

/-- A fixed relative rotation of two parallel straight tracks can yield a common
unit summand on a neighborhood of zero only for identical tracks and trivial rotation. -/
theorem rigid_common_sheet {a b w c : ℂ} (hw : w ≠ 0) (hc : ‖c‖ = 1)
    (H : ∀ᶠ t : ℝ in 𝓝 0, ∃ u : ℂ, ‖u‖ = 1 ∧ ‖a+(t:ℂ)*w-u‖ = 1 ∧
      ‖c*(b+(t:ℂ)*w)-u‖ = 1) : a = b ∧ c = 1 := by
  let n := fun t : ℝ ↦ a + (t:ℂ)*w
  let m := fun t : ℝ ↦ c*(b+(t:ℂ)*w)
  have HE : (fun t ↦ Complex.normSq (chordL (n t) (m t))) =
      fun t ↦ Complex.normSq (chordD (n t) (m t)) := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℝ) (z₀ := 0) ?_ ?_ ?_
    · intro t _; dsimp [n,m,chordL]; fun_prop
    · intro t _; dsimp [n,m,chordD]; fun_prop
    · filter_upwards [H] with t ht
      obtain ⟨u,hu,hn,hm⟩ := ht
      exact chord_identity hu hn hm
  have he : ∀ᶠ t : ℝ in atTop, n t = m t := by
    filter_upwards [eventually_far a w hw, eventually_far b w hw] with t ht ht'
    exact eq_of_far_chord ht (by dsimp [m]; rw [norm_mul, hc, one_mul]; linarith) (congrFun HE t)
  obtain ⟨T, hT⟩ := eventually_atTop.mp he
  have h₀ := hT T le_rfl
  have h₁ := hT (T+1) (by linarith)
  dsimp [n,m] at h₀ h₁
  push_cast at h₁
  have hcw : (c-1)*w = 0 := by linear_combination h₀ - h₁
  have hc' := sub_eq_zero.mp ((mul_eq_zero.mp hcw).resolve_right hw)
  exact ⟨by simpa [hc'] using h₀, hc'⟩

private theorem eventually_unit_other (a : PhaseIdx) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖moving a.1 t - ang (phi a t)‖ = 1 := by
  obtain ⟨j,b⟩ := a
  filter_upwards [eventually_sum j] with t ht
  rw [← ht]
  cases b <;> simp

theorem sheets_distinct_zero (j : Fin 9) : ang (phi (j,true) 0) ≠ ang (phi (j,false) 0) := by
  intro H
  have he := (eventually_sum j).self_of_nhds
  rw [H, ← two_mul, moving_zero] at he
  have hn : ‖p j‖ = 2 := by rw [← he, norm_mul, norm_ang]; norm_num
  have hl := normSq_p_lt j
  rw [Complex.normSq_eq_norm_sq, hn] at hl
  norm_num at hl

theorem phase_difference_not_constant {a b : PhaseIdx} (hab : a ≠ b) (d : ℝ) :
    ¬ ∀ᶠ t in 𝓝 (0:ℝ), phi a t = d + phi b t := by
  intro H
  have hv : v ≠ 0 := by intro he; have := congrArg Complex.re he; norm_num [v] at this
  have E := rigid_common_sheet (a := p a.1) (b := p b.1) hv (norm_ang d) (by
    filter_upwards [H, eventually_unit_other a, eventually_unit_other b] with t ht ha hb
    refine ⟨ang (phi a t), norm_ang _, ha, ?_⟩
    rw [ht, ang_add, ← mul_sub, norm_mul, norm_ang, one_mul]
    exact hb)
  have hp := p_injective E.1
  have hs : ang (phi a 0) = ang (phi b 0) := by rw [H.self_of_nhds, ang_add, E.2, one_mul]
  obtain ⟨i,s⟩ := a
  obtain ⟨j,t⟩ := b
  dsimp at hp
  subst j
  cases s <;> cases t
  · exact hab rfl
  · exact sheets_distinct_zero i hs.symm
  · exact sheets_distinct_zero i hs
  · exact hab rfl

/-- Even if the first derivatives tie at zero, their difference cannot vanish at
nonzero parameters sufficiently near zero. -/
theorem eventually_regular_difference {a b : PhaseIdx} (hab : a ≠ b) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), deriv (fun s ↦ phi a s - phi b s) t ≠ 0 := by
  let f := fun s ↦ phi a s - phi b s
  have hf : AnalyticAt ℝ f 0 := (analyticAt_phi_zero a).fun_sub (analyticAt_phi_zero b)
  rcases hf.deriv.eventually_eq_zero_or_eventually_ne_zero with H | H
  · exfalso
    obtain ⟨r,hr,hB⟩ := Metric.eventually_nhds_iff.mp (H.and hf.eventually_analyticAt)
    apply phase_difference_not_constant hab (f 0)
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
    apply sub_eq_iff_eq_add.mp
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero Metric.isPreconnected_ball
      (fun x hx ↦ (hB hx).2.differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hB hx).1) ht (Metric.mem_ball_self hr)
  · exact H

/-- A single radius works for *all* nine sums and all distinct pairs of the eighteen
real analytic phases. Analyticity and the sums extend across zero; separation is
asserted on the open right-hand interval. -/
theorem exists_radius : ∃ r : ℝ, 0 < r ∧
    (∀ a : PhaseIdx, AnalyticOnNhd ℝ (phi a) (Ioo (-r) r)) ∧
    (∀ j : Fin 9, ∀ t ∈ Ioo (-r) r, ang (phi (j,true) t) + ang (phi (j,false) t) = moving j t) ∧
    (∀ a b : PhaseIdx, a ≠ b → ∀ t ∈ Ioo 0 r, deriv (fun s ↦ phi a s - phi b s) t ≠ 0) := by
  have ha := eventually_all.mpr (fun a : PhaseIdx ↦ (analyticAt_phi_zero a).eventually_analyticAt)
  have hs := eventually_all.mpr eventually_sum
  obtain ⟨u,hu,hU⟩ := Metric.eventually_nhds_iff.mp (ha.and hs)
  have hd : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ a b : PhaseIdx, a ≠ b → deriv (fun s ↦ phi a s - phi b s) t ≠ 0 := by
    apply eventually_all.mpr; intro a; apply eventually_all.mpr; intro b
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ hn ↦ (hn hab).elim
    · filter_upwards [eventually_regular_difference hab] with t ht using fun _ ↦ ht
  have hd' := hd.filter_mono (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ hx ↦ hx.ne'))
  obtain ⟨w,hw,hW⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd'
  refine ⟨min u w, lt_min hu hw, ?_, ?_, ?_⟩
  · intro a t ht
    exact (hU (by rw [Real.dist_0_eq_abs, abs_lt]; exact ⟨(neg_le_neg (min_le_left _ _)).trans_lt ht.1,
      ht.2.trans_le (min_le_left ..)⟩)).1 a
  · intro j t ht
    exact (hU (by rw [Real.dist_0_eq_abs, abs_lt]; exact ⟨(neg_le_neg (min_le_left _ _)).trans_lt ht.1,
      ht.2.trans_le (min_le_left ..)⟩)).2 j
  · intro a b hab t ht
    exact hW ⟨ht.1, ht.2.trans_le (min_le_right ..)⟩ a b hab

/-- One uniform choice of sheet at all eight noncentral vertices. -/
theorem noncentral_plus_ray {j : Fin 9} (hj : j ≠ 0) :
    ∃ k : Fin 6, ang (phi (j,true) 0) = R ^ k.val := by
  rcases vertex_cases j with he | ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact (hj he).elim
  · exact ⟨⟨k.val+1, by omega⟩, spoke_plus_zero k⟩
  · exact ⟨⟨2*k.val, by omega⟩, tip_plus_zero k⟩

/-- Convert an exponential endpoint statement to the integer lattice of angular shifts.
The congruence class of the integer is retained, for masks with period `2π`. -/
theorem angle_of_ray {x : ℝ} {k : ℕ} (hx : ang x = R^k) :
    ∃ m : ℤ, x = (k:ℝ)*(Real.pi/3) + m*(2*Real.pi) := by
  change Complex.exp ((x:ℂ)*Complex.I) = Complex.exp (((Real.pi/3:ℝ):ℂ)*Complex.I)^k at hx
  rw [← Complex.exp_nat_mul] at hx
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hx
  refine ⟨m, ?_⟩
  have he := congrArg Complex.im hm
  simpa only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, Complex.intCast_re, Complex.intCast_im, Complex.I_im,
    Complex.I_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, mul_one, add_zero, zero_add,
    sub_zero] using he

@[fun_prop] theorem analyticAt_ang (x : ℝ) : AnalyticAt ℝ ang x := by
  have he : AnalyticAt ℝ Complex.exp ((x:ℂ)*Complex.I) := (analyticAt_cexp (z := (x:ℂ)*Complex.I)).restrictScalars
  exact he.comp (f := fun t : ℝ ↦ (t:ℂ)*Complex.I) (by fun_prop)

@[fun_prop] theorem measurable_phi (a : PhaseIdx) : Measurable (phi a) := by
  rcases a with ⟨j,b⟩
  unfold phi
  dsimp only
  by_cases hj : j = 0
  · simp only [hj, if_true]; fun_prop
  · simp only [hj, if_false]
    unfold sheetPhi sheet height moving
    cases b <;> simp only [if_true, Bool.false_eq_true, if_false, Complex.mk_eq_add_mul_I] <;> fun_prop

/-! ## Unit edges and the coloring obstruction -/

theorem R_pow_three : R^3 = -1 := by
  have he := Complex.exp_pi_mul_I
  change ang Real.pi = -1 at he
  rw [show Real.pi = Real.pi/3 + Real.pi/3 + Real.pi/3 by ring, ang_add, ang_add] at he
  change ang (Real.pi/3)^3 = -1
  linear_combination he

private theorem R_sq : R^2 = R - 1 := by
  rw [R_coords, pow_two]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im] <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

private theorem norm_of_normSq_one {z : ℂ} (hz : Complex.normSq z = 1) : ‖z‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  simpa only [Complex.sq_norm, one_pow] using hz

theorem edge_hub (k : Fin 5) : ‖p (spoke k) - p 0‖ = 1 := by simp

theorem edge_chain (k : Fin 4) : ‖p (spoke k.succ) - p (spoke k.castSucc)‖ = 1 := by
  rw [p_spoke, p_spoke, Fin.val_succ, Fin.val_castSucc, pow_succ]
  have he : R^k.val * R - R^k.val = R^k.val * (R-1) := by ring
  rw [he, ← R_sq]; simp

theorem edge_tip_spoke (k : Fin 3) : ‖p (spoke ⟨2*k.val, by omega⟩) - p (tip k)‖ = 1 := by
  rw [p_spoke, p_tip, Q]
  change ‖R^(2*k.val) - (1-h)*R^(2*k.val)‖ = 1
  rw [show R^(2*k.val) - (1-h)*R^(2*k.val) = h*R^(2*k.val) by ring]
  simp [norm_of_normSq_one normSq_h]

private theorem Q_next (k : ℕ) : ‖Q (k+1) - Q k‖ = 1 := by
  have hR : Complex.normSq (R^2-1) = 3 := by
    rw [R_sq, R_coords, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have he : Q (k+1) - Q k = ((1-h)*R^(2*k))*(R^2-1) := by
    simp only [Q, Nat.mul_add, mul_one, pow_add]; ring
  apply norm_of_normSq_one
  rw [he, map_mul, map_mul, map_pow, normSq_R, one_pow, normSq_one_sub_h, hR]; norm_num

/-- The three tips form a unit equilateral triangle. -/
theorem tip_triangle : ‖p (tip 1) - p (tip 0)‖ = 1 ∧ ‖p (tip 2) - p (tip 1)‖ = 1 ∧
    ‖p (tip 0) - p (tip 2)‖ = 1 := by
  refine ⟨Q_next 0, Q_next 1, ?_⟩
  have h₃ : Q 3 = Q 0 := by norm_num [Q, R_pow_six]
  change ‖Q 0 - Q 2‖ = 1
  rw [← h₃]
  exact Q_next 2

/-- The hub forces the five spoke colors to alternate. Therefore the same color is
forbidden at all three tips, which nevertheless must form a rainbow triangle. -/
theorem not_three_colorable (c : Fin 9 → Fin 3) :
    ¬ ∀ i j, ‖p i - p j‖ = 1 → c i ≠ c j := by
  intro H
  let S := fun k ↦ c (spoke k)
  let T := fun k ↦ c (tip k)
  have hub (k : Fin 5) : S k ≠ c 0 := H _ _ (edge_hub k)
  have alt (k : Fin 4) : S k.succ ≠ S k.castSucc := H _ _ (edge_chain k)
  have h10 : S 1 ≠ S 0 := alt 0
  have h21 : S 2 ≠ S 1 := alt 1
  have h32 : S 3 ≠ S 2 := alt 2
  have h43 : S 4 ≠ S 3 := alt 3
  have same {a b x y : Fin 3} (hab : a ≠ b) (hx : x ≠ a) (hx' : x ≠ b) (hy : y ≠ a) (hy' : y ≠ b) :
      x = y := by omega
  have h02 := same (hub 1) h10.symm (hub 0) h21 (hub 2)
  have h24 := same (hub 3) h32.symm (hub 2) h43 (hub 4)
  have h₀ : S 0 ≠ T 0 := H _ _ (edge_tip_spoke 0)
  have h₁ : S 2 ≠ T 1 := H _ _ (edge_tip_spoke 1)
  have h₂ : S 4 ≠ T 2 := H _ _ (edge_tip_spoke 2)
  have ht₁ : T 1 ≠ T 0 := H _ _ tip_triangle.1
  have ht₂ : T 2 ≠ T 1 := H _ _ tip_triangle.2.1
  have ht₃ : T 0 ≠ T 2 := H _ _ tip_triangle.2.2
  exact ht₃ (same (h02 ▸ h₁.symm : T 1 ≠ S 0) ht₁.symm h₀.symm ht₂
    (by rw [h02,h24]; exact h₂.symm))

/-- The position map; the first coordinate is a common rotation, the second a
common translation parameter before rotation. -/
def pose (j : Fin 9) (q : ℝ × ℝ) : ℂ := ang q.1 * moving j q.2

theorem pose_sum_of_sum (j : Fin 9) (q : ℝ × ℝ)
    (H : ang (phi (j,true) q.2) + ang (phi (j,false) q.2) = moving j q.2) :
    ang (q.1 + phi (j,true) q.2) + ang (q.1 + phi (j,false) q.2) = pose j q := by
  rw [ang_add, ang_add, ← mul_add, H, pose]

theorem dist_pose (i j : Fin 9) (q : ℝ × ℝ) : dist (pose i q) (pose j q) = ‖p i - p j‖ := by
  simp only [dist_eq_norm, pose, ← mul_sub, moving, add_sub_add_right_eq_sub, norm_mul, norm_ang, one_mul]

theorem monochromatic_pose_edge (q : ℝ × ℝ) (c : Fin 9 → Fin 3) :
    ∃ i j, dist (pose i q) (pose j q) = 1 ∧ c i = c j := by
  by_contra! hno
  exact not_three_colorable c (by simpa only [dist_pose] using hno)

end HNMask9Geometry
