import FormalConjecturesUtil

/-! Support separation of finite point clouds given second-order product coordinates. -/

namespace TokenPhysicalRat

open Complex Filter Topology

/-- The local second-order product chart, with a real parameter along `I * n`. -/
noncomputable def chart (n : ℂ) (e t : ℝ) (r : ℂ) : ℂ :=
  1 + (e : ℂ) * I * n * (t : ℂ) + (e : ℂ) ^ 2 * r

/-- Multiplication by this complex number followed by real part gives the tilted support. -/
noncomputable def tilt (b n : ℂ) (e x : ℝ) : ℂ :=
  (1 - I * (e : ℂ) * (x : ℂ)) / (b * n)

/-- Exact difference between two sites at the same base. -/
theorem micro_identity {b n : ℂ} (hb : b ≠ 0) (hn : n ≠ 0) (e x ti tj : ℝ)
    (ri rj : ℂ) :
    (tilt b n e x * (b * chart n e tj rj - b * chart n e ti ri)).re =
      e ^ 2 * ((rj / n - ri / n).re + x * (tj - ti) +
        e * x * (rj / n - ri / n).im) := by
  have hid : tilt b n e x * (b * chart n e tj rj - b * chart n e ti ri) =
      I * (e : ℂ) * ((tj : ℂ) - ti) + (e : ℂ) ^ 2 *
      ((rj / n - ri / n) + (x : ℂ) * ((tj : ℂ) - ti) -
        I * (e : ℂ) * (x : ℂ) * (rj / n - ri / n)) := by
    unfold tilt chart
    field_simp
    ring_nf
    simp [I_sq]
    ring
  rw [hid]
  generalize rj / n - ri / n = q
  simp [Complex.mul_re, Complex.mul_im, sq, Complex.sub_re, Complex.sub_im]

/-- A normalized second-order chart converges to the unit complex number. -/
theorem tendsto_chart {α : Type*} {f : Filter α} {e t : α → ℝ} {r : α → ℂ}
    {x : ℝ} {R : ℂ} (n : ℂ) (he : Tendsto e f (𝓝 0))
    (ht : Tendsto t f (𝓝 x)) (hr : Tendsto r f (𝓝 R)) :
    Tendsto (fun a => chart n (e a) (t a) (r a)) f (𝓝 1) := by
  have h : Continuous (fun z : ℝ × ℝ × ℂ => chart n z.1 z.2.1 z.2.2) := by
    unfold chart; fun_prop
  simpa [Function.comp_def, chart] using h.continuousAt.tendsto.comp
    (he.prodMk_nhds (ht.prodMk_nhds hr))

/-- The tilted support converges to the macro support. -/
theorem tendsto_tilt {α : Type*} {f : Filter α} {e : α → ℝ} (b n : ℂ) (x : ℝ)
    (he : Tendsto e f (𝓝 0)) :
    Tendsto (fun a => tilt b n (e a) x) f (𝓝 (1 / (b*n))) := by
  have h : Continuous (fun z : ℝ => tilt b n z x) := by unfold tilt; fun_prop
  simpa [Function.comp_def, tilt] using h.continuousAt.tendsto.comp he

/-- Sign transfer within one base, requiring no rate of convergence for the real first order
coordinate. The chosen support is tilted by the *limiting* coordinate `x`. -/
theorem micro_negative {α : Type*} {f : Filter α} {e ti tj : α → ℝ} {ri rj : α → ℂ}
    {x y : ℝ} {Ri Rj b n : ℂ} (hb : b ≠ 0) (hn : n ≠ 0)
    (he : Tendsto e f (𝓝 0)) (he' : ∀ᶠ a in f, e a ≠ 0)
    (hti : Tendsto ti f (𝓝 x)) (htj : Tendsto tj f (𝓝 y))
    (hri : Tendsto ri f (𝓝 Ri)) (hrj : Tendsto rj f (𝓝 Rj))
    (hlt : (Rj / n - Ri / n).re + x * (y - x) < 0) :
    ∀ᶠ a in f, (tilt b n (e a) x *
      (b * chart n (e a) (tj a) (rj a) - b * chart n (e a) (ti a) (ri a))).re < 0 := by
  have hd := (hrj.div_const n).sub (hri.div_const n)
  have hl := ((Complex.continuous_re.continuousAt.tendsto.comp hd).add
    ((tendsto_const_nhds (x := x)).mul (htj.sub hti))).add
    ((he.mul (tendsto_const_nhds (x := x))).mul (Complex.continuous_im.continuousAt.tendsto.comp hd))
  have hlt' : (Rj / n - Ri / n).re + x * (y - x) + (0 : ℝ) * x *
    (Rj / n - Ri / n).im < 0 := by simpa using hlt
  filter_upwards [he',hl.eventually_lt_const hlt'] with a ha hneg
  rw [micro_identity hb hn]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha) hneg

/-- Uniform exposure for finite families of normalized second-order charts, over any filter. -/
theorem eventually_axes_filter {α ι : Type*} [Finite ι] {f : Filter α}
    {e : α → ℝ} {n : ℂ} {B : ι → ℂ} {P : α → ι → ℂ}
    {t : α → ι → ℝ} {r : α → ι → ℂ} {T H : ι → ℝ} {R : ι → ℂ}
    (he : Tendsto e f (𝓝 0)) (he' : ∀ᶠ a in f, e a ≠ 0)
    (hn : n ≠ 0) (hb : ∀ i, B i ≠ 0)
    (ht : ∀ i, Tendsto (fun a => t a i) f (𝓝 (T i)))
    (hr : ∀ i, Tendsto (fun a => r a i) f (𝓝 (R i)))
    (hR : ∀ i, (R i / n).re = (H i - (T i)^2) / 2)
    (cross : ∀ i j, B j ≠ B i → ((B j / B i - 1) / n).re < 0)
    (same : ∀ i j, i ≠ j → B j = B i → H j - H i < (T j - T i)^2)
    (hchart : ∀ i, ∀ᶠ a in f, P a i = B i * chart n (e a) (t a i) (r a i)) :
    ∀ᶠ a in f, ∃ u v : ι → ℝ, ∀ i j, i ≠ j →
      u i * (P a j).re + v i * (P a j).im < u i * (P a i).re + v i * (P a i).im := by
  have hP (i : ι) : Tendsto (fun a => P a i) f (𝓝 (B i)) := by
    apply (tendsto_congr' (hchart i)).mpr
    simpa only [mul_one] using (tendsto_const_nhds (x := B i)).mul
      (tendsto_chart n he (ht i) (hr i))
  have allpair : ∀ᶠ a in f, ∀ i j, i ≠ j →
      (tilt (B i) n (e a) (T i) * (P a j - P a i)).re < 0 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact .of_forall (fun a h => (h hij).elim)
    by_cases hbase : B j = B i
    · have hlt : (R j / n - R i / n).re + T i * (T j - T i) < 0 := by
        rw [Complex.sub_re, hR j, hR i]
        nlinarith [same i j hij hbase]
      have h := micro_negative (hb i) hn he he' (ht i) (ht j) (hr i) (hr j) hlt
      filter_upwards [hchart i, hchart j, h] with a ai aj ah _
      simpa only [ai, aj, hbase] using ah
    · have hlim := Complex.continuous_re.continuousAt.tendsto.comp
        ((tendsto_tilt (B i) n (T i) he).mul ((hP j).sub (hP i)))
      have heq : 1 / (B i * n) * (B j - B i) = (B j / B i - 1) / n := by
        field_simp [hb i, hn]
      have neg : (1 / (B i * n) * (B j - B i)).re < 0 := by
        rw [heq]; exact cross i j hbase
      filter_upwards [hlim.eventually_lt_const neg] with a ha _
      exact ha
  filter_upwards [allpair] with a ha
  refine ⟨fun i => (tilt (B i) n (e a) (T i)).re, fun i => -(tilt (B i) n (e a) (T i)).im,
    ?_⟩
  intro i j hij
  have h := ha i j hij
  rw [mul_sub, Complex.sub_re, Complex.mul_re, Complex.mul_re] at h
  linarith

/-- Specialization for perturbation by a small positive real parameter. -/
theorem eventually_axes {ι : Type*} [Finite ι]
    {n : ℂ} {B : ι → ℂ} {P : ℝ → ι → ℂ}
    {t : ℝ → ι → ℝ} {r : ℝ → ι → ℂ} {T H : ι → ℝ} {R : ι → ℂ}
    (hn : n ≠ 0) (hb : ∀ i, B i ≠ 0)
    (ht : ∀ i, Tendsto (fun e => t e i) (𝓝[>] 0) (𝓝 (T i)))
    (hr : ∀ i, Tendsto (fun e => r e i) (𝓝[>] 0) (𝓝 (R i)))
    (hR : ∀ i, (R i / n).re = (H i - (T i)^2) / 2)
    (cross : ∀ i j, B j ≠ B i → ((B j / B i - 1) / n).re < 0)
    (same : ∀ i j, i ≠ j → B j = B i → H j - H i < (T j - T i)^2)
    (hchart : ∀ i, ∀ᶠ e in 𝓝[>] 0, P e i = B i * chart n e (t e i) (r e i)) :
    ∀ᶠ e in 𝓝[>] 0, ∃ u v : ι → ℝ, ∀ i j, i ≠ j →
      u i * (P e j).re + v i * (P e j).im < u i * (P e i).re + v i * (P e i).im := by
  apply eventually_axes_filter (e := id) (tendsto_id.mono_left nhdsWithin_le_nhds) _ hn hb ht hr hR
    cross same hchart
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with e h
  exact ne_of_gt h

/-- Convert a geometric macro support at `b` to the normalized ratio comparison. -/
theorem cross_of_support {b c n : ℂ} (hb : b ≠ 0) (hn : n ≠ 0)
    (h : ((star (n * b)) * (c - b)).re < 0) : ((c / b - 1) / n).re < 0 := by
  have eq : (c / b - 1) / n = (c - b) / (n * b) := by field_simp
  rw [eq, Complex.div_re, ← add_div]
  apply div_neg_of_neg_of_pos _ (Complex.normSq_pos.mpr (mul_ne_zero hn hb))
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at h ⊢
  nlinarith

end TokenPhysicalRat
