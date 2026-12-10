import Submission.SheetSecants

/-! # A residual-factor obstruction at the initial value of a normalized sheet

Suppose `Qₜ(x,y)` converges coefficientwise in a fixed bidegree box to a polynomial
`(y-s)^j R(x,y)`. If a sheet `Tₜ` of `Qₜ` is holomorphic on a fixed neighborhood of
`ξ`, and `Tₜ(xₜ) → s` at `xₜ → ξ`, then its scaled slope `Tₜ(xₜ) + xₜ Tₜ'(xₜ)` can
converge to a value different from `s` only at a zero of `R(ξ,s)`. -/

namespace Erdos104.ShellResidual

open Filter Polynomial Finset Metric Set
open scoped Topology

/-- A bidegree bound in `x` and `y`. Using strict bounds avoids successor coercions. -/
def InBox (p : ℂ[X][X]) (a b : ℕ) : Prop := p.natDegree < b ∧ ∀ j, (p.coeff j).natDegree < a

lemma box_expansion {p : ℂ[X][X]} {a b : ℕ} (hp : InBox p a b) (x y : ℂ) :
    p.evalEval x y = ∑ j ∈ range b, ∑ i ∈ range a, (p.coeff j).coeff i * x^i * y^j := by
  rw [← eval₂_evalRingHom,eval₂_eq_sum_range' _ hp.1 y]
  apply sum_congr rfl
  intro j hj
  simp only [coe_evalRingHom, eval_eq_sum_range' (hp.2 j), sum_mul]

lemma evalEval_continuous (p : ℂ[X][X]) : Continuous (fun v : ℂ × ℂ => p.evalEval v.1 v.2) := by
  have h (x y : ℂ) : p.evalEval x y = ∑ j ∈ range (p.natDegree+1), (p.coeff j).eval x * y^j := by
    rw [← eval₂_evalRingHom,eval₂_eq_sum_range]; rfl
  simp_rw [h]
  fun_prop

/-- Coefficient convergence in a common bidegree box controls all values on an
entire bounded product. The finite degrees and the polynomials need not be monic. -/
theorem uniform_eval {ι : Type*} {L : Filter ι} {P : ι → ℂ[X][X]} {p : ℂ[X][X]}
    {a b : ℕ} (hB : ∀ᶠ t in L, InBox (P t) a b) (hp : InBox p a b)
    (hc : ∀ j < b, ∀ i < a, Tendsto (fun t => ((P t).coeff j).coeff i) L (𝓝 ((p.coeff j).coeff i)))
    (D E : ℝ) : TendstoUniformlyOn
      (fun t (v : ℂ × ℂ) => (P t).evalEval v.1 v.2) (fun v => p.evalEval v.1 v.2) L
      ((closedBall 0 D) ×ˢ (closedBall 0 E)) := by
  let H := fun t => ∑ j ∈ range b, ∑ i ∈ range a,
    ‖(p.coeff j).coeff i - ((P t).coeff j).coeff i‖ * D^i * E^j
  have sum0 (S : Finset ℕ) {F : ℕ → ι → ℝ} (hf : ∀ i ∈ S, Tendsto (F i) L (𝓝 0)) :
      Tendsto (fun t => ∑ i ∈ S, F i t) L (𝓝 0) := by simpa using tendsto_finsetSum S hf
  have h0 : Tendsto H L (𝓝 0) := by
    dsimp [H]
    apply sum0
    intro j hj
    apply sum0
    intro i hi
    have h := ((tendsto_const_nhds (x := (p.coeff j).coeff i)).sub
      (hc j (mem_range.mp hj) i (mem_range.mp hi))).norm
    simpa using (h.mul_const (D^i)).mul_const (E^j)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hB,h0.eventually_lt_const hε] with t hbt hH v hv
  apply lt_of_le_of_lt _ hH
  have hD : ‖v.1‖ ≤ D := mem_closedBall_zero_iff.mp hv.1
  have hE : ‖v.2‖ ≤ E := mem_closedBall_zero_iff.mp hv.2
  rw [dist_eq_norm_sub,box_expansion hp,box_expansion hbt]
  simp only [← sum_sub_distrib,← sub_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun j _ => ?_))
  refine (norm_sum_le _ _).trans (sum_le_sum (fun i _ => ?_))
  have : 0 ≤ D := (norm_nonneg v.1).trans hD
  rw [norm_mul,norm_mul,norm_pow,norm_pow]; gcongr

/-- Once every fixed-width tube on one fixed ball contains the graph eventually,
the scaled slope at a label tending to its center has the same limit. -/
theorem slope_of_tubes {ι : Type*} {L : Filter ι} {g : ι → ℂ → ℂ}
    {x : ι → ℂ} {ξ s : ℂ} {r : ℝ} (hr : 0 < r) (hx : Tendsto x L (𝓝 ξ))
    (hd : ∀ᶠ t in L, DifferentiableOn ℂ (g t) (ball ξ r))
    (htube : ∀ e > 0, ∀ᶠ t in L, ∀ z ∈ ball ξ r, ‖g t z - s‖ ≤ e) :
    Tendsto (fun t => g t (x t) + x t * deriv (g t) (x t)) L (𝓝 s) := by
  let C := 1 + (‖ξ‖+r) * (2/(r-r/2))
  have hden₀ : 0 < r-r/2 := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε/(2*C)
  have he : 0 < e := div_pos hε (by positivity)
  filter_upwards [hd,htube e he,Metric.tendsto_nhds.mp hx (r/2) (by positivity)] with t hdt hb hxt
  rw [dist_eq_norm_sub]
  have hnorm : ‖x t‖ ≤ ‖ξ‖ + r := by
    rw [dist_eq_norm_sub] at hxt
    linarith [norm_le_norm_sub_add (x t) ξ]
  have hden : 0 < r-r/2 := by linarith
  calc ‖g t (x t) + x t * deriv (g t) (x t) - s‖
      ≤ e + ‖x t‖ * (2*e/(r-r/2)) := SheetSecants.tube_slope_bound (by linarith) hxt.le hdt hb
    _ ≤ e + (‖ξ‖+r)*(2*e/(r-r/2)) := by gcongr
    _ = e*C := by dsimp [C]; ring
    _ = ε/2 := by dsimp [e]; field_simp
    _ < ε := by linarith

/-- The residual factor must vanish at the normalized input if the witness has
scaled slope different from the visible first slope. In particular the bound on
exceptional input values uses `R(-,s)`, **not** the reduction polynomial itself,
which can vanish identically on the whole line `y=s`. -/
theorem residual_zero {ι : Type*} {L : Filter ι} [NeBot L]
    {P : ι → ℂ[X][X]} {p R : ℂ[X][X]} {a b j : ℕ} {ξ s m : ℂ} {r₀ : ℝ}
    {g : ι → ℂ → ℂ} {x : ι → ℂ}
    (hr₀ : 0 < r₀) (hp : InBox p a b) (hP : ∀ᶠ t in L, InBox (P t) a b)
    (hc : ∀ k < b, ∀ i < a, Tendsto (fun t => ((P t).coeff k).coeff i) L (𝓝 ((p.coeff k).coeff i)))
    (hf : p = (X - CC s)^j * R)
    (hd : ∀ᶠ t in L, DifferentiableOn ℂ (g t) (ball ξ r₀))
    (hroot : ∀ᶠ t in L, ∀ z ∈ ball ξ r₀, (P t).evalEval z (g t z) = 0)
    (hx : Tendsto x L (𝓝 ξ)) (hy : Tendsto (fun t => g t (x t)) L (𝓝 s))
    (hm : Tendsto (fun t => g t (x t) + x t * deriv (g t) (x t)) L (𝓝 m))
    (hms : m ≠ s) : R.evalEval ξ s = 0 := by
  by_contra hn
  let q := ‖R.evalEval ξ s‖/2
  have hpos : 0 < ‖R.evalEval ξ s‖ := norm_pos_iff.mpr hn
  have hq : 0 < q := by dsimp [q]; positivity
  have hN : ∀ᶠ (w : ℂ × ℂ) in 𝓝 (ξ,s), q < ‖R.evalEval w.1 w.2‖ :=
    ((evalEval_continuous R).norm.tendsto (ξ,s)).eventually_const_lt (by dsimp [q]; linarith)
  obtain ⟨u,hu,hN⟩ := Metric.eventually_nhds_iff.mp hN
  let r := min r₀ (u/2)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hle : r ≤ r₀ := min_le_left ..
  have hur : r < u := (min_le_right ..).trans_lt (by linarith)
  suffices H : ∀ e > 0, ∀ᶠ t in L, ∀ z ∈ ball ξ r, ‖g t z - s‖ ≤ e by
    exact hms (tendsto_nhds_unique hm (slope_of_tubes hr hx (hd.mono fun _ H =>
      H.mono (ball_subset_ball hle)) H))
  intro e he
  let d := min e (u/2)
  have hd0 : 0 < d := lt_min he (by positivity)
  have hd1 : d < u := (min_le_right ..).trans_lt (by linarith)
  have hp0 : 0 < q*d^j := by positivity
  have heval := Metric.tendstoUniformlyOn_iff.mp (uniform_eval hP hp hc (‖ξ‖+r) (‖s‖+d)) _ hp0
  filter_upwards [heval,hd,hroot,Metric.tendsto_nhds.mp hx _ hr,Metric.tendsto_nhds.mp hy _ hd0]
    with t hev hdt hrt hxt hyt
  have hsub := ball_subset_ball (x := ξ) hle
  have hh : ∀ z ∈ ball ξ r, ‖g t z - s‖ < d := by
    apply SheetSecants.tube_trap (convex_ball ξ r).isPreconnected (hdt.mono hsub).continuousOn
      ⟨x t,mem_ball.mpr hxt, by simpa [dist_eq_norm_sub] using hyt⟩
    intro z hz hbad
    have hxy : dist (z,g t z) (ξ,s) < u := by
      rw [Prod.dist_eq,max_lt_iff]
      exact ⟨(mem_ball.mp hz).trans hur, by simpa [dist_eq_norm_sub,hbad] using hd1⟩
    have heq : q < ‖R.evalEval z (g t z)‖ := hN hxy
    have hpair : (z,g t z) ∈ ((closedBall 0 (‖ξ‖+r)) ×ˢ (closedBall 0 (‖s‖+d))) := by
      have hz₁ : ‖z - ξ‖ < r := by simpa [dist_eq_norm_sub] using mem_ball.mp hz
      constructor <;> apply mem_closedBall_zero_iff.mpr
      · linarith [norm_le_norm_sub_add z ξ]
      · linarith [norm_le_norm_sub_add (g t z) s]
    have H := hev _ hpair
    dsimp only at H
    rw [hrt z (hsub hz),dist_zero_right,hf,evalEval_mul,evalEval_pow,evalEval_sub,
      evalEval_X,evalEval_CC,norm_mul,norm_pow,hbad] at H
    exact (not_lt_of_ge (by nlinarith [mul_le_mul_of_nonneg_left heq.le (pow_nonneg hd0.le j)])) H
  intro z hz
  exact (hh z hz).le.trans (min_le_left ..)

end Erdos104.ShellResidual
