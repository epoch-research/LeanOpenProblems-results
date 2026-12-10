import FormalConjecturesUtil

/-! # Complex secants on a zero-free algebraic sheet

A local estimate for interpolating implicit differential equations. On an unramified
sheet write `g` for the dependent variable as a holomorphic function of its horizontal
coordinate. If `g'` has no zeros, an upper bound on the real logarithm of
`‖g'(z)/g'(0)‖` suffices for a *relative* bound on every secant on a much smaller
disc. In particular the estimate needs no lower bound on the separation of its two
endpoints. We also record the elementary regular-tube derivative estimate.
-/

namespace Erdos104.SheetSecants

open Complex Metric Set Filter
open scoped Topology

/-- Normalize an analytic logarithm by choosing value zero at the center. The estimate
below applies this to the derivative on an individual unramified sheet. -/
theorem exists_normalized_log {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hn : ∀ z ∈ ball 0 R, f z ≠ 0) :
    ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (ball 0 R) ∧ l 0 = 0 ∧
      ∀ z ∈ ball 0 R, exp (l z) = f z / f 0 := by
  have hd : DifferentiableOn ℂ (logDeriv f) (ball 0 R) :=
    (hf.deriv isOpen_ball).div hf hn
  obtain ⟨l, hl₀, hl⟩ := hd.isExactOn_ball.with_val_at 0 0
  have hld : DifferentiableOn ℂ l (ball 0 R) :=
    fun z hz => (hl z hz).differentiableAt.differentiableWithinAt
  have hex : DifferentiableOn ℂ (fun z => exp (l z)) (ball 0 R) := hld.cexp
  have heq : EqOn (logDeriv f) (logDeriv (fun z => exp (l z))) (ball 0 R) := by
    intro z hz
    rw [logDeriv_apply (f := fun z => exp (l z)), (hl z hz).cexp.deriv]
    field_simp
  obtain ⟨c, _, hc⟩ := (logDeriv_eqOn_iff hf hex isOpen_ball
    (convex_ball (0:ℂ) R).isPreconnected (fun z _ => exp_ne_zero _) hn).1 heq
  have hc₀ : f 0 = c := by simpa [hl₀] using hc (mem_ball_self hR : (0:ℂ) ∈ _)
  refine ⟨l,hld,hl₀,fun z hz => ?_⟩
  apply (eq_div_iff (hn 0 (mem_ball_self hR))).2
  simpa [Pi.smul_apply, smul_eq_mul, ← hc₀, mul_comm] using (hc hz).symm

/-- Logarithmic control on a disc makes a zero-free function nearly constant,
*multiplicatively*, throughout a smaller disc. -/
theorem relative_value_bound {f : ℂ → ℂ} {R r M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hr : 2*r ≤ R) (hs : 4*M*r ≤ R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hn : ∀ z ∈ ball 0 R, f z ≠ 0)
    (hb : ∀ z ∈ ball 0 R, Real.log ‖f z / f 0‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ r) : ‖f z / f 0 - 1‖ ≤ 8*M*r/R := by
  obtain ⟨l,hd,h₀,hl⟩ := exists_normalized_log hR hf hn
  have hz' : z ∈ ball 0 R := mem_ball_zero_iff.mpr (by linarith)
  have hmaps : MapsTo l (ball 0 R) {w | w.re ≤ M} := by
    intro w hw
    simpa [← hl w hw, Complex.norm_exp] using hb w hw
  have hlog := borelCaratheodory_zero hM hd hmaps hR hz' h₀
  have h₁ : ‖l z‖ ≤ 4*M*r/R := hlog.trans (by
    rw [div_le_div_iff₀ (by linarith) hR]
    have hmul := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2*M*R by positivity)
    have hhalf := mul_le_mul_of_nonneg_left (show R ≤ 2*(R-‖z‖) by linarith)
      (show 0 ≤ 2*M*r by have := (norm_nonneg z).trans hz; positivity)
    linarith only [hmul, hhalf])
  rw [← hl z hz']
  exact (Complex.norm_exp_sub_one_le (h₁.trans ((div_le_one hR).2 hs))).trans (by
    calc 2 * ‖l z‖ ≤ 2 * (4*M*r/R) := by gcongr
         _ = _ := by ring)

/-- For any two points of the small disc, even if extremely close to each other,
their secant normalized by the central derivative is `1 + O(M r / R)`. -/
theorem relative_secant_bound {g : ℂ → ℂ} {R r M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hr : 2*r ≤ R) (hs : 4*M*r ≤ R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hn : ∀ z ∈ ball 0 R, deriv g z ≠ 0)
    (hb : ∀ z ∈ ball 0 R, Real.log ‖deriv g z / deriv g 0‖ ≤ M)
    {u v : ℂ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (hne : u ≠ v) :
    ‖(g u - g v) / (u-v) / deriv g 0 - 1‖ ≤ 8*M*r/R := by
  let F := fun z : ℂ => g z / deriv g 0 - z
  have hF : ∀ z ∈ closedBall 0 r, HasDerivAt F (deriv g z / deriv g 0 - 1) z := by
    intro z hz
    have hz' : z ∈ ball 0 R := mem_ball_zero_iff.mpr (by
      have := mem_closedBall_zero_iff.mp hz; linarith)
    exact ((hg.differentiableAt (isOpen_ball.mem_nhds hz')).hasDerivAt.div_const _).sub
      (hasDerivAt_id' z)
  have hmv := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hF z hz).hasDerivWithinAt)
    (fun z hz => relative_value_bound hR hM hr hs (hg.deriv isOpen_ball) hn hb
      (mem_closedBall_zero_iff.mp hz))
    (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  have hdn : u-v ≠ 0 := sub_ne_zero.mpr hne
  have hh : (g u - g v) / (u-v) / deriv g 0 - 1 = (F u - F v) / (u-v) := by
    dsimp [F]
    field_simp [hdn,hn 0 (mem_ball_self hR)]; ring
  rwa [hh,norm_div,div_le_iff₀ (norm_pos_iff.mpr hdn)]

/-- Uniform as the analytic sheet varies: shrinking at any rate `r_t` such that
`M_t r_t → 0` suffices. This is the form used near a complex uniformizer. -/
theorem tendsto_secant_relative {ι : Type*} {L : Filter ι} {g : ι → ℂ → ℂ}
    {R : ℝ} {M r : ι → ℝ} {u v : ι → ℂ} (hR : 0 < R) (hM : ∀ᶠ t in L, 0 < M t)
    (hr : Tendsto r L (𝓝 0)) (hMr : Tendsto (fun t => M t * r t) L (𝓝 0))
    (hg : ∀ᶠ t in L, DifferentiableOn ℂ (g t) (ball 0 R))
    (hn : ∀ᶠ t in L, ∀ z ∈ ball 0 R, deriv (g t) z ≠ 0)
    (hb : ∀ᶠ t in L, ∀ z ∈ ball 0 R, Real.log ‖deriv (g t) z / deriv (g t) 0‖ ≤ M t)
    (huv : ∀ᶠ t in L, ‖u t‖ ≤ r t ∧ ‖v t‖ ≤ r t ∧ u t ≠ v t) :
    Tendsto (fun t => (g t (u t) - g t (v t)) / (u t - v t) / deriv (g t) (v t)) L (𝓝 1) := by
  have Hsmall : ∀ᶠ t in L, 2*r t ≤ R ∧ 4*M t*r t ≤ R := by
    filter_upwards [hr.eventually_lt_const (show 0 < R/2 by positivity),
      hMr.eventually_lt_const (show 0 < R/4 by positivity)] with t h₁ h₂
    constructor <;> dsimp at * <;> linarith
  have Hzero : Tendsto (fun t => 8*M t*r t/R) L (𝓝 0) := by
    simpa [mul_assoc] using (hMr.const_mul 8).div_const R
  have Hval : Tendsto (fun t => deriv (g t) (v t) / deriv (g t) 0) L (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ Hzero
    filter_upwards [hM,Hsmall,hg,hn,hb,huv] with t hm hs hd hnn hB hp
    exact relative_value_bound hR hm hs.1 hs.2 (hd.deriv isOpen_ball) hnn hB hp.2.1
  have Hsec : Tendsto (fun t => (g t (u t) - g t (v t)) / (u t - v t) / deriv (g t) 0)
      L (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ Hzero
    filter_upwards [hM,Hsmall,hg,hn,hb,huv] with t hm hs hd hnn hB hp
    exact relative_secant_bound hR hm hs.1 hs.2 hd hnn hB hp.1 hp.2.1 hp.2.2
  have H := (Hsec.div Hval one_ne_zero)
  rw [div_self one_ne_zero] at H
  apply H.congr'
  filter_upwards [hn] with t hnn
  dsimp
  rw [div_div_div_cancel_right₀ (hnn 0 (mem_ball_self hR))]

/-- A sheet entering the interior of a tube and avoiding its full boundary stays
inside. For an algebraic specialization, a uniform error bound and a nonvanishing
residual factor provide the boundary avoidance in `hgap`. -/
theorem tube_trap {α : Type*} [TopologicalSpace α] {U : Set α} {T : α → ℂ} {s : ℂ} {e : ℝ}
    (hc : IsPreconnected U) (hT : ContinuousOn T U)
    (h0 : ∃ z ∈ U, ‖T z - s‖ < e) (hgap : ∀ z ∈ U, ‖T z - s‖ ≠ e) :
    ∀ z ∈ U, ‖T z - s‖ < e := by
  obtain ⟨a,ha,he⟩ := h0
  intro b hb
  by_contra! hbig
  have hd : ContinuousOn (fun x => ‖T x - s‖) U := (hT.sub continuousOn_const).norm
  obtain ⟨c,hc,heq⟩ := hc.intermediate_value ha hb hd (show e ∈ Icc _ _ from ⟨he.le,hbig⟩)
  exact hgap c hc heq

/-- If a graph `T` lies within an `e`-tube about a constant on a disk, its
contribution to the scaled slope `T + z * deriv T z` is uniformly small on every
interior subdisk. -/
theorem tube_slope_bound {T : ℂ → ℂ} {ξ s z : ℂ} {R r e : ℝ}
    (hr : r < R) (hz : dist z ξ ≤ r) (hd : DifferentiableOn ℂ T (ball ξ R))
    (hsmall : ∀ x ∈ ball ξ R, ‖T x - s‖ ≤ e) :
    ‖T z + z * deriv T z - s‖ ≤ e + ‖z‖ * (2*e/(R-r)) := by
  have hinc : ball z (R-r) ⊆ ball ξ R := ball_subset_ball' (by linarith)
  have hz' : z ∈ ball ξ R := mem_ball.mpr (hz.trans_lt hr)
  have hm : MapsTo T (ball z (R-r)) (closedBall (T z) (2*e)) := by
    intro w hw
    apply mem_closedBall.mpr
    calc dist (T w) (T z) ≤ dist (T w) s + dist (T z) s := dist_triangle_right ..
         _ ≤ _ := by have h₁:=hsmall w (hinc hw); have h₂:=hsmall z hz'
                     rw [dist_eq_norm_sub,dist_eq_norm_sub]; linarith
  have hDer := norm_deriv_le_div_of_mapsTo_ball (hd.mono hinc) hm (sub_pos.mpr hr)
  rw [show T z + z * deriv T z - s = (T z - s) + z * deriv T z by ring]
  calc ‖T z - s + z * deriv T z‖ ≤ ‖T z - s‖ + ‖z * deriv T z‖ := norm_add_le ..
       _ ≤ _ := by rw [norm_mul]; gcongr; exact hsmall _ hz'

/-- In a complex-algebraic family, polynomial bounds on the modulus of the
nonvanishing derivative and its reciprocal give the logarithmic cost, while a
positive Puiseux rate of convergence of both horizontal labels absorbs this cost. -/
theorem power_scale_secant {g : ℝ → ℂ → ℂ} {R C η N : ℝ} {u v : ℝ → ℂ}
    (hR : 0 < R) (hη : 0 < η) (hN : 0 ≤ N)
    (hg : ∀ᶠ t in 𝓝[>] (0:ℝ), DifferentiableOn ℂ (g t) (ball 0 R))
    (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ ball 0 R,
      t^N ≤ ‖deriv (g t) z‖ ∧ ‖deriv (g t) z‖ ≤ t^(-N))
    (huv : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖u t‖ ≤ C*t^η ∧ ‖v t‖ ≤ C*t^η ∧ u t ≠ v t) :
    Tendsto (fun t => (g t (u t) - g t (v t)) / (u t - v t) / deriv (g t) (v t))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ 1 :=
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    ((eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le)
  have hc : Tendsto (fun t:ℝ => t^η) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hη.ne'] using
      ((Real.continuous_rpow_const hη.le).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hc' := tendsto_log_mul_rpow_nhdsGT_zero hη
  apply tendsto_secant_relative (M := fun t => 1 - 2*N*Real.log t) hR _ _ _ hg _ _ huv
  · filter_upwards [ht] with t h
    have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*N by positivity) (Real.log_nonpos h.1.le h.2)
    linarith
  · simpa using hc.const_mul C
  · have hh := (hc.const_mul C).sub (hc'.const_mul (2*N*C))
    convert hh using 1
    · funext x; ring
    · simp
  · filter_upwards [ht,hb] with t h hbound z hz
    exact norm_pos_iff.mp ((Real.rpow_pos_of_pos h.1 N).trans_le (hbound z hz).1)
  · filter_upwards [ht,hb] with t h hbound z hz
    have h0 := hbound 0 (mem_ball_self hR)
    have hz' := hbound z hz
    have hp := Real.rpow_pos_of_pos h.1 N
    rw [norm_div, Real.log_div (hp.trans_le hz'.1).ne' (hp.trans_le h0.1).ne']
    have hup := Real.log_le_log (hp.trans_le hz'.1) hz'.2
    have hlo := Real.log_le_log hp h0.1
    rw [Real.log_rpow h.1] at hup hlo
    linarith

/-- Finite color selection from sheet labels which may vary arbitrarily with the
parameter. Every pair in a single resulting packet has the limiting secant of
the second point's derivative, even if its separation is much smaller than all
other separations. `d` is typically the Euler logarithmic derivative of the
horizontal difference, hence equals its order of contact. -/
theorem packet_colors {ι A : Type*} [Finite A] {L : Filter ι} [NeBot L] {b : ℕ}
    {x y : ι → A → ℂ} {G : ι → Fin b → ℂ → ℂ} {sheet : ι → A → Fin b}
    {R : ℝ} {r M : ι → ℝ} {d : A → A → ℂ} {m : A → ℂ}
    (hR : 0 < R) (hM : ∀ᶠ t in L, 0 < M t)
    (hr : Tendsto r L (𝓝 0)) (hMr : Tendsto (fun t => M t * r t) L (𝓝 0))
    (hx : ∀ i, ∀ᶠ t in L, ‖x t i‖ ≤ r t) (hne : ∀ i j, i ≠ j → ∀ᶠ t in L, x t i ≠ x t j)
    (hval : ∀ i, ∀ᶠ t in L, G t (sheet t i) (x t i) = y t i)
    (hd : ∀ i j, i ≠ j → Tendsto (fun t => (y t i - y t j) / (x t i - x t j)) L (𝓝 (d i j)))
    (hm : ∀ i, Tendsto (fun t => deriv (G t (sheet t i)) (x t i)) L (𝓝 (m i)))
    (hg : ∀ i, ∀ᶠ t in L, DifferentiableOn ℂ (G t (sheet t i)) (ball 0 R))
    (hn : ∀ i, ∀ᶠ t in L, ∀ z ∈ ball 0 R, deriv (G t (sheet t i)) z ≠ 0)
    (hb : ∀ i, ∀ᶠ t in L, ∀ z ∈ ball 0 R,
      Real.log ‖deriv (G t (sheet t i)) z / deriv (G t (sheet t i)) 0‖ ≤ M t) :
    ∃ color : A → Fin b, ∀ i j, i ≠ j → color i = color j → d i j = m j := by
  have hsep (i j : A) : ∀ᶠ t in L, i ≠ j → sheet t i = sheet t j → d i j = m j := by
    by_cases hij : i = j
    · exact Eventually.of_forall (by simp [hij])
    by_cases hj : d i j = m j
    · exact Eventually.of_forall (by simp [hj])
    have h := tendsto_secant_relative (g := fun t => G t (sheet t j)) hR hM hr hMr
      (hg j) (hn j) (hb j) ((hx i).and ((hx j).and (hne i j hij)))
    have hz : ∀ᶠ t in L, deriv (G t (sheet t j)) (x t j) ≠ 0 := by
      filter_upwards [hn j,hx j,hr.eventually_lt_const hR] with t h₁ h₂ h₃
      exact h₁ _ (mem_ball_zero_iff.mpr (h₂.trans_lt h₃))
    have hc : Tendsto (fun t => (G t (sheet t j) (x t i) - G t (sheet t j) (x t j)) /
        (x t i - x t j)) L (𝓝 (m j)) := by
      have h' := h.mul (hm j)
      rw [one_mul] at h'
      apply h'.congr'
      filter_upwards [hz] with t hz'
      exact div_mul_cancel₀ _ hz'
    have hdif := ((hd i j hij).sub hc).eventually_ne (sub_ne_zero.mpr hj)
    filter_upwards [hdif,hval i,hval j] with t hd' hi hj _ hs
    rw [hs] at hi
    simp [hi,hj] at hd'
  have hall : ∀ᶠ t in L, ∀ i j, i ≠ j → sheet t i = sheet t j → d i j = m j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hsep i j
  obtain ⟨t, ht⟩ := hall.exists
  exact ⟨sheet t,ht⟩

end Erdos104.SheetSecants
