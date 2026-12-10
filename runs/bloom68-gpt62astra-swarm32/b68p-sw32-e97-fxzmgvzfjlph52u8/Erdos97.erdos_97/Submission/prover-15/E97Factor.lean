import Submission.E97Interface

/-! # Lifting the local distance identities to radially supported factors -/

open Filter Topology
namespace E97D

/-- Coordinates retaining the second order radial perturbation. -/
noncomputable def liftPoint (t x H : ℝ) : ℂ := ⟨1 + t^2*(H-x^2/2), t*x⟩

private theorem liftPoint_zero (x H : ℝ) : liftPoint 0 x H = 1 := by
  apply Complex.ext <;> simp [liftPoint]

private theorem cont_liftPoint {x H : ℝ → ℝ} (hx : ContinuousAt x 0) (hH : ContinuousAt H 0) :
    ContinuousAt (fun t => liftPoint t (x t) (H t)) 0 := by
  simp only [liftPoint, Complex.mk_eq_add_mul_I]
  fun_prop

private theorem sep_liftPoint {xa xb ha hb : ℝ → ℝ} (hxa : ContinuousAt xa 0)
    (hxb : ContinuousAt xb 0) (hha : ContinuousAt ha 0) (hhb : ContinuousAt hb 0)
    (hgap : hb 0 - ha 0 < (xb 0 - xa 0)^2/2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ((liftPoint t (xb t) (hb t))/(liftPoint t (xa t) (ha t))).re < 1 := by
  let err := fun t : ℝ => (hb t - ha t) - (xb t - xa t)^2/2 +
    t^2 * (ha t - (xa t)^2/2) * ((hb t - (xb t)^2/2) - (ha t - (xa t)^2/2))
  have hcont : ContinuousAt err 0 := by dsimp [err]; fun_prop
  have h0 : err 0 < 0 := by simpa [err, sub_neg] using hgap
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), err t < 0 :=
    (hcont.tendsto.eventually_lt_const h0).filter_mono nhdsWithin_le_nhds
  have hne0 : (fun t => liftPoint t (xa t) (ha t)) 0 ≠ 0 := by simp [liftPoint_zero]
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), liftPoint t (xa t) (ha t) ≠ 0 :=
    ((cont_liftPoint hxa hha).eventually_ne hne0).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall,hn,self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with t ht hn hpos
  change 0 < t at hpos
  rw [Complex.div_re, ← add_div, div_lt_one (Complex.normSq_pos.mpr hn), Complex.normSq_apply]
  have hm := mul_neg_of_pos_of_neg (sq_pos_of_pos hpos) ht
  dsimp [liftPoint, err] at hm ⊢
  linarith only [hm]

/-- Apply a continuous local pair of circle-intersection solutions to a finite model,
shrinking all of them simultaneously to enforce strict radial supports. -/
theorem factor_exists_of_lift {n : ℕ} (m : Model n) {eps : ℝ} (he : 0 < eps)
    (lift : ∀ (i : Fin n) (s : Fin 4), ∃ x H : ℝ → ℝ,
      ContinuousAt x 0 ∧ ContinuousAt H 0 ∧ x 0 = m.x (fil i s) ∧ H 0 = m.H (fil i s) ∧
      ∀ᶠ (t : ℝ) in 𝓝 0,
      Complex.normSq (liftPoint t (x t) (H t) + (m.c:ℂ)*liftPoint t (m.x (anc i)) (m.H (anc i))) =
        (1+m.c)^2 + 2*(1+m.c)*t^2*(m.V i + m.c*m.H (anc i)) ∧
      Complex.normSq (liftPoint t (x t) (H t) + (m.c:ℂ)*liftPoint t (m.x (anc (m.dst i s))) (m.H (anc (m.dst i s)))) =
        (1+m.c)^2*Complex.normSq (liftPoint t (x t) (H t))) : Nonempty (Factor n m.c m.dst eps) := by
  classical
  choose xl hl hxc hhc hxv hhv hcircles using lift
  let X : E97Label n → ℝ → ℝ := Sum.elim (fun i _ => m.x (anc i)) (fun u => xl u.1 u.2)
  let H : E97Label n → ℝ → ℝ := Sum.elim (fun i _ => m.H (anc i)) (fun u => hl u.1 u.2)
  let z := fun (a : E97Label n) (t : ℝ) => liftPoint t (X a t) (H a t)
  let R2 := fun (i : Fin n) (t : ℝ) => (1+m.c)^2 + 2*(1+m.c)*t^2*(m.V i + m.c*m.H (anc i))
  have hX (a : E97Label n) : ContinuousAt (X a) 0 := by
    cases a with | inl i => exact continuousAt_const | inr u => exact hxc u.1 u.2
  have hH (a : E97Label n) : ContinuousAt (H a) 0 := by
    cases a with | inl i => exact continuousAt_const | inr u => exact hhc u.1 u.2
  have hX0 (a) : X a 0 = m.x a := by
    cases a with | inl i => rfl | inr u => exact hxv u.1 u.2
  have hH0 (a) : H a 0 = m.H a := by
    cases a with | inl i => rfl | inr u => exact hhv u.1 u.2
  have hzc (a) : ContinuousAt (z a) 0 := cont_liftPoint (hX a) (hH a)
  have hz0 (a) : z a 0 = 1 := liftPoint_zero _ _
  have enear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a, ‖z a t - 1‖ < eps := by
    refine eventually_all.mpr fun a => ?_
    have hh : ContinuousAt (fun t => ‖z a t - 1‖) 0 := by fun_prop (disch := exact hzc a)
    exact hh.tendsto.eventually_lt_const (by simpa [hz0] using he)
  have ene : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a, z a t ≠ 0 := by
    exact eventually_all.mpr fun a => (hzc a).eventually_ne (by simp [hz0])
  have erpos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < R2 i t := by
    refine eventually_all.mpr fun i => ?_
    have hh : ContinuousAt (R2 i) 0 := by dsimp [R2]; fun_prop
    exact hh.tendsto.eventually_const_lt (by simp [R2]; positivity [m.hc])
  have ecir : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i s,
      Complex.normSq (z (fil i s) t + (m.c:ℂ)* z (anc i) t) = R2 i t ∧
      Complex.normSq (z (fil i s) t + (m.c:ℂ)* z (anc (m.dst i s)) t) =
        (1+m.c)^2*Complex.normSq (z (fil i s) t) :=
    eventually_all.mpr fun i => eventually_all.mpr fun s => hcircles i s
  have esep : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a b, a ≠ b → ((z b t)/(z a t)).re < 1 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases h : a = b
    · exact Filter.Eventually.of_forall fun t hc => (hc h).elim
    · apply (sep_liftPoint (hX a) (hX b) (hH a) (hH b) ?_).mono
      · exact fun t h1 _ => h1
      · rw [hH0, hH0, hX0, hX0]
        exact (le_abs_self _).trans_lt (m.support a b h)
  have et : ∀ᶠ t in 𝓝[>] (0 : ℝ), Nonempty (Factor n m.c m.dst eps) := by
    filter_upwards [enear.filter_mono nhdsWithin_le_nhds, ene.filter_mono nhdsWithin_le_nhds,
      erpos.filter_mono nhdsWithin_le_nhds, ecir.filter_mono nhdsWithin_le_nhds, esep]
      with t hnear hne hpos hcir hs
    refine ⟨{z := fun a => z a t, znear := hnear, zne := hne, support := hs,
             R := fun i => Real.sqrt (R2 i t), Rpos := fun i => Real.sqrt_pos.2 (hpos i),
             direct := ?_, inverse := ?_}⟩
    · intro i s
      rw [Complex.norm_def,(hcir i s).1]
    · intro i s
      rw [Complex.norm_def, (hcir i s).2, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by linarith [m.hc]), Complex.norm_def]
  exact et.exists.choose_spec

end E97D
