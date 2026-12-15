import Submission.Near

namespace Near508
open Filter Topology Set
local notation "E" => EuclideanSpace ℝ (Fin 2)

private noncomputable def trMid (t : E × E) : E := (1/2 : ℝ) • (t.1 + t.2)
private noncomputable def trHalf (t : E × E) : E := (1/2 : ℝ) • (t.2 - t.1)

private lemma tr_ends (t : E × E) :
    trMid t - trHalf t = t.1 ∧ trMid t + trHalf t = t.2 := by
  unfold trMid trHalf
  constructor <;> module

private lemma tr_dist (t : E × E) (v : E) :
    dist (trMid t + v) t.1 ^ 2 = ‖v‖^2 + 2 * inner ℝ v (trHalf t) + ‖trHalf t‖^2 ∧
    dist (trMid t + v) t.2 ^ 2 = ‖v‖^2 - 2 * inner ℝ v (trHalf t) + ‖trHalf t‖^2 := by
  obtain ⟨hl,hr⟩ := tr_ends t
  constructor
  · rw [dist_eq_norm, ← hl, show trMid t + v - (trMid t - trHalf t) = v + trHalf t by abel,
      norm_add_sq_real]
  · rw [dist_eq_norm, ← hr, show trMid t + v - (trMid t + trHalf t) = v - trHalf t by abel,
      norm_sub_sq_real]

private lemma tr_unit (t : E × E) (v : E) (hv : v ≠ 0) (ho : inner ℝ v (trHalf t) = 0)
    (hr : 0 < 1 - ‖trHalf t‖^2) :
    let w := trMid t + Real.sqrt ((1 - ‖trHalf t‖^2) / ‖v‖^2) • v
    dist w t.1 = 1 ∧ dist w t.2 = 1 := by
  let c := Real.sqrt ((1 - ‖trHalf t‖^2) / ‖v‖^2)
  have hc : ‖c • v‖ ^ 2 = 1 - ‖trHalf t‖^2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    unfold c
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))]
  have he := tr_dist t (c • v)
  rw [hc, real_inner_smul_left, ho] at he
  change dist (trMid t + c • v) t.1 = 1 ∧ dist (trMid t + c • v) t.2 = 1
  constructor <;> apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp <;> linarith [he.1,he.2]

private lemma tr_palette (f : E → Fin 6) (x : E) (a b : Fin 6)
    (hp : ∀ i, x ∈ closure {p | f p = i} → i = a ∨ i = b) :
    ∀ᶠ w in 𝓝 x, f w = a ∨ f w = b := by
  have hall : ∀ᶠ w in 𝓝 x, ∀ i, f w = i → i = a ∨ i = b := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = a ∨ i = b
    · exact Eventually.of_forall fun _ _ => hi
    have hn : x ∉ closure {p | f p = i} := fun hx => hi (hp i hx)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with w hw he
    exact (hw (subset_closure he)).elim
  exact hall.mono fun w hw => hw _ rfl

set_option maxHeartbeats 800000 in
/-- A two-color closure palette at `x` forces the corresponding inward
unit neighbors to coincide: otherwise their circles intersect transversely. -/
theorem transverse (f : E → Fin 6) (h : ∀ x y, dist x y = 1 → f x ≠ f y) {x y z : E}
    (a b : Fin 6) (hp : ∀ i, x ∈ closure {p | f p = i} → i = a ∨ i = b)
    (hy : y ∈ closure {p | f p = a}) (hz : z ∈ closure {p | f p = b})
    (dy : dist x y = 1) (dz : dist x z = 1)
    (by' : ‖y‖^2 ≤ ‖x‖^2 + (1/2 : ℝ)) (bz : ‖z‖^2 ≤ ‖x‖^2 + (1/2 : ℝ)) : y = z := by
  by_contra hyz
  let s := (y,z)
  let v := x - trMid s
  have hx : trMid s + v = x := add_sub_cancel _ _
  have ey : trMid s - trHalf s = y := (tr_ends s).1
  have ez : trMid s + trHalf s = z := (tr_ends s).2
  have hd : trHalf s ≠ 0 := by
    intro e
    rw [e, sub_zero] at ey
    rw [e, add_zero] at ez
    exact hyz (ey.symm.trans ez)
  have he := tr_dist s v
  rw [hx, show s.1 = y from rfl, show s.2 = z from rfl, dy, dz] at he
  have ho : inner ℝ v (trHalf s) = 0 := by linarith [he.1,he.2]
  have hv : 1 - ‖trHalf s‖^2 = ‖v‖^2 := by linarith [he.1,ho]
  have hv0 : v ≠ 0 := by
    intro e
    rw [e, norm_zero] at hv
    rw [e, add_zero] at hx
    rw [← ey, norm_sub_sq_real, hx] at by'
    rw [← ez, norm_add_sq_real, hx] at bz
    linarith
  -- Project the original offset onto the new perpendicular bisector direction.
  let p := fun t => v - (inner ℝ v (trHalf t) / ‖trHalf t‖^2) • trHalf t
  let r := fun t => 1 - ‖trHalf t‖^2
  let w := fun t => trMid t + Real.sqrt (r t / ‖p t‖^2) • p t
  have ps : p s = v := by simp [p,ho]
  have hn : ‖v‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
  have ws : w s = x := by
    unfold w r
    rw [ps,hv,div_self hn,Real.sqrt_one,one_smul,hx]
  have cd : ContinuousAt trHalf s := by unfold trHalf; fun_prop
  have cm : ContinuousAt trMid s := by unfold trMid; fun_prop
  have cp : ContinuousAt p s := by
    exact continuousAt_const.sub (((continuousAt_const.inner cd).div (cd.norm.pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd))).smul cd)
  have cr : ContinuousAt r s := continuousAt_const.sub (cd.norm.pow 2)
  have cw : ContinuousAt w s := by
    exact cm.add (((cr.div (cp.norm.pow 2) (by change ‖p s‖^2 ≠ 0; rwa [ps])).sqrt).smul cp)
  have palette : ∀ᶠ t in 𝓝 s, f (w t) = a ∨ f (w t) = b :=
    cw.tendsto.eventually (by rw [ws]; exact tr_palette f x a b hp)
  have good : ∀ᶠ t in 𝓝 s, dist (w t) t.1 = 1 ∧ dist (w t) t.2 = 1 := by
    have pos : 0 < r s := by unfold r; rw [hv]; exact lt_of_le_of_ne (sq_nonneg _) hn.symm
    filter_upwards [cd.eventually_ne hd, cp.eventually_ne (show p s ≠ 0 by rwa [ps]),
      cr.tendsto.eventually (Ioi_mem_nhds pos)] with t dt pt rt
    apply tr_unit t (p t) pt _ rt
    unfold p
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr dt)), sub_self]
  have hs : s ∈ closure ({p | f p = a} ×ˢ {p | f p = b}) := by
    rw [closure_prod_eq]; exact ⟨hy,hz⟩
  obtain ⟨t,⟨ha,hb⟩,⟨d₁,d₂⟩,hab⟩ :=
    ((mem_closure_iff_frequently.mp hs).and_eventually (good.and palette)).exists
  rcases hab with e | e
  · exact h _ _ d₁ (e.trans (Eq.symm ha))
  · exact h _ _ d₂ (e.trans (Eq.symm hb))

end Near508
