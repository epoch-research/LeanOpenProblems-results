import Submission.LinearTail
import Submission.Resample

/-! Concentration for a bipartite weighted count by exposing the left side first. -/
namespace Erdos66
open Real Filter Finset
noncomputable section

variable {V : Type} {μ : Law (V → Bool)} {s t : Finset V} {p : V → ℝ} {g : V → V → ℕ}
  {β ε Z U lam : ℝ} {b K W : ℕ}

/-- A uniform bound for the expected number of selected neighbors. -/
private def sparseFactor (β : ℝ) (b : ℕ) : ℝ := exp (β*b/8) * exp (-(β*b)/3)

private lemma sparseFactor_eq (β : ℝ) (b : ℕ) :
    sparseFactor β b = exp (-(5*β/24*b)) := by
  rw [sparseFactor, ← exp_add]
  congr 1
  ring

private lemma sparseFactor_nonneg (β : ℝ) (b : ℕ) : 0 ≤ sparseFactor β b := by
  rw [sparseFactor_eq]
  exact (exp_pos _).le

private lemma sampling_le_one (hβ : 0 < β) (b : ℕ) : exp (-(β*b)/3) ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (by norm_num))

/-- Any fixed tilt works on the left, since the individual weights there vanish. -/
private lemma eventually_left_tilt {r : ℝ} (hβ : 0 < β) (hr : 0 < r) (a U : ℝ) (W : ℕ) :
    ∀ᶠ b : ℕ in atTop,
      a * (W * sparseFactor β b) * exp (a * (W * sparseFactor β b)) * U ≤ r/2 := by
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop (show 0 < 5*β/24 by positivity)
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hw := (ht.const_mul (W : ℝ)).const_mul a
  have h := (hw.mul hw.rexp).mul_const U
  simp only [mul_zero, zero_mul] at h
  simp only [sparseFactor_eq]
  exact h.eventually_le_const (by positivity)

/-- The common scale for the two applications of the linear tail. -/
private lemma linear_scaled {w : V → ℝ} {D M a r q : ℝ}
    (hi : μ.Indep s (Law.bern p)) (hp : ∀ i ∈ s, p i ∈ Set.Icc 0 q) (hq : q ≤ 1)
    (hw : ∀ i ∈ s, w i ∈ Set.Icc 0 D) (hm : linSum s w p ≤ M*b)
    (hb : 0 < b) (hr : 0 < r) (ha : 0 < a) (hD : 0 ≤ D)
    (hspeed : 8*Z ≤ a*r) (htilt : a*D * exp (a*D) * M ≤ r/2) :
    μ.prob (fun ω ↦ r*b < |linSum s w (draw ω) - linSum s w p|) ≤
      2 * exp (-(4*Z*b)) := by
  have hp' : ∀ i ∈ s, p i ∈ Set.Icc 0 1 := fun i his ↦
    ⟨(hp i his).1, (hp i his).2.trans hq⟩
  refine (linear_tail μ s w p D (r*b) a hi hp' hw hD (by positivity) ha).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  linear_combination (a^2 * D * exp (a*D)) * hm + (a*b) * htilt + (b/2) * hspeed

/-- Weights on the left when the right side is replaced by its expectations. -/
private def rowWeight (t : Finset V) (g : V → V → ℕ) (p : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ t, (g i j : ℝ) * p j

/-- Weights on the right after the left side has been exposed. -/
private def colWeight (s : Finset V) (g : V → V → ℕ) (x : V → ℝ) (j : V) : ℝ :=
  ∑ i ∈ s, (g i j : ℝ) * x i

private lemma quad_as_cols (s t : Finset V) (g : V → V → ℕ) (x : V → ℝ) :
    quadSum s t g x = linSum t (colWeight s g x) x := by
  simp only [quadSum, linSum, colWeight, sum_mul]
  exact sum_comm

private lemma col_mean (s t : Finset V) (g : V → V → ℕ) (x p : V → ℝ) :
    linSum t (colWeight s g x) p = linSum s (rowWeight t g p) x := by
  simp only [linSum, colWeight, rowWeight, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ mul_right_comm _ _ _

private lemma row_bound (hg : GraphOK b β W s t p g) (i : V) (hi : i ∈ s) :
    rowWeight t g p i ∈ Set.Icc 0 (W * sparseFactor β b) := by
  constructor
  · exact sum_nonneg fun j hj ↦ mul_nonneg (Nat.cast_nonneg _) (hg.probR j hj).1
  · let S := t.filter fun j ↦ g i j ≠ 0
    let q := exp (-(β*b)/3)
    calc
      _ ≤ (S.card : ℝ) * (W * q) := by
        dsimp only [S, rowWeight]
        rw [← nsmul_eq_mul, ← sum_const, sum_filter]
        refine sum_le_sum fun j hj ↦ ?_
        by_cases e : g i j = 0
        · simp [e]
        · rw [if_pos e]
          exact mul_le_mul (Nat.cast_le.mpr (hg.weight i hi j hj)) (hg.probR j hj).2
            (hg.probR j hj).1 (Nat.cast_nonneg _)
      _ ≤ exp (β*b/8) * (W * q) :=
        mul_le_mul_of_nonneg_right (hg.row i hi) (by unfold q; positivity)
      _ = _ := mul_left_comm _ _ _

/-- The conditional mean on the right is a linear statistic on the left. -/
private lemma mean_tail {r a : ℝ} (hβ : 0 < β) (hb : 0 < b) (hr : 0 < r) (ha : 0 < a)
    (hspeed : 8*Z ≤ a*r)
    (htilt : a * (W * sparseFactor β b) * exp (a * (W * sparseFactor β b)) * U ≤ r/2)
    (hi : μ.Indep s (Law.bern p)) (hg : GraphOK b β W s t p g) (hm : quadSum s t g p ≤ U*b) :
    μ.prob (fun ω ↦ r*b < |linSum t (colWeight s g (draw ω)) p - quadSum s t g p|) ≤
      2 * exp (-(4*Z*b)) := by
  simp only [quad_as_cols, col_mean] at hm ⊢
  exact linear_scaled hi hg.probL (sampling_le_one hβ b) (row_bound hg) hm hb hr ha
    (mul_nonneg (Nat.cast_nonneg _) (sparseFactor_nonneg ..)) hspeed htilt

private lemma col_le_count (hg : GraphOK b β W s t p g) (j : V) (hj : j ∈ t) (ω : V → Bool) :
    colWeight s g (draw ω) j ≤
      (((s.filter fun i ↦ g i j ≠ 0).filter fun i ↦ ω i = true).card : ℝ) * W := by
  rw [colWeight, ← nsmul_eq_mul, ← sum_const, sum_filter, sum_filter]
  refine sum_le_sum fun i hi ↦ ?_
  by_cases e : g i j = 0
  · simp [e]
  · cases hω : ω i <;> simp [draw, bit, hω, e, hg.weight i hi j hj]

/-- A heavy column needs at least `K` successes in its neighborhood. -/
private lemma col_tail (hβ : 0 < β) (hi : μ.Indep s (Law.bern p))
    (hg : GraphOK b β W s t p g) (K : ℕ) (j : V) (hj : j ∈ t) :
    μ.prob (fun ω ↦ (K : ℝ) * W < colWeight s g (draw ω) j) ≤ sparseFactor β b ^ K := by
  let S := s.filter fun i ↦ g i j ≠ 0
  have hS : S ⊆ s := filter_subset ..
  have hc := bern_count μ S p (exp (-(β*b)/3)) K (hi.mono hS)
    (fun i his ↦ hg.probL i (hS his)) (sampling_le_one hβ b) (exp_pos _).le
  refine (μ.prob_mono ?_).trans (hc.trans ?_)
  · intro ω hw
    by_contra! hlt
    exact hw.not_ge ((col_le_count hg j hj ω).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt.le) (Nat.cast_nonneg _)))
  · exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (hg.col j hj) (exp_pos _).le) _

/-- The cap on `K` pays for a union bound over all columns. -/
private lemma heavy_tail (h : TailSetup β ε Z U lam K W) (hi : μ.Indep s (Law.bern p))
    (hg : GraphOK b β W s t p g) :
    μ.prob (fun ω ↦ ∃ j ∈ t, (K : ℝ) * W < colWeight s g (draw ω) j) ≤ exp (-(4*Z*b)) := by
  calc
    _ ≤ ∑ j ∈ t, μ.prob (fun ω ↦ (K : ℝ) * W < colWeight s g (draw ω) j) :=
      μ.prob_union_le t (fun j ω ↦ (K : ℝ) * W < colWeight s g (draw ω) j)
    _ ≤ ∑ _ ∈ t, sparseFactor β b ^ K := sum_le_sum fun j hj ↦ col_tail h.beta hi hg K j hj
    _ ≤ exp (10*β*b) * sparseFactor β b ^ K := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hg.sizeR (pow_nonneg (sparseFactor_nonneg ..) _)
    _ ≤ _ := by
      rw [sparseFactor_eq, ← exp_nat_mul, ← exp_add, exp_le_exp]
      have hrate : 10*β + K * (-(5*β/24)) ≤ -(4*Z) := by
        linarith only [h.cap, h.beta, h.z]
      linear_combination (b : ℝ) * hrate

/-- On the good left configurations, bound the deviation from the conditional mean.
Freezing the coordinates outside `t` makes all the right weights deterministic. -/
private lemma frozen_tail (h : TailSetup β ε Z U lam K W) (hb : 0 < b)
    (hd : Disjoint s t) (hi : μ.Indep t (Law.bern p)) (hg : GraphOK b β W s t p g) :
    μ.prob (fun ω ↦
      (∀ j ∈ t, colWeight s g (draw ω) j ≤ (K : ℝ) * W) ∧
      linSum t (colWeight s g (draw ω)) p ≤ 2*U*b ∧
      ε/16*b < |quadSum s t g (draw ω) - linSum t (colWeight s g (draw ω)) p|) ≤
      2 * exp (-(4*Z*b)) := by
  refine hi.resample_bound _ _ ?_
  intro ω ν hν
  let w := colWeight s g (draw ω)
  have fixed (x : V → Bool) (hx : ∀ i ∉ t, x i = ω i) : colWeight s g (draw x) = w := by
    funext j
    refine sum_congr rfl fun i his ↦ ?_
    rw [draw, draw, hx i (disjoint_left.mp hd his)]
  by_cases hgood : (∀ j ∈ t, w j ≤ (K : ℝ) * W) ∧ linSum t w p ≤ 2*U*b
  · have hw : ∀ j ∈ t, w j ∈ Set.Icc 0 ((K : ℝ) * W) := by
      intro j hj
      refine ⟨?_, hgood.1 j hj⟩
      exact sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (ite_nonneg zero_le_one le_rfl)
    have hs : 8*Z ≤ lam * (ε/16) := by linarith only [h.speed, h.z]
    have ht : lam * (K * W : ℝ) * exp (lam * (K * W : ℝ)) * (2*U) ≤ ε/16/2 := by
      have h' := h.tilt
      rw [mul_assoc lam (K : ℝ) (W : ℝ)] at h'
      linarith only [h', h.eps]
    refine (ν.prob_mono ?_).trans (linear_scaled hν hg.probR (sampling_le_one h.beta b)
      hw hgood.2 hb (div_pos h.eps (by norm_num)) h.lambda (by positivity) hs ht)
    rintro x ⟨hx, -, -, hbad⟩
    rwa [quad_as_cols, fixed x hx] at hbad
  · refine (ν.prob_mono (Q := fun _ ↦ False) ?_).trans ?_
    · rintro x ⟨hx, hw, hm, -⟩
      rw [fixed x hx] at hw hm
      exact hgood ⟨hw, hm⟩
    · simp only [Law.prob, if_false, Law.avg_const]
      positivity

private lemma split_deviation {x y m r : ℝ} (hrε : r ≤ ε/16) (hrU : r ≤ U)
    (hy : y ≤ U*b) (hbad : ε*b/8 < |x-y|) (hm : |m-y| ≤ r*b) :
    m ≤ 2*U*b ∧ ε/16*b < |x-m| := by
  constructor
  · linear_combination le_abs_self (m-y) + hm + (b : ℝ) * hrU + hy
  · linear_combination hbad + abs_sub_le x m y + hm + (b : ℝ) * hrε

private lemma prob_three {Ω : Type} {ρ : Law Ω} {A B C E : Ω → Prop} {δ : ℝ}
    (hA : ρ.prob A ≤ 2*δ) (hB : ρ.prob B ≤ δ) (hC : ρ.prob C ≤ 2*δ)
    (cover : ∀ ω, E ω → ¬ A ω → ¬ B ω → C ω) : ρ.prob E ≤ 5*δ := by
  calc
    _ ≤ ρ.prob (fun ω ↦ A ω ∨ B ω ∨ C ω) := ρ.prob_mono fun ω hω ↦
      or_iff_not_imp_left.mpr fun ha ↦ or_iff_not_imp_left.mpr (cover ω hω ha)
    _ ≤ ρ.prob A + (ρ.prob B + ρ.prob C) :=
      (ρ.prob_or_le _ _).trans (add_le_add le_rfl (ρ.prob_or_le _ _))
    _ ≤ _ := by linarith only [hA, hB, hC]

private lemma eventually_absorb (hz : 0 < Z) :
    ∀ᶠ b : ℕ in atTop, 5 * exp (-(4*Z*b)) ≤ exp (-(2*Z*b)) := by
  have ht := Tendsto.const_mul_atTop (show 0 < 2*Z by positivity)
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop 4)] with b hb
  calc
    _ ≤ exp (2*Z*b) * exp (-(4*Z*b)) := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (add_one_le_exp _)) (exp_pos _).le
      linarith only [hb]
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- Concentration of the weighted bipartite count around its mean. -/
theorem bip_tail : BipTail := by
  intro β ε Z U lam K W h
  let r := min (ε/16) U
  have hr : 0 < r := lt_min (div_pos h.eps (by norm_num)) h.u
  let a := 10*Z/r
  have ha : 0 < a := div_pos (mul_pos (by norm_num) h.z) hr
  have hspeed : 8*Z ≤ a*r := by
    rw [show a*r = 10*Z from div_mul_cancel₀ _ hr.ne']
    linarith only [h.z]
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_left_tilt h.beta hr a U W,
    eventually_absorb h.z] with b hb ht hsum
  intro V μ s t p g hd hi hj hg hm
  have hmean := mean_tail h.beta hb hr ha hspeed ht hi hg hm
  have hheavy := heavy_tail h hi hg
  have hright := frozen_tail h hb hd hj hg
  refine (prob_three hmean hheavy hright ?_).trans hsum
  intro ω hbad hclose hlight
  exact ⟨fun j hj ↦ le_of_not_gt fun hlarge ↦ hlight ⟨j, hj, hlarge⟩,
    split_deviation (min_le_left _ _) (min_le_right _ _) hm hbad (le_of_not_gt hclose)⟩

end
end Erdos66
