import Submission.TDef
import Submission.TBlockInt
import Submission.TBlockMert

/-!
# Approximation of a harmonic weight on one dyadic block

`block_int` evaluates the integral of the kernel. Here we show that it
approximates the sum over the corresponding primes. The factor left over
after taking `1/v` out of the kernel is increasing, and the harmonic laws
give arbitrary power savings for its value at the right endpoint.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Set Finset

namespace BlockAux
variable {f g : ℝ → ℝ} {b : Bool} {t u : ℝ}

/-- The child weight as a function of the logarithmic prime variable. -/
def weight (f g : ℝ → ℝ) (b : Bool) (t v : ℝ) : ℝ :=
  hg f g (!b) (t/v-1) / (t-v)^2

lemma weight_sum (f g : ℝ → ℝ) (b : Bool) (t u : ℝ) :
    (∑ p ∈ pr (exp (u/2)) (exp u), lawW f g (!b) (t-log p) p / p) =
      ∑ p ∈ pr (exp (u/2)) (exp u), weight f g b t (log p) / p := by
  refine sum_congr rfl ?_
  intro p hp
  have hlog : 0 < log p := log_pos (by exact_mod_cast (mem_pr.mp hp).1.one_lt)
  simp only [lawW, weight, div_sub_one hlog.ne']

lemma child_props (hl : Harm.Law f g) (b : Bool) :
    ContinuousOn (hg f g (!b)) (Ici (low b)) ∧
    AntitoneOn (hg f g (!b)) (Ici (low b)) ∧
    ∀ s : ℝ, low b ≤ s → 0 < hg f g (!b) s := by
  cases b
  · exact ⟨hl.fcont, hl.fmono, hl.fpos⟩
  · exact ⟨hl.gcont, hl.gmono, hl.gpos⟩

/-- As `v` increases the argument of the harmonic function decreases, as
 does the positive denominator of the weight. -/
lemma weight_props (hl : Harm.Law f g) (hu : 0 < u) (hc : u ≤ cap b t) :
    ContinuousOn (weight f g b t) (Icc (u/2) u) ∧
    MonotoneOn (weight f g b t) (Icc (u/2) u) ∧ 0 ≤ weight f g b t (u/2) := by
  obtain ⟨hcont, hanti, hpos⟩ := child_props hl b
  have h2 := double_le hu hc
  have ht : 0 < t := by linarith
  have hv0 (v : ℝ) (hv : v ∈ Icc (u/2) u) : 0 < v := (half_pos hu).trans_le hv.1
  have htv (v : ℝ) (hv : v ∈ Icc (u/2) u) : 0 < t-v := by linarith [hv.2]
  have harg (v : ℝ) (hv : v ∈ Icc (u/2) u) : low b ≤ t/v-1 :=
    child_lower (hv0 v hv) (hv.2.trans hc)
  refine ⟨?_, ?_, ?_⟩
  · have hs : ContinuousOn (fun v ↦ t/v-1) (Icc (u/2) u) :=
      (continuousOn_const.div (continuousOn_id' _) (fun v hv ↦ (hv0 v hv).ne')).sub
        continuousOn_const
    have hd : ContinuousOn (fun v ↦ (t-v)^2) (Icc (u/2) u) := by fun_prop
    exact (hcont.comp hs (fun v hv ↦ harg v hv)).div hd
      (fun v hv ↦ (sq_pos_of_pos (htv v hv)).ne')
  · intro x hx y hy hxy
    have hs : t/y-1 ≤ t/x-1 :=
      sub_le_sub_right (div_le_div_of_nonneg_left ht.le (hv0 x hx) hxy) _
    exact div_le_div₀ (hpos _ (harg y hy)).le (hanti (harg y hy) (harg x hx) hs)
      (sq_pos_of_pos (htv y hy)) (pow_le_pow_left₀ (htv y hy).le (sub_le_sub_left hxy t) _)
  · exact div_nonneg (hpos _ (harg _ (left_mem_Icc.mpr (half_le_self hu.le)))).le
      (sq_nonneg _)

/-- The decay in `Law` is given for the sum on `[2,∞)`. For an odd child
we can also meet arguments in `[1,2)`, where the function `g` is constant. -/
lemma child_decay (hl : Harm.Law f g) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Bool) (s : ℝ), low b ≤ s → hg f g (!b) s ≤ C / s^k := by
  obtain ⟨C, hC, hD⟩ := hl.decay k
  refine ⟨C + 2^k, by positivity, ?_⟩
  intro b s hs
  by_cases h2 : 2 ≤ s
  · have h1 : 1 ≤ s := by linarith
    have hsum : hg f g (!b) s ≤ f s + g s := by
      cases b
      · exact le_add_of_nonneg_right (hl.gpos s h1).le
      · exact le_add_of_nonneg_left (hl.fpos s h2).le
    exact hsum.trans ((hD s h2).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
  · cases b
    · exact (h2 hs).elim
    · change 1 ≤ s at hs
      change g s ≤ _
      have hs0 : 0 < s := by linarith
      rw [hl.g3 s hs (by linarith), le_div_iff₀ (pow_pos hs0 _), one_mul]
      exact (pow_le_pow_left₀ hs0.le (le_of_not_ge h2) k).trans (le_add_of_nonneg_left hC.le)

/-- At the right endpoint, `t-u ≥ t/2` controls both the denominator
and the loss from shifting the argument from `t/u` to `t/u - 1`. -/
lemma weight_decay (hl : Harm.Law f g) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (b : Bool) (t u : ℝ), 0 < u → u ≤ cap b t →
      weight f g b t u ≤ D * (u/t)^k / t^2 := by
  obtain ⟨C, hC, hD⟩ := child_decay hl k
  refine ⟨4 * (C * 2^k), by positivity, ?_⟩
  intro b t u hu hc
  have h2 := double_le hu hc
  have ht : 0 < t := by linarith
  have hs : 2 ≤ t/u := (le_div_iff₀ hu).mpr h2
  have hnum : hg f g (!b) (t/u-1) ≤ C * 2^k * (u/t)^k := calc
    _ ≤ C / (t/u-1)^k := hD b _ (child_lower hu hc)
    _ ≤ C * 2^k / (t/u)^k := Harm.LawAux.shift_bound hC.le hs k
    _ = _ := by rw [div_eq_mul_inv (C * 2^k), ← inv_pow, inv_div]
  have hden : (t/2)^2 ≤ (t-u)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    weight f g b t u ≤ (C * 2^k * (u/t)^k) / (t/2)^2 :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = _ := by ring

end BlockAux

/-- Uniform approximation by a prime sum. Use one extra power of decay
so the endpoint cost `1/u` from `dyadic_mert` becomes `1/t`. -/
theorem block_approx {f g : ℝ → ℝ} (hl : Harm.Law f g) (hm : MonoMert) : BlockApprox f g := by
  intro k _
  obtain ⟨M, hM, hquad⟩ := BlockAux.dyadic_mert hm
  obtain ⟨D, hD, hdec⟩ := BlockAux.weight_decay hl (k+1)
  refine ⟨max 1 (M*D), le_max_left _ _, ?_⟩
  intro b t u hu hc
  have ht : 0 < t := by linarith [BlockAux.double_le hu hc]
  obtain ⟨hcont, hmono, hpos⟩ := BlockAux.weight_props hl hu hc
  rw [BlockAux.weight_sum]
  refine (hquad u hu _ hcont hmono hpos).trans ?_
  calc
    M * BlockAux.weight f g b t u / u ≤ M * (D * (u/t)^(k+1) / t^2) / u :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hdec b t u hu hc) hM.le) hu.le
    _ = M * D * (u/t)^k / t^3 := by rw [pow_succ]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

end E970.Tree
