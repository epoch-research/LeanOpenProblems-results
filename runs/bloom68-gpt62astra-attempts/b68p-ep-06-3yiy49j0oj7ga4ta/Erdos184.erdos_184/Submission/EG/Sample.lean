import Submission.EG.SampleUnion

/-!
# Sampling a hereditarily sparse expander

Retain each edge independently with probability `N^(-1/100)`. The tilt `-1`
for a cut and the tilt `log N / 200` for the edges on a vertex subset both give
failure probability at most `N^(-2w)`, where `w` is the size of the indexing
vertex subset. For cuts we index only by a smaller side. The sum of both families
of bounds over nonempty subsets is strictly less than one.
-/
namespace EG
open Filter

/-- There is slack between the expected expansion exponent `.97` and `.969`,
enough also to pay the cut's union-bound charge `2 log N` per vertex. -/
private theorem eventually_cut_margin : ∀ᶠ X : ℝ in atTop,
    X ^ ((969 : ℝ) / 1000) + 2 * Real.log X ≤ X ^ (-(1 : ℝ) / 100) * X ^ ((98 : ℝ) / 100) / 2 := by
  have hpow := (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 1000)).eventually_ge_atTop 4
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : 0 < (97 : ℝ) / 100)).bound
    (c := 1/8) (by norm_num)
  filter_upwards [hpow, hlog, eventually_ge_atTop (1 : ℝ)] with X hp hl hX
  have hpos : 0 < X := zero_lt_one.trans_le hX
  change ‖Real.log X‖ ≤ 1 / 8 * ‖X ^ ((97 : ℝ) / 100)‖ at hl
  rw [Real.norm_of_nonneg (Real.log_nonneg hX), Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)] at hl
  have hgain : 4 * X ^ ((969 : ℝ) / 1000) ≤ X ^ ((97 : ℝ) / 100) := calc
    _ ≤ X ^ ((1 : ℝ) / 1000) * X ^ ((969 : ℝ) / 1000) := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hpos.le _)
    _ = _ := by rw [← Real.rpow_add hpos]; norm_num
  rw [← Real.rpow_add hpos, show -(1 : ℝ) / 100 + 98 / 100 = 97 / 100 by norm_num]
  linarith only [hgain, hl]

private theorem dense_size_margin {w : ℕ} (hw : 640000 ≤ w) : 800 * (w : ℝ) ≤ (w : ℝ) ^ (2-eps) := by
  have hbig : (640000 : ℝ) ≤ w := by exact_mod_cast hw
  have hw1 : (1 : ℝ) ≤ w := by linarith only [hbig]
  have hfactor : (800 : ℝ) ≤ (w : ℝ) ^ (1 - eps) := calc
    _ ≤ Real.sqrt w := Real.le_sqrt_of_sq_le (by linarith only [hbig])
    _ = (w : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hw1 (by norm_num [eps])
  calc 800 * (w : ℝ) ≤ (w : ℝ) ^ (1-eps) * w := mul_le_mul_of_nonneg_right hfactor w.cast_nonneg
       _ = _ := by rw [← Real.rpow_add_one (by linarith only [hw1] : (w : ℝ) ≠ 0)]; congr 1; ring

private theorem dense_tilt_margin {X : ℝ} (hX : 1 ≤ X) :
    X ^ (-(1 : ℝ) / 100) * Real.exp (Real.log X / 200) * X ^ eps ≤ 1 := by
  have hpos : 0 < X := zero_lt_one.trans_le hX
  have htilt : Real.exp (Real.log X / 200) = X ^ ((1 : ℝ) / 200) := by
    rw [Real.rpow_def_of_pos hpos]; congr 1; ring
  rw [htilt, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
  exact Real.rpow_le_one_of_one_le_of_nonpos hX (by norm_num [eps])

private theorem budget_margin {X : ℝ} (hX : 4 ≤ X) : X * Real.exp (-(2 * Real.log X)) ≤ 1 / 4 := by
  have hpos : 0 < X := by linarith only [hX]
  calc X * Real.exp (-(2 * Real.log X)) = 1 / X := by
         rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hpos]; field_simp
       _ ≤ _ := one_div_le_one_div_of_le (by norm_num) hX

/-- The stronger sampling statement needs only an upper bound for the number of
vertices. Edges outside `U` do not affect its cuts or induced subgraphs. -/
theorem sample_expander_of_card_le : ∀ᶠ N : ℕ in atTop, ∀ (U : Finset ℕ) (E : Edges ℕ),
    U.card ≤ N → Expands E U ((N : ℝ) ^ ((98 : ℝ) / 100)) →
    ∃ R ⊆ E, Expands R U ((N : ℝ) ^ ((969 : ℝ) / 1000)) ∧ HerSparse R U 640000 := by
  have hlog : ∀ᶠ N : ℕ in atTop, 400 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 400
  filter_upwards [tendsto_natCast_atTop_atTop.eventually eventually_cut_margin, hlog,
    eventually_ge_atTop (4 : ℕ)] with N hgap hl hN
  intro U E hu hex
  let t := Real.log (N : ℝ) / 200
  let d := 2 * Real.log (N : ℝ)
  have ht : 2 ≤ t := by dsimp [t]; linarith only [hl]
  have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ N := by linarith only [h4]
  have hU : (U.card : ℝ) ≤ N := by exact_mod_cast hu
  have hmargin (w : ℕ) (hw : 640000 ≤ w) : d * w ≤ (t-1) * (w : ℝ) ^ (2-eps) := calc
    d * w = t / 2 * (800 * (w : ℝ)) := by dsimp [t, d]; ring
    _ ≤ _ := mul_le_mul (by linarith only [ht]) (dense_size_margin hw) (by positivity) (by linarith only [ht])
  exact Sampling.sample_of_margins E U (p := (N : ℝ) ^ (-(1 : ℝ) / 100)) (d := d)
    (Real.rpow_nonneg N.cast_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num))
    (show 0 ≤ t by linarith only [ht]) hU (by decide) hex hgap (dense_tilt_margin h1) hmargin
    ((mul_le_mul_of_nonneg_right hU (Real.exp_nonneg (-d))).trans (budget_margin h4))

/-- Sampling lemma for a working region: retain expansion while making the graph
hereditarily sparse above an absolute threshold. -/
theorem sample_expander : ∃ n0 : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (U : Finset ℕ) (E : Edges ℕ),
    U.card ≤ N → (N : ℝ) ^ ((998 : ℝ) / 1000) ≤ U.card → On E U →
    Expands E U ((N : ℝ) ^ ((98 : ℝ) / 100)) →
    ∃ R ⊆ E, Expands R U ((N : ℝ) ^ ((969 : ℝ) / 1000)) ∧ HerSparse R U n0 := by
  refine ⟨640000, ?_⟩
  filter_upwards [sample_expander_of_card_le] with N hN
  exact fun U E hu _ _ hex => hN U E hu hex

end EG
