import Submission.Design
import Submission.NearGeomGuarded

/-! # Equal-key loops and degree costs for near stage pairs

The counts are for actual ordered edges. The clipped hidden interval at stage
`s` has length at most `m s`, including at startup. The table charge is used
only for asymptotics, not for the geometric bounds.
-/

noncomputable section
namespace Erdos66.Assembly.Design
open Filter Finset Schedule
open scoped Topology

variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

/-- The two clipped key cuts can only shorten the aligned active window. -/
theorem hiddenWidth_le {s j : ℕ} (hs : s ≤ j) :
    W.lay.highEd s - W.lay.lowEd s ≤ W.S.W.m j := by
  apply le_trans _ (W.S.W.length_mono hs)
  change max (W.S.W.b s + 1) (s + 1 - 1) - min (s + 1) (W.S.W.b s + 1 + 1) ≤ W.S.W.m s
  have := W.S.W.cut s
  omega

/-- No range restriction on the target, and not even a lower bound on `s`.
The local guarded-cell estimate already counts loops with multiplicity of
ordered integer pairs, not just distinct keys. -/
theorem near_pair_loops_le {j s t n : ℕ} (hs : s ≤ j) (hne : W.lay.Near s t) :
    (W.lay.loops s t n).card ≤ 2 * 8 ^ W.S.W.m j :=
  (GuardedCell.near_loops_bound W.fam W.S.start Ladder.topEnd (W.S.occ 32) hne).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (W.hiddenWidth_le hs)))

/-- The full ordered pool may contain both an edge and its reverse. Add the
left and right incidence counts rather than assuming an orientation. The same
bound holds on every subpool (in particular the nonloop bad edges). -/
theorem near_pair_degree_le {j s t n : ℕ} (hs : s ≤ j) (ht : t ≤ j) (hne : W.lay.Near s t)
    {X : Finset (ℕ × ℕ)} (hX : X ⊆ W.lay.edges s t n) (v : Geom.Layout.Key) :
    (W.lay.incidences s t X v).card ≤ 2 * 4 ^ W.S.W.m j := by
  classical
  let Y := W.lay.edges s t n
  let A := Y.filter fun z => W.lay.keyAt s z.1 = v
  let B := Y.filter fun z => W.lay.keyAt t z.2 = v
  have hd := GuardedCell.near_cellDegree W.fam W.S.start Ladder.topEnd (W.S.occ 32)
  have hA : A.card ≤ 4 ^ W.S.W.m j := (Geom.Layout.left_degree hne hd v).trans
    (Nat.pow_le_pow_right (by decide) (W.hiddenWidth_le hs))
  have hB : B.card ≤ 4 ^ W.S.W.m j := (Geom.Layout.right_degree hne hd v).trans
    (Nat.pow_le_pow_right (by decide) (W.hiddenWidth_le ht))
  have sub : W.lay.incidences s t X v ⊆ A ∪ B := by
    intro z hz
    obtain ⟨hx, hl | hr⟩ := mem_filter.mp hz
    · exact mem_union_left _ (mem_filter.mpr ⟨hX hx, hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hX hx, hr⟩)
  calc
    _ ≤ (A ∪ B).card := card_le_card sub
    _ ≤ A.card + B.card := card_union_le ..
    _ ≤ _ := by omega

open Classical in
/-- The same ordered degree bound, stated with the global keys of the actual
endpoints so the stage equalities need not be rewritten by a pooling caller. -/
theorem near_pair_key_degree_le {j s t n : ℕ} (hs : s ≤ j) (ht : t ≤ j) (hne : W.lay.Near s t)
    {X : Finset (ℕ × ℕ)} (hX : X ⊆ W.lay.edges s t n) (v : Geom.Layout.Key) :
    (X.filter fun z => W.lay.key z.1 = v ∨ W.lay.key z.2 = v).card ≤ 2 * 4 ^ W.S.W.m j := by
  apply (card_le_card ?_).trans (W.near_pair_degree_le hs ht hne hX v)
  intro z hz
  obtain ⟨hx, hv⟩ := mem_filter.mp hz
  obtain ⟨_, h₁, h₂, _⟩ := W.lay.mem_edges.mp (hX hx)
  exact mem_filter.mpr ⟨hx, by simpa only [Geom.Layout.key, h₁, h₂] using hv⟩

/-- Pointwise comparison on the stage log scale. -/
theorem near_pair_loops_div_L_le {j s t n : ℕ} (hs : s ≤ j) (hne : W.lay.Near s t) :
    ((W.lay.loops s t n).card : ℝ) / W.S.L j ≤ 2 * (8 : ℝ) ^ W.S.W.m j / W.S.L j :=
  div_le_div_of_nonneg_right (by exact_mod_cast W.near_pair_loops_le (n := n) hs hne) (W.S.L_pos _).le

/-- A nonempty loop pool forces the target above the *unlagged* stage floor.
Below the floor the actual pool is empty, so no lower cutoff on `n` is needed
in the normalized estimate. -/
private theorem floor_of_loop {j s t n : ℕ} (hj : 2 ≤ j) (hs : j - 1 ≤ s)
    (hh : (W.lay.loops s t n).Nonempty) : W.S.B j ≤ n := by
  classical
  obtain ⟨⟨x,y⟩, hz⟩ := hh
  have he : (x,y) ∈ W.lay.edges s t n := (mem_filter.mp hz).1
  obtain ⟨hxy, hx, _⟩ := W.lay.mem_edges.mp he
  have ho : W.S.occ 32 x = s := hx
  have hb := ((W.S.occ_eq_iff').mp ho).1.resolve_left (by omega)
  exact (W.S.B_strict.monotone (show j ≤ s + 32 by omega)).trans
    (hb.trans ((Nat.le_add_right x y).trans_eq hxy))

/-- Uniform pointwise envelope for normalization by the actual `log n`, also
when `n = 0,1` (the numerator is then zero). -/
theorem near_pair_loops_div_log_le {j s t n : ℕ} (hj : 2 ≤ j) (hs₀ : j - 1 ≤ s)
    (hs : s ≤ j) (hne : W.lay.Near s t) :
    ((W.lay.loops s t n).card : ℝ) / Real.log n ≤ 2 * (8 : ℝ) ^ W.S.W.m j / W.S.L j := by
  by_cases h : (W.lay.loops s t n).Nonempty
  · have hl : W.S.L j ≤ Real.log n := Real.log_le_log (Nat.cast_pos.mpr (W.S.B_pos _))
      (Nat.cast_le.mpr (W.floor_of_loop hj hs₀ h))
    calc
      _ ≤ ((W.lay.loops s t n).card : ℝ) / W.S.L j :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (W.S.L_pos _) hl
      _ ≤ _ := W.near_pair_loops_div_L_le hs hne
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, zero_div]
    exact div_nonneg (by positivity) (W.S.L_pos _).le

variable (hchargeLoop : ∀ t K h R m : ℕ, (8 : ℝ) ^ m ≤ charge t K h R m)
include hchargeLoop

/-- Pay for any width in the finite table, with no monotonicity requirement on
`charge`. The first bound is the stage budget itself; the second is the log
scale divided by a tier tending to infinity. -/
theorem pow_eight_paid_of_le {j m : ℕ} (hm : m ≤ 3 * W.S.k j ^ 2) :
    (8 : ℝ) ^ m ≤ (j : ℝ) + W.S.A ∧ (8 : ℝ) ^ m ≤ W.S.L j / W.S.k j := by
  let cost := fun t m => charge t (2 ^ W.a t) (W.h t) (tierReserve W.a r t) m
  have paid : (8 : ℝ) ^ m ≤ tableBudget cost (W.S.k j) :=
    (hchargeLoop (W.S.k j) _ _ _ m).trans
      (tableBudget_spec (cost := cost) (Nat.le_succ _) hm)
  have money : tableBudget cost (W.S.k j) ≤ j + W.S.A :=
    (Nat.le_add_left ..).trans (W.S.money j)
  exact ⟨paid.trans (by exact_mod_cast money), paid.trans (W.S.cost_le j)⟩

/-- The actual stage width eventually fits the table. -/
theorem eventually_pow_eight_paid : ∀ᶠ j in atTop,
    (8 : ℝ) ^ W.S.W.m j ≤ (j : ℝ) + W.S.A ∧
      (8 : ℝ) ^ W.S.W.m j ≤ W.S.L j / W.S.k j := by
  have hk := (tendsto_natCast_atTop_atTop (R := ℝ)).comp W.S.W.divergent
  filter_upwards [W.S.W.divergent.eventually_ge_atTop 8,
    (Real.tendsto_log_atTop.comp hk).eventually_ge_atTop 8] with j hj hlog
  exact W.pow_eight_paid_of_le hchargeLoop (W.S.W.width_cap hj hlog)

/-- The loop envelope, with any fixed multiplicity (e.g. the number of stage
pairs), is negligible on the target log scale. -/
theorem tendsto_loop_envelope (C : ℝ) :
    Tendsto (fun j => C * (8 : ℝ) ^ W.S.W.m j / W.S.L j) atTop (𝓝 0) := by
  have hk : Tendsto (fun j => (W.S.k j : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp W.S.W.divergent
  have h : Tendsto (fun j => (8 : ℝ) ^ W.S.W.m j / W.S.L j) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun j => div_nonneg (by positivity) (W.S.L_pos j).le) _
      (hk.const_div_atTop 1)
    filter_upwards [W.eventually_pow_eight_paid hchargeLoop] with j hj
    rw [div_le_iff₀ (W.S.L_pos j), one_div, inv_mul_eq_div]
    exact hj.2
  simpa only [mul_zero, ← mul_div_assoc] using h.const_mul C

/-- One cutoff works for every target, even outside the stage block. In both
normalizations the numerator is the cardinality of the actual equal-key pool. -/
theorem near_pair_loops_small (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ s t n : ℕ,
    j - 1 ≤ s → s ≤ j → W.lay.Near s t →
    ((W.lay.loops s t n).card : ℝ) / W.S.L j < ε ∧
      ((W.lay.loops s t n).card : ℝ) / Real.log n < ε := by
  filter_upwards [(W.tendsto_loop_envelope hchargeLoop 2).eventually_lt_const hε,
    eventually_ge_atTop 2] with j hj hj₂
  intro s t n hs₀ hs hne
  exact ⟨(W.near_pair_loops_div_L_le hs hne).trans_lt hj,
    (W.near_pair_loops_div_log_le hj₂ hs₀ hs hne).trans_lt hj⟩

/-- The stage-normalized actual count tends to zero along arbitrary choices of
stage pairs and targets. There is no lower bound on `s`, `t` or `n`. -/
theorem tendsto_near_pair_loops_div_L {ι : Type*} {l : Filter ι} {j s t n : ι → ℕ}
    (hj : Tendsto j l atTop) (hp : ∀ᶠ i in l, s i ≤ j i ∧ W.lay.Near (s i) (t i)) :
    Tendsto (fun i => ((W.lay.loops (s i) (t i) (n i)).card : ℝ) / W.S.L (j i)) l (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun i => div_nonneg (Nat.cast_nonneg _) (W.S.L_pos _).le) _
    ((W.tendsto_loop_envelope hchargeLoop 2).comp hj)
  exact hp.mono fun _ h => W.near_pair_loops_div_L_le h.1 h.2

/-- Sequence/filter form for actual target-dependent choices of stages. It is
only the block index `j` that is required to diverge, not the target `n`. -/
theorem tendsto_near_pair_loops_div_log {ι : Type*} {l : Filter ι} {j s t n : ι → ℕ}
    (hj : Tendsto j l atTop)
    (hp : ∀ᶠ i in l, j i - 1 ≤ s i ∧ s i ≤ j i ∧ W.lay.Near (s i) (t i)) :
    Tendsto (fun i => ((W.lay.loops (s i) (t i) (n i)).card : ℝ) / Real.log (n i)) l (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun i => div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) _
    ((W.tendsto_loop_envelope hchargeLoop 2).comp hj)
  filter_upwards [hj.eventually_ge_atTop 2, hp] with i hji hi
  exact W.near_pair_loops_div_log_le hji hi.1 hi.2.1 hi.2.2

/-- Any fixed coefficient multiplying the per-pair degree is subexponential
on the block log scale. In fact it is eventually at most `α * L j`. -/
theorem degree_cost_subexp (C α : ℝ) (hα : 0 < α) : ∀ᶠ j in atTop,
    C * (4 : ℝ) ^ W.S.W.m j ≤ Real.exp (α * W.S.L j) := by
  filter_upwards [(W.tendsto_loop_envelope hchargeLoop |C|).eventually_lt_const hα] with j hj
  calc
    _ ≤ |C| * (8 : ℝ) ^ W.S.W.m j := mul_le_mul (le_abs_self _)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (abs_nonneg _)
    _ ≤ α * W.S.L j := ((div_lt_iff₀ (W.S.L_pos j)).mp hj).le
    _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

/-- `bad_colors` in the form needed for a degree sum over a bounded number
of stage pairs. Choose e.g. `C = 50`; the bound is uniform over the actual
degree parameter `d`, hence also over all representative targets. -/
theorem bad_colors (C : ℕ) (α : ℝ) (hα : 0 < α) : ∀ᶠ j in atTop, ∀ d : ℕ,
    d ≤ C * 4 ^ W.S.W.m j → ((2 * d + 1 : ℕ) : ℝ) ≤ Real.exp (α * W.S.L j) := by
  filter_upwards [W.degree_cost_subexp hchargeLoop (↑(2 * C + 1 : ℕ)) α hα] with j hj
  intro d hd
  apply le_trans _ hj
  exact_mod_cast (calc
    2 * d + 1 ≤ 2 * (C * 4 ^ W.S.W.m j) + 4 ^ W.S.W.m j := by
      have : 0 < (4 : ℕ) ^ W.S.W.m j := by positivity
      omega
    _ = (2 * C + 1) * 4 ^ W.S.W.m j := by ring)

end Erdos66.Assembly.Design
