import Submission.Chart
import Submission.MacroActivity

/-!
# Macro-key Bernoulli probabilities for the disjoint-support chart

The per-slot density is the fraction of the alphabet with a label. For each physical
key, the activity compensates by the reciprocal of the product density. An unused key
is assigned zero mass: thus maximum activity estimates need only be verified on real
integer fibres, even if a graph uses a larger convenient ambient key set.
-/

namespace Erdos66.Roll.Activity
open Filter Finset Real
open scoped Topology
open Erdos66.MacroActivity

/-- Label-bearing physical digits. -/
def live (s : Slot) : Finset ℕ := (range s.r).filter (fun j ↦ (s.lab j).isSome)
/-- Valid fraction of a full slot. -/
noncomputable def delta (s : Slot) : ℝ := (live s).card / (s.r : ℝ)
/-- Product density, constant on a whole scale. -/
noncomputable def density (c : Chart) (i : ℕ) : ℝ := ∏ j ∈ c.active i, delta (c.slot j)
/-- The largest place contributing a local slot constraint at scale `i`. -/
def period (c : Chart) (i : ℕ) : ℕ := c.place (c.hi i)
/-- Base argument at which the profile is frozen. -/
def pointBase (c : Chart) (n : ℕ) : ℕ := base (period c (c.stage n)) n
/-- The reciprocal-density-corrected activity before clamping. -/
noncomputable def raw (c : Chart) (ρ : ℕ → ℝ) (k : Key) : ℝ :=
  ρ (k.top * period c k.i) / density c k.i
/-- Bounded Bernoulli parameter, zeroed outside the key space actually met by natural numbers. -/
noncomputable def prob (c : Chart) (ρ : ℕ → ℝ) (k : Key) : ℝ :=
  open Classical in if ∃ n, c.inFiber k n then min 1 (max 0 (raw c ρ k)) else 0

theorem delta_nonneg (s : Slot) : 0 ≤ delta s := by unfold delta; positivity
theorem delta_le_one (s : Slot) : delta s ≤ 1 := by
  apply (div_le_one (by exact_mod_cast s.pos)).mpr
  exact_mod_cast (show (live s).card ≤ s.r by simpa [live] using Finset.card_filter_le (range s.r) _)
theorem delta_pos {s : Slot} (h : (live s).Nonempty) : 0 < delta s :=
  div_pos (by exact_mod_cast h.card_pos) (by exact_mod_cast s.pos)
theorem density_nonneg (c : Chart) (i : ℕ) : 0 ≤ density c i := prod_nonneg (fun _ _ ↦ delta_nonneg _)
theorem density_pos {c : Chart} {i : ℕ} (h : ∀ j ∈ c.active i, (live (c.slot j)).Nonempty) :
    0 < density c i := prod_pos (fun j hj ↦ delta_pos (h j hj))
theorem period_pos (c : Chart) (i : ℕ) : 0 < period c i := c.place_pos _

theorem live_of_mem_fiber {c : Chart} {k : Key} {a : ℕ} (h : c.inFiber k a)
    {j : ℕ} (hj : j ∈ c.active k.i) : (live (c.slot j)).Nonempty := by
  have hsa := c.stage_of_mem_fiber h
  have hv := (c.key_eq_some.mp h).1.2
  rw [hsa] at hv
  exact ⟨_, Finset.mem_filter.2 ⟨mem_range.2 (c.digit_lt a j), hv j hj⟩⟩

theorem period_mul_top_eq {c : Chart} {k : Key} {a : ℕ} (h : c.inFiber k a) :
    k.top * period c k.i = pointBase c a := by
  rw [← (c.key_eq_some.mp h).2]; rfl

theorem raw_atKey (c : Chart) (ρ : ℕ → ℝ) (i a : ℕ) :
    raw c ρ (c.keyAt i a) = intensity ρ (period c i) (density c i)⁻¹ a := by
  simp [raw, intensity, base, period, div_eq_mul_inv]

theorem raw_fiber {c : Chart} {k : Key} {a : ℕ} (h : c.inFiber k a) (ρ : ℕ → ℝ) :
    raw c ρ k = intensity ρ (period c k.i) (density c k.i)⁻¹ a := by
  rw [← (c.key_eq_some.mp h).2]; exact raw_atKey c ρ (c.stage a) a

theorem prob_mem_Icc (c : Chart) (ρ : ℕ → ℝ) (k : Key) : prob c ρ k ∈ Set.Icc 0 1 := by
  unfold prob
  split_ifs <;> simp

theorem prob_le_raw {c : Chart} {k : Key} (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n) : prob c ρ k ≤ raw c ρ k := by
  have hr : 0 ≤ raw c ρ k := div_nonneg (hρ _) (density_nonneg ..)
  unfold prob; split_ifs
  · exact (min_le_right ..).trans (max_le hr le_rfl)
  · exact hr

theorem prob_eq_raw {c : Chart} {k : Key} {ρ : ℕ → ℝ} (hn : ∃ n, c.inFiber k n)
    (h0 : 0 ≤ raw c ρ k) (h1 : raw c ρ k ≤ 1) : prob c ρ k = raw c ρ k := by
  simp [prob,hn,max_eq_right h0,min_eq_right h1]

/-- The reciprocal density of a scale is bounded by the square root of its period if
there are at least `√radix` live digits per active slot. The hypothesis holds for
a buffered chart containing even one full parabola with a puncture patched. -/
theorem inv_density_le_sqrt_period {c : Chart} {i : ℕ}
    (h : ∀ j ∈ c.active i, (c.slot j).r ≤ (live (c.slot j)).card ^ 2) :
    (density c i)⁻¹ ≤ √(period c i : ℝ) := by
  have h1 (j : ℕ) (hj : j ∈ c.active i) : (delta (c.slot j))⁻¹ ≤ √((c.slot j).r:ℝ) := by
    let r : ℝ := (c.slot j).r
    let a : ℝ := (live (c.slot j)).card
    have hr : 0 < r := by dsimp [r]; exact_mod_cast (c.slot j).pos
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hh : r ≤ a^2 := by dsimp [r,a]; exact_mod_cast h j hj
    have hb : 0 < a := by by_contra! e; have : a = 0 := le_antisymm e ha; nlinarith
    have hc : √r ≤ a := (Real.sqrt_le_iff).2 ⟨ha,hh⟩
    change (a / r)⁻¹ ≤ √r
    rw [inv_div, div_le_iff₀ hb]
    calc r = √r * √r := (Real.mul_self_sqrt hr.le).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  rw [density, ← Finset.prod_inv_distrib, ← Finset.prod_pow]
  have hb : ∏ j ∈ c.active i, (delta (c.slot j))⁻¹ ^ 2 ≤ ∏ j ∈ c.active i, ((c.slot j).r:ℝ) := by
    apply Finset.prod_le_prod
    · intro _ _; positivity
    · intro j hj
      calc _ ≤ √((c.slot j).r:ℝ)^2 := by gcongr; exacts [inv_nonneg.mpr (delta_nonneg _), h1 j hj]
           _ = _ := Real.sq_sqrt (Nat.cast_nonneg _)
  refine hb.trans ?_
  have hsub : c.active i ⊆ range (c.hi i) := fun j hj ↦ mem_range.mpr (mem_Ico.mp hj).2
  have hn : ∏ j ∈ c.active i, (c.slot j).r ≤ period c i :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub (fun j _ _ ↦ (c.slot j).pos)
  exact_mod_cast hn

/-- Activity and exact unclamping on a representative, under explicit reserve/cutoff
bounds. Common sparse-neighbour estimates can use the second conjunct directly. -/
theorem sparse_prob_at {c : Chart} {k : Key} {a : ℕ} (ha : c.inFiber k a) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hcnt : ∀ j ∈ c.active k.i, (c.slot j).r ≤ (live (c.slot j)).card ^ 2)
    (hper : (period c k.i : ℝ) ≤ (a:ℝ) * Real.exp (-R)) (hpa : 2 * period c k.i ≤ a)
    (hbound : ρ (pointBase c a) ≤ B * shape (pointBase c a))
    (hov : 2 * B * √(Real.log a) ≤ Real.exp (R/8)) :
    prob c ρ k = raw c ρ k ∧ prob c ρ k ≤ Real.exp (-R/4) := by
  rw [show pointBase c a = base (period c k.i) a by simp only [pointBase,c.stage_of_mem_fiber ha]] at hbound
  have hA := inv_density_le_sqrt_period hcnt
  have hem : 1 ≤ Real.exp (R/8) := Real.one_le_exp (by linarith)
  have hh := intensity_le_reserve (hP := period_pos c k.i) hpa (inv_nonneg.mpr (density_nonneg c k.i)) hB hbound hper
    (hA.trans <| le_mul_of_one_le_right (Real.sqrt_nonneg _) hem) hov
  rw [← raw_fiber ha ρ] at hh
  have hun : prob c ρ k = raw c ρ k := prob_eq_raw ⟨a,ha⟩ (div_nonneg (hρ _) (density_nonneg ..))
    (hh.trans <| Real.exp_le_one_iff.mpr (by linarith))
  exact ⟨hun,hun ▸ hh⟩

/-- Pointwise weight used in fictitiously independent marginals. -/
noncomputable def pointWeight (c : Chart) (ρ : ℕ → ℝ) (a : ℕ) : ℝ :=
  (c.key a).elim 0 (prob c ρ)

/-- Deterministic normalized digit mask. This is a periodic function in its second
argument; multiplying it by the cell-frozen profile gives the acceptance marginal. -/
noncomputable def mask (c : Chart) (i a : ℕ) : ℝ :=
  open Classical in if c.validAt i a then (density c i)⁻¹ else 0

theorem pointWeight_eq {c : Chart} {a : ℕ} (ha : 0 < a) {ρ : ℕ → ℝ}
    (h01 : ∀ k, c.inFiber k a → raw c ρ k ∈ Set.Icc 0 1) :
    pointWeight c ρ a = ρ (pointBase c a) * mask c (c.stage a) a := by
  classical
  by_cases hv : c.validAt (c.stage a) a
  · let k := c.keyAt (c.stage a) a
    have hk : c.inFiber k a := c.key_eq_some.2 ⟨⟨ha,hv⟩, rfl⟩
    have h01' := h01 k hk
    change c.key a = some k at hk
    simp only [pointWeight, hk, Option.elim_some, mask, hv, if_true]
    rw [prob_eq_raw ⟨a,hk⟩ h01'.1 h01'.2, raw_atKey]
    rfl
  · have hn : ¬c.support a := fun h ↦ hv h.2
    simp [pointWeight, Chart.key, mask, hn, hv]

/-- Stage-relative period decay implies point-relative period decay throughout the
entire stage, not merely at the place-value endpoints. -/
theorem period_div_point_tendsto (c : Chart)
    (h : Tendsto (fun i ↦ (period c i:ℝ) / c.place i) atTop (𝓝 0)) :
    Tendsto (fun a ↦ (period c (c.stage a):ℝ) / a) atTop (𝓝 0) := by
  apply (tendsto_const_nhds (x:=(0:ℝ))).squeeze' (h.comp c.tendsto_stage)
  · filter_upwards with x; positivity
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with a ha
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast c.place_pos _) (by exact_mod_cast c.place_stage_le ha)

theorem pointBase_ratio {c : Chart}
    (h : Tendsto (fun i ↦ (period c i:ℝ)/(c.place i:ℝ)) atTop (𝓝 0))
    {ρ : ℕ → ℝ} {v : ℝ} (hv : v ≠ 0)
    (hρ : Tendsto (fun a ↦ ρ a / shape a) atTop (𝓝 v)) :
    Tendsto (fun a ↦ ρ (pointBase c a)/ρ a) atTop (𝓝 1) := by
  exact frozen_ratio (Eventually.of_forall fun a ↦ period_pos c (c.stage a))
    (period_div_point_tendsto c h) hv hρ

/-- Every fixed eventual singleton bound applies simultaneously throughout the two
near stages used at a target `n`. For `h` e.g. take an eventual profile-ratio bound.
This needs no constraints on the ratio between successive place values. -/
theorem near_everywhere {c : Chart} {P : ℕ → Prop} (h : ∀ᶠ a in atTop, P a) :
    ∀ᶠ n in atTop, ∀ a ≥ c.place (c.stage n-1), P a := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  filter_upwards [c.tendsto_stage.eventually_ge_atTop (M+1)] with n hn a ha
  exact hM _ (((show M ≤ c.stage n - 1 by omega).trans (c.strictMono_place.id_le _)).trans ha)

end Erdos66.Roll.Activity
