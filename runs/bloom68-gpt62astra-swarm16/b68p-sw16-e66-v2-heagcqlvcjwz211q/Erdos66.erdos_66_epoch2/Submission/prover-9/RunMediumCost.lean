import Submission.FarMedium
import Submission.E66WorldLaw
import Submission.RunWorld
import Submission.FarRank

/-! # The deterministic medium graph of a scheduled world

The run pays the slot costs at its own stages.  The capped canonical activation
probability needs only an upper bound, so no cap-inactivity hypothesis is required.
-/

namespace Erdos66.FinalFar

open Filter Finset

variable {extra : ℕ → ℕ}

private theorem slot_budget (R : RunBudgets.Scheduled extra) :
    FarBudget.SlotBudget R.G (FarMedium.K R.world) (FarMedium.T R.world) := by
  refine ⟨1, le_rfl, ?_⟩
  filter_upwards [RunBudgets.mixed_charges R] with k hk
  obtain ⟨hcost, hK, _, _⟩ := hk k (Nat.div_le_self k 2)
  rw [one_mul]
  apply max_le hK
  change Real.log (24 * (R.D k).t : ℝ) ≤ _
  have ht := (R.D k).ht
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (24 * (R.D k).t : ℝ))
  have h₀ := Nat.cast_nonneg (α := ℝ) (R.D k).t
  apply le_trans _ hcost
  nlinarith only [hlog, h₀, mul_nonneg h₀ (Real.log_natCast_nonneg (R.D k).K)]

private theorem canonical_marginal (W : World) : FarMedium.Marginal W Density.arcsine W.q := by
  refine ⟨?_, fun v ↦ (W.q_mem v).1, FarMarginal.hq_of_canonical W W.q Density.arcsine ?_⟩
  · intro x
    have hs : 0 < Real.sqrt ((x : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    calc
      _ ≤ Density.arcsine x * Real.sqrt ((x : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Density.arcsine_pos x).le
      _ ≤ 1 := (le_div_iff₀ hs).mp (Density.arcsine_le x)
  · intro v _
    simp only [World.q, World.uncapped, World.wanted, World.tileBase, Density.weight, mul_assoc]

/-- The canonical graph summary holds on every sufficiently late slab `[N, 2*N]`. -/
theorem medium_summary_atTop (R : RunBudgets.Scheduled extra) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, N ≤ n → n ≤ 2 * N →
      FarMedium.Summary R.world R.G N n R.world.q :=
  FarMedium.eventually_summary R.world R.G ⟨R.world_p, R.world_lo, R.world_hi⟩
    (by norm_num) R.geometry_budget R.local_good (slot_budget R) (canonical_marginal R.world)

/-- Dyadic, half-open version of `medium_summary_atTop`. -/
theorem medium_summary (R : RunBudgets.Scheduled extra) :
    ∀ᶠ b : ℕ in atTop, ∀ n : ℕ, 2 ^ b ≤ n → n < 2 ^ (b + 1) →
      FarMedium.Summary R.world R.G (2 ^ b) n R.world.q := by
  have hp : Tendsto (fun b : ℕ ↦ (2 : ℕ) ^ b) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hp.eventually (medium_summary_atTop R)] with b hb n hlo hhi
  exact hb n hlo (by simpa only [pow_succ'] using hhi.le)

/-- Both contexts of an edge already belong to the finite frame set at the top of the slab. -/
theorem medium_in_frames {C : ℝ} (W : World) (G : Schedule.Geometry C) {N n : ℕ}
    (hn : n ≤ 2 * N) {e : Window.Raw × Window.Raw} (he : e ∈ FarMedium.edges W G N n) :
    e.1 ∈ W.layout.frames (2 * N) ∧ e.2 ∈ W.layout.frames (2 * N) := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp he
  have hx' := FarSupport.mem_candidates.mp ((FarMedium.mem_inputs W G).mp hx).1
  exact ⟨W.layout.ctx_mem_frames hx'.1 (hx'.2.1.le.trans hn),
    W.layout.ctx_mem_frames (Nat.sub_pos_of_lt hx'.2.1) ((Nat.sub_le n x).trans hn)⟩

/-- Era separation across all pairs of edges makes the two vertex sets disjoint. -/
theorem disjoint_images {C : ℝ} {W : World} {G : Schedule.Geometry C} {N n : ℕ}
    {q : Window.Raw → ℝ} (S : FarMedium.Summary W G N n q) :
    Disjoint ((FarMedium.edges W G N n).image Prod.fst) ((FarMedium.edges W G N n).image Prod.snd) := by
  refine Finset.disjoint_left.mpr fun _ hl hr ↦ ?_
  obtain ⟨e, he, hl⟩ := mem_image.mp hl
  obtain ⟨e', he', hr⟩ := mem_image.mp hr
  exact (S.separate e he e' he').ne (congrArg Window.Raw.era (hl.trans hr.symm))

/-- All three deterministic dyadic graph hypotheses, in terms of the normalized rank. -/
theorem hgraph (R : RunBudgets.Scheduled extra) :
    ∀ᶠ b : ℕ in atTop, ∀ n : ℕ, 2 ^ b ≤ n → n < 2 ^ (b + 1) →
      let E := FarMedium.edges R.world R.G (2 ^ b) n
      let V := R.world.layout.frames (2 ^ (b + 1))
      FarActivation.Small E R.world.q R.world.q (Real.exp (-(FarRank.delta R b * b))) ∧
        Disjoint (E.image Prod.fst) (E.image Prod.snd) ∧ E ⊆ V ×ˢ V := by
  filter_upwards [medium_summary R] with b hb n hlo hhi
  have S := hb n hlo hhi
  refine ⟨?_, disjoint_images S, ?_⟩
  · rw [FarRank.delta_norm]
    exact S.small
  · intro e he
    have hn : n ≤ 2 * 2 ^ b := by simpa only [pow_succ'] using hhi.le
    simpa only [mem_product, pow_succ'] using medium_in_frames R.world R.G hn he

end Erdos66.FinalFar
