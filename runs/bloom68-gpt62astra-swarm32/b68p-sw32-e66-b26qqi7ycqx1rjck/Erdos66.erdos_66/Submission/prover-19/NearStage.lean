import Submission.NearStageUnion
import Submission.NearGraph
import Submission.StageBudget11

/-! # Simultaneous near-row estimates

The degree gate is indexed only by the coarse graph, while the gated score is union-bounded
on the compressed array of edge weights. All inputs of `dev_summable` are deterministic.
-/
namespace Erdos66.NearStage
open Filter Finset MeasureTheory Roll
open scoped Topology
noncomputable section

variable (c : Chart) (q : Key → unitInterval) (V : ℕ → Finset Key)
    (row : ∀ k, ℕ → V k → V k → ℝ) (W : ℕ → ℝ)

/-- The finite family of distinct fine row shapes actually queried by the stage. -/
def shapes (k : ℕ) : Finset (V k → V k → ℝ) := (c.window k).image (row k)

/-- A correct branch signature need not encode the edge matrix injectively. -/
theorem card_image_le_of_refines {I Sig R : Type*} [DecidableEq Sig] [DecidableEq R]
    (s : Finset I) (r : I → R) (σ : I → Sig) (h : ∀ i ∈ s, ∀ j ∈ s, σ i = σ j → r i = r j) :
    (s.image r).card ≤ (s.image σ).card := by
  classical
  let inv (a : s.image r) : I := Classical.choose (mem_image.mp a.2)
  have hi (a : s.image r) : inv a ∈ s ∧ r (inv a) = a := Classical.choose_spec (mem_image.mp a.2)
  let f (a : s.image r) : s.image σ := ⟨σ (inv a), mem_image_of_mem σ (hi a).1⟩
  apply card_le_card_of_injective (f := f)
  intro a b hab
  have he : σ (inv a) = σ (inv b) := congrArg Subtype.val hab
  exact Subtype.ext ((hi a).2.symm.trans ((h _ (hi a).1 _ (hi b).1 he).trans (hi b).2))

/-- Entropy budget for whole fine rows at each stage. -/
structure Fine : Prop where
  bound : ∃ H : ℕ → ℝ, Tendsto (fun k ↦ H k / c.scale k) atTop (𝓝 0) ∧
    ∀ᶠ k in atTop, ((shapes c V row k).card : ℝ) ≤ Real.exp (H k)

/-- Elementary conversion from any explicit signature bound. -/
theorem Fine.of_signature {Z : ℕ → Type*} [∀ k, DecidableEq (Z k)] (sig : ∀ k, ℕ → Z k)
    (hg : ∀ᶠ k in atTop, ∀ n ∈ c.window k, ∀ n' ∈ c.window k, sig k n = sig k n' → row k n = row k n')
    (H : ℕ → ℝ) (hH : Tendsto (fun k ↦ H k / c.scale k) atTop (𝓝 0))
    (hn : ∀ᶠ k in atTop, (((c.window k).image (sig k)).card : ℝ) ≤ Real.exp (H k)) : Fine c V row := by
  refine ⟨H, hH, ?_⟩
  filter_upwards [hg,hn] with k hg hn
  exact (Nat.cast_le.mpr (card_image_le_of_refines (c.window k) (row k) (sig k) hg)).trans hn

/-- Bounds on the deterministic weight and the two linear expectations. Only the heavy
mass is required to withstand tilting by the growing weight cap. -/
structure Rows (b : ℝ) : Prop where
  diag : ∀ᶠ k in atTop, ∀ n ∈ c.window k, ∀ i, row k n i i = 0
  nonneg : ∀ᶠ k in atTop, ∀ n ∈ c.window k, ∀ i j, 0 ≤ row k n i j
  cap : ∀ᶠ k in atTop, ∀ n ∈ c.window k, ∀ i j, row k n i j ≤ W k
  mean : ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop, ∀ n ∈ c.window k,
    CutMasks.form (row k n) (fun i : V k ↦ (q i : ℝ)) ≤ C * c.scale k
  heavy : ∀ A > (0:ℝ), ∀ h > (0:ℝ), ∀ᶠ k in atTop, ∀ n ∈ c.window k,
    CutMasks.form (NearUniform.heavy b (row k n)) (fun i : V k ↦ (q i : ℝ)) * Real.exp (A * W k) ≤ h * c.scale k

/-- Coarse target controls, paired with the two scale estimates for degree activation. -/
structure Coarse (Ctx : ℕ → Type*) where
  D : ∀ k, NearCover.Data ℕ Key (Ctx k)
  degree : ℕ → ℝ
  pmax : ℕ → ℝ
  step : ℕ → ℝ
  super : StageBudget.Superlog step
  nonneg : ∀ᶠ k in atTop, 0 ≤ degree k ∧ 0 ≤ pmax k
  controls : ∀ᶠ k in atTop, NearCover.Controls (D k) (c.window k) (V k) (row k)
    (fun u ↦ (q u : ℝ)) (degree k) (pmax k)
  rate : ∃ C g : ℝ, 0 < g ∧ ∀ᶠ k in atTop,
    ((D k).codes.card : ℝ) * (V k).card ≤ Real.exp (C * step k) ∧
    degree k * pmax k ≤ Real.exp (-g * step k)
  sparse : ∀ A > (0:ℝ), Tendsto (fun k ↦ (degree k * pmax k) * Real.exp (A * W k)) atTop (𝓝 0)

/-- All near off-diagonal graph deviations, uniformly in the stage and centered at the
independent-endpoint row mean, have summable stage probability. -/
theorem dev_summable {Ctx : ℕ → Type*} {b : ℝ} (hb : 0 ≤ b) (hL : StageBudget.Superlog c.scale)
    (co : Coarse c q V row W Ctx) (fi : Fine c V row) (rs : Rows c q V row W b) {ε : ℝ} (hε : 0 < ε) :
    Summable fun k ↦ (Roll.Chart.maskLaw q).real
      (⋃ n ∈ c.window k, NearGraph.dev q (V k) (row k n) (ε * c.scale k)) := by
  obtain ⟨C,g,hg,hcg⟩ := co.rate
  obtain ⟨m,hm,hgate⟩ := StageBudget.exists_fixed_gate C hg
  obtain ⟨B,hB,hmn⟩ := rs.mean
  obtain ⟨T,hT,δ,hδ,a,ha,hrow⟩ := NearGraph.uniform_row hε hB hm hb
  let A := (m : ℝ) * (4*T)
  have hA : 0 < A := by dsimp [A]; positivity
  let τ := (1/2) * T * ε
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have h₀ : Summable (fun k ↦ Real.exp (-(co.step k))) := by simpa using co.super.summable_exp (δ:=1) one_pos
  obtain ⟨H,hH,hcount⟩ := fi.bound
  have hs : Summable (fun k ↦ ((shapes c V row k).card : ℝ) * (2 * Real.exp (-τ * c.scale k))) :=
    StageBudget.summable_fine hL hτ zero_le_two (.of_forall fun k ↦ ⟨by positivity,by positivity⟩)
      hcount hH (.of_forall fun _ ↦ le_rfl)
  apply (h₀.add hs).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [co.super.pos,hcg,co.nonneg,co.controls,rs.diag,rs.nonneg,rs.cap,hmn,
    (co.sparse A hA).eventually_lt_const hδ,rs.heavy A hA a ha] with k hpos hcg' hdp hc hd hw hcap hmn' hδ' hh
  rw [Real.norm_of_nonneg measureReal_nonneg]
  let F := (co.D k).fail (V k) m
  let E (n : ℕ) := NearGraph.dev q (V k) (row k n) (ε*c.scale k)
  have hF : (Roll.Chart.maskLaw q).real F ≤ Real.exp (-(co.step k)) :=
    (hc.measure_le (Roll.Chart.maskLaw_bits_indep q) (Roll.Chart.measureReal_bitEvent q) m hdp.1 hdp.2).trans
      (hgate hpos.le hcg'.1 (mul_nonneg hdp.1 hdp.2) hcg'.2)
  have hE (n : ℕ) (hn : n ∈ c.window k) : (Roll.Chart.maskLaw q).real (E n \ F) ≤ 2 * Real.exp (-τ * c.scale k) := by
    exact hrow q (V k) (row k n) F (c.scale k) (W k) _ (hd n hn) (hw n hn) (hcap n hn)
      (fun i ↦ hc.nbrMass_le hn i hdp.2) (fun _ hω j ↦ hc.gate hn hω j) (c.scale_nonneg k)
      (hmn' n hn) hδ'.le (hh n hn)
  exact (NearStageUnion.stage_le (c.window k) (row k) F E E
    (fun _ _ ↦ Set.subset_union_left) (by intro n _ n' _ e; simp only [E,e]) hE).trans (add_le_add hF le_rfl)

end
end Erdos66.NearStage
