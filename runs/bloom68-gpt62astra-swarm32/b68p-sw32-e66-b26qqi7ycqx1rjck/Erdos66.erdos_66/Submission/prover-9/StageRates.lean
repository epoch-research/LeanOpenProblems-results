import Submission.ChartPeriods
import Submission.LocalRates

/-! # Stage-uniform scalar and periodic bounds for the rolling chart -/

namespace Erdos66.WindowProduct
open Filter Finset Real
open scoped Topology

/-- Permitted error in the full cycle, at stage level `r`. -/
noncomputable def mainErr (r : ℕ) : ℝ := exp (((r:ℝ)+1)⁻¹)-1

/-- Permitted full-cycle marked weight, controlling even the exponential tilt by `2^D`.
This one tolerance is independent of the eventual fixed tilt used by the probability estimates. -/
noncomputable def markErr (r D : ℕ) : ℝ :=
  (exp (((r:ℝ)+1)⁻¹) * (((r:ℝ)+1)^2)⁻¹) / exp (((r:ℝ)+1) * (2:ℝ)^D)

theorem mainErr_nonneg (r : ℕ) : 0 ≤ mainErr r := by
  exact sub_nonneg.mpr (Real.one_le_exp (by positivity))

theorem markErr_pos (r D : ℕ) : 0 < markErr r D := by unfold markErr; positivity

theorem eta_le_one (l : ℕ) : eta l ≤ 1 := by
  unfold eta
  apply inv_le_one_of_one_le₀
  calc (1:ℝ) ≤ (l:ℝ)+2 := by linarith only [Nat.cast_nonneg (α:=ℝ) l]
    _ = ((l:ℝ)+2)*1 := by ring
    _ ≤ _ := by gcongr; linarith only [Nat.cast_nonneg (α:=ℝ) (maxWidth (l+1))]

/-- Products over the intersection of the two active charts, in the precise form
used by `ChartMean.Laws.periods_total` and `ChartMean.Laws.periods_marked`.
The local full and marked errors need not equal the ceilings. -/
theorem period_products {ι : Type*} (I : Finset ι) (lev : ι → ℕ) {r D : ℕ}
    (hcard : I.card ≤ D) (hD : D ≤ maxWidth r) (hage : ∀ i ∈ I, r ≤ lev i + 1)
    {ε θ : ι → ℝ} (hε : ∀ i ∈ I, ε i ∈ Set.Icc 0 (eta (lev i)))
    (hθ : ∀ i ∈ I, θ i ≤ gamma (lev i)) :
    (1-mainErr r ≤ ∏ i∈I, (1-ε i) ∧ (∏ i∈I, (1+ε i)) ≤ 1+mainErr r) ∧
      (∑ i∈I, θ i) * (∏ i∈I, (1+ε i)) ≤ markErr r D := by
  let l := r-1
  have hr : r ≤ l+1 := by dsimp [l]; omega
  have hmin (i) (hi : i∈I) : l ≤ lev i := by have := hage i hi; dsimp [l]; omega
  have he (i) (hi : i∈I) : ε i ≤ eta l := (hε i hi).2.trans (anti_eta (hmin i hi))
  have hlo (i) (hi : i∈I) : |1-ε i-1| ≤ eta l := by
    rw [show 1-ε i-1 = -ε i by ring,abs_neg,abs_of_nonneg (hε i hi).1]
    exact he i hi
  have hhi (i) (hi : i∈I) : |1+ε i-1| ≤ eta l := by
    rw [add_sub_cancel_left,abs_of_nonneg (hε i hi).1]
    exact he i hi
  have prodBound {f : ι→ℝ} (hf : ∀i∈I, |f i-1| ≤ eta l) : |(∏ i∈I, f i)-1| ≤ mainErr r := by
    apply (prod_unit_window (Subset.rfl : I⊆I) hcard (eta_pos l).le hf (fun _ hi hn ↦ (hn hi).elim)).trans
    unfold mainErr
    gcongr
    exact eta_window_le hr hD
  have hLp := (abs_le.mp (prodBound hlo)).1
  have hHp := (abs_le.mp (prodBound hhi)).2
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  have hz : (∑ i∈I, θ i) * (∏ i∈I, (1+ε i)) ≤ D*gamma l*exp ((D:ℝ)*eta l) :=
    row_marked (Subset.rfl : I⊆I) hcard (eta_pos _).le (gamma_pos _).le hhi (fun _ hi hn ↦ (hn hi).elim)
      (fun i hi ↦ (hθ i hi).trans (anti_gamma (hmin i hi))) (fun _ hi hn ↦ (hn hi).elim)
      (prod_nonneg fun i hi ↦ by linarith [(hε i hi).1]) le_rfl
  apply (le_div_iff₀ (exp_pos _)).mpr
  calc _ ≤ (D*gamma l*exp ((D:ℝ)*eta l)) * exp (((r:ℝ)+1)*2^D) := by gcongr
    _ = exp ((D:ℝ)*eta l) * (exp (((r:ℝ)+1)*2^D)*D*gamma l) := by ring
    _ ≤ exp (((r:ℝ)+1)⁻¹) * (((r:ℝ)+1)^2)⁻¹ :=
      mul_le_mul (exp_le_exp.mpr (eta_window_le hr hD)) (gamma_window_le hr hD le_rfl)
        (by positivity [gamma_pos l]) (exp_pos _).le

/-- Vanishing deviation supplied to the full fake weighted mean. -/
theorem tendsto_mainErr {α : Type*} {F : Filter α} {r : α → ℕ} (hr : Tendsto r F atTop) :
    Tendsto (fun n ↦ mainErr (r n)) F (𝓝 0) := by
  have hR : Tendsto (fun n ↦ (r n:ℝ)+1) F atTop :=
    (tendsto_natCast_atTop_atTop.comp hr).atTop_add (tendsto_const_nhds (x := (1:ℝ)))
  have hinv := tendsto_inv_atTop_zero.comp hR
  simpa [mainErr,Function.comp_def] using (Real.continuous_exp.tendsto (0:ℝ)).comp hinv |>.sub
    (tendsto_const_nhds (x := (1:ℝ)))

/-- Even after an arbitrary fixed exponential tilt, the permitted marked weight
vanishes as soon as the level tends to infinity. No assumption on the length
sequence is necessary for this convergence lemma. -/
theorem tendsto_tilt_markErr {α : Type*} {F : Filter α} {r : α → ℕ} (hr : Tendsto r F atTop)
    (D : α → ℕ) (T : ℝ) :
    Tendsto (fun n ↦ exp (T*(2:ℝ)^(D n))*markErr (r n) (D n)) F (𝓝 0) := by
  have hR : Tendsto (fun n ↦ (r n:ℝ)+1) F atTop :=
    (tendsto_natCast_atTop_atTop.comp hr).atTop_add (tendsto_const_nhds (x := (1:ℝ)))
  have hi : Tendsto (fun n ↦ (((r n:ℝ)+1)^2)⁻¹) F (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2≠0)).comp hR)
  have hE : Tendsto (fun n ↦ exp (((r n:ℝ)+1)⁻¹)) F (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero.comp hR)
  apply squeeze_zero' (Eventually.of_forall (fun n ↦ mul_nonneg (Real.exp_pos _).le (markErr_pos (r n) (D n)).le)) _ (by simpa using hE.mul hi)
  filter_upwards [hR.eventually_ge_atTop T] with n hn
  calc exp (T*2^(D n))*markErr (r n) (D n)
      ≤ exp (((r n:ℝ)+1)*2^(D n))*markErr (r n) (D n) := by gcongr; exact (markErr_pos _ _).le
    _ = _ := by unfold markErr; field_simp

open Roll ChartMean

/-- Translate width and age at the two current stages directly into a joint physical
full/marked Periods certificate. Pass `D=maxWidth r` to use a tolerance determined
entirely by the current level, uniformly across all four stage pairs. -/
theorem periods_of_geometry (c : Chart) (raw : ℕ → ℕ → ℕ) (lev : ℕ → ℕ)
    {den ε θ : ℕ → ℝ} (H : Laws c raw ε θ) (hden : ∀ i, (den i)⁻¹ = normAt c i)
    (he : ∀ i, ε i ∈ Set.Icc 0 (eta (lev i))) (ht : ∀ i, θ i ∈ Set.Icc 0 (gamma (lev i)))
    (n r D : ℕ) (hw : D ≤ maxWidth r)
    (hc : ∀ b, (c.active (side (c.stage n) b)).card ≤ D)
    (ha : ∀ b, ∀ j∈c.active (side (c.stage n) b), r ≤ lev j+1) :
    Frozen.Periods n (Frozen.lower c n) (Frozen.pivot c n) (Frozen.periodBound c n)
      (Frozen.row c den (fun _ _ => 1) n) 1 (mainErr r) ∧
    Frozen.Periods n (Frozen.lower c n) (Frozen.pivot c n) (Frozen.periodBound c n)
      (Frozen.row c den (heavyFlag c raw) n) 0 (markErr r D) := by
  have hprod (u v : Bool) :=
    @period_products ℕ (common c (side (c.stage n) u) (side (c.stage n) v)) lev r D
      ((card_le_card inter_subset_left).trans (hc u)) hw
      (fun j hj ↦ ha u j (mem_inter.mp hj).1) ε θ (fun j _ ↦ he j) (fun j _ ↦ (ht j).2)
  exact ⟨H.periods_total c raw hden (fun i ↦ ⟨(he i).1,(he i).2.trans (eta_le_one _)⟩)
      (fun i ↦ (ht i).1) (fun u v ↦ (hprod u v).1),
    H.periods_marked c raw hden (fun i ↦ (he i).1) (fun i ↦ (ht i).1)
      (fun u v ↦ (hprod u v).2)⟩

end Erdos66.WindowProduct
