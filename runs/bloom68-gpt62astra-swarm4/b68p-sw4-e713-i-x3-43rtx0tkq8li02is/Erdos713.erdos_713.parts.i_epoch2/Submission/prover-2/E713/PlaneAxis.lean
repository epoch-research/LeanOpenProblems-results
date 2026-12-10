import Submission.E713.PlaneAxisQuant

/-! # Axes in near-extremal linear graphs

When the normalized sum of degrees tends to one, both the missing-join fraction
and the normalized squared degree error tend to zero. If degrees are capped by
twice the square-root scale, `eventually_exists_axis` extracts actual pencil axes
satisfying the size and coverage hypotheses for rectangle counting. -/
open Finset SimpleGraph Filter
open scoped Classical BigOperators Topology
namespace E713.Pencil
noncomputable section
open PlaneAxisDetail

/-- Convert the common-neighbor cardinality formulation to `Linear`. -/
theorem linear_of_card_inter_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ a b : V, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) : Linear G := by
  intro a b x y hab hax hbx hay hby
  exact (card_le_one.mp (h a b hab)) x (mem_inter.mpr
    ⟨(G.mem_neighborFinset a x).mpr hax,(G.mem_neighborFinset b x).mpr hbx⟩) y
    (mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr hay,(G.mem_neighborFinset b y).mpr hby⟩)

/-- Finite Cauchy–Schwarz bound on all missing ordered joins. -/
theorem totalHoles_le_of_linear {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Linear G) (hn : 0 < Fintype.card V) :
    (totalHoles G : ℝ) ≤ (Fintype.card V : ℝ)^2 + (∑ x, G.degree x : ℕ) -
      ((∑ x, G.degree x : ℕ) : ℝ)^2 / Fintype.card V := by
  have h : (totalHoles G : ℝ) + ∑ x, (G.degree x : ℝ)^2 ≤ (Fintype.card V : ℝ)^2 + (∑ x, G.degree x : ℕ) := by
    exact_mod_cast wedge_budget G hG
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x => (G.degree x : ℝ))
  rw [card_univ, ← Nat.cast_sum] at cs
  have cs' : ((∑ x, G.degree x : ℕ) : ℝ)^2 / Fintype.card V ≤ ∑ x, (G.degree x : ℝ)^2 :=
    (div_le_iff₀ (by exact_mod_cast hn)).mpr (by simpa only [mul_comm] using cs)
  linarith only [cs',h]

variable {m : ℕ → ℕ} (U : ∀ j, SimpleGraph (Fin (m j)))
  (hm : Tendsto m atTop atTop) (hlin : ∀ j, Linear (U j))
  (hden : Tendsto (fun j => ((∑ x, (U j).degree x : ℕ) : ℝ) /
    ((m j : ℝ)*Real.sqrt (m j))) atTop (𝓝 1))

include hm hlin hden in
/-- Combined unnormalized error is eventually smaller than any fixed fraction of
`m²`. No degree cap is required for this global estimate. -/
theorem eventually_score_le (η : ℝ) (hη : 0 < η) : ∀ᶠ j in atTop,
    ∑ x, score (U j) (Real.sqrt (m j)) x ≤ η*(m j : ℝ)^2 := by
  let d (j : ℕ) := Real.sqrt (m j)
  have hdt : Tendsto d atTop atTop := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  filter_upwards [hdt.eventually_ge_atTop 1, hdt.eventually_ge_atTop (4/η),
    hden.eventually_const_le (show 1-η/4 < 1 by linarith only [hη]),
    hden.eventually_le_const (by norm_num : (1:ℝ) < 2)] with j hd' hb hl hu
  have hd : 0 < d j := by linarith only [hd']
  have hs : (d j)^2 = m j := Real.sq_sqrt (Nat.cast_nonneg _)
  have hn : 0 < (m j : ℝ) := hs ▸ sq_pos_of_pos hd
  have h₁ := (le_div_iff₀ (mul_pos hn hd)).mp hl
  have h₂ := (div_le_iff₀ (mul_pos hn hd)).mp hu
  rw [← hs] at h₁ h₂
  have H := score_budget_small (d := d j) (hlin j) hd (by simpa only [Fintype.card_fin] using hs)
    (by simpa only [mul_comm] using (div_le_iff₀ hη).mp hb : 4 ≤ η*d j)
    (by linarith only [h₁]) (by linarith only [h₂])
  calc
    _ ≤ η*(d j)^4 := H
    _ = _ := by rw [← hs]; ring

include hm hlin hden in
/-- Both kinds of defects in one normalized nonnegative score. -/
theorem score_tendsto_zero : Tendsto (fun j => (∑ x, score (U j) (Real.sqrt (m j)) x) /
    (m j : ℝ)^2) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_score_le U hm hlin hden (ε/2) (by positivity),
    hm.eventually_ge_atTop 1] with j h hn
  have hn' : 0 < (m j : ℝ) := by exact_mod_cast (show 0 < m j by omega)
  have hnon := sum_nonneg (s := univ) (fun x _ => score_nonneg (U j) (Real.sqrt (m j)) x)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnon (sq_nonneg _))]
  exact ((div_le_iff₀ (sq_pos_of_pos hn')).mpr h).trans_lt (by linarith only [hε])

include hm hlin hden in
/-- The global ordered missing-join fraction vanishes. -/
theorem totalHoles_tendsto_zero : Tendsto (fun j => (totalHoles (U j) : ℝ) / (m j : ℝ)^2) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => by positivity) _ (score_tendsto_zero U hm hlin hden)
  intro j
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [totalHoles, Nat.cast_sum]
  exact sum_le_sum fun x _ => le_add_of_nonneg_left (sq_nonneg (((U j).degree x : ℝ) - Real.sqrt (m j)))

include hm hlin hden in
/-- Direct degree-variance decay in the `Linear` API. -/
theorem degreeVariance_tendsto_zero : Tendsto (fun j => (∑ x, (((U j).degree x : ℝ) - Real.sqrt (m j))^2) /
    (m j : ℝ)^2) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => by positivity) _ (score_tendsto_zero U hm hlin hden)
  intro j
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact sum_le_sum fun x _ => le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) (holes (U j) x))

include hm hlin hden in
/-- At every fixed positive tolerance below `1/10`, eventually there are a genuine
axis and eligible directions with near-`√m` pencils, `τ m` cell holes, and `τ m²`
failing ordered diagonal pairs. -/
theorem eventually_exists_axis (hcap : ∀ j x, ((U j).degree x : ℝ) ≤ 2*Real.sqrt (m j))
    (τ : ℝ) (hτ : τ ∈ Set.Ioo 0 (1/10)) : ∀ᶠ j in atTop,
    ∃ (A : Axis (U j)) (I : Finset (Fin (m j))), A.Selected I τ (Real.sqrt (m j)) := by
  let e := τ/100
  have he : 0 < e := div_pos hτ.1 (by norm_num)
  have he' : e ≤ 1/10 := by dsimp only [e]; linarith only [hτ.2]
  let d (j : ℕ) := Real.sqrt (m j)
  have hdt : Tendsto d atTop atTop := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  filter_upwards [eventually_score_le U hm hlin hden (e^4) (pow_pos he 4), hdt.eventually_ge_atTop 10,
    hdt.eventually_ge_atTop (1/e)] with j hs hd hb
  have hd0 : 0 < d j := by linarith only [hd]
  have hsq : (d j)^2 = m j := Real.sq_sqrt (Nat.cast_nonneg _)
  have hdn : (d j)^2 = Fintype.card (Fin (m j)) := by simpa only [Fintype.card_fin] using hsq
  have hs' : ∑ x, score (U j) (d j) x ≤ e^4*(d j)^4 := calc
    _ ≤ e^4*(m j : ℝ)^2 := hs
    _ = _ := by rw [← hsq]; ring
  obtain ⟨A,I,L⟩ := exists_local he he' hd hdn (hcap j) hs'
  have ht : 100*e = τ := by dsimp only [e]; ring
  refine ⟨A,I,?_⟩
  rw [← ht]
  exact selected_of_local A I (hlin j) he he' hd0 (by simpa only [mul_comm] using (div_le_iff₀ he).mp hb)
    hdn (hcap j) hs' L

end
end E713.Pencil
