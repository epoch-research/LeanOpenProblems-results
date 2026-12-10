import Submission.StageRisk

/-! # Graph-profile certificate for the logarithmic representation limit

The quantitative deterministic estimates of the digit construction and the
exceptional far/trim risks can be provided one stage at a time. No uniform
finite error tolerance or advance choice of its rate is needed.
-/
namespace Erdos66.Certificate
open Finset Filter Real AdditiveCombinatorics ProductBernoulli StageRisk
open scoped Topology
noncomputable section

private theorem tolerance_envelope (τ B m : ℕ → ℝ)
    (hτ : Tendsto τ atTop (𝓝 0)) (hb : ∀ᶠ j in atTop, 0 ≤ B j) (hm : ∀ᶠ j in atTop, 0 < m j)
    (hc : Tendsto (fun j : ℕ => (log (3*B j+1) + j + 1)/m j) atTop (𝓝 0)) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ j in atTop,
      η j ∈ Set.Icc 0 1 ∧ τ j ≤ η j ∧ B j*(3*exp (-(η j ^2 * m j)/8)) ≤ exp (-(j:ℝ)) := by
  let d := fun j : ℕ => log (3*B j+1)+(j:ℝ)+1
  let a := fun j : ℕ => sqrt (8*(d j/m j))
  let η := fun j : ℕ => max (τ j) (a j)
  have ha : Tendsto a atTop (𝓝 0) := by simpa [a,d] using (hc.const_mul (8:ℝ)).sqrt
  have hη : Tendsto η atTop (𝓝 0) := by simpa [η] using hτ.max ha
  refine ⟨η,hη,?_⟩
  filter_upwards [hb, hm, (tendsto_order.mp hη).2 (1:ℝ) zero_lt_one] with j hb hm h1
  have hpos : 0 < 3*B j+1 := by linarith
  have hx : 0 ≤ d j := by dsimp [d]; positivity [log_nonneg (by linarith : (1:ℝ)≤3*B j+1)]
  have han : 0 ≤ a j := sqrt_nonneg _
  have hal : a j ≤ η j := le_max_right ..
  refine ⟨⟨han.trans hal,h1.le⟩,le_max_left ..,?_⟩
  have hsq : 8*d j ≤ η j ^2 * m j := by
    have hh : 8*(d j/m j) ≤ η j ^ 2 := calc
      _ = a j^2 := (sq_sqrt (by positivity)).symm
      _ ≤ _ := pow_le_pow_left₀ han hal _
    calc
      _ = (8*(d j/m j))*m j := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hh hm.le
  calc
    _ ≤ (3*B j+1)*exp (-d j) := by
      rw [← mul_assoc, mul_comm (B j) (3:ℝ)]
      apply mul_le_mul <;> first | positivity | exact exp_le_exp.mpr (by linarith) | linarith
    _ = exp (log (3*B j+1) - d j) := by rw [exp_sub, exp_log hpos, exp_neg, div_eq_mul_inv]
    _ ≤ _ := exp_le_exp.mpr (by dsimp [d]; linarith)

universe u v
variable {V : Type u} [DecidableEq V]

/-- Data from a single finite stage and its compressed profile image. The
function `A` is the actual decoding from a finite set of enabled keys to a
set of natural numbers. The key universe `U` depends on the finite cutoff. -/
structure Witness (U : Finset V) (p : V → ℝ) (A : Finset V → Set ℕ) (N : Finset ℕ)
    (τ B m ρ : ℝ) where
  Index : Type v
  net : Finset Index
  code : ℕ → Index
  mem_net : ∀ n ∈ N, code n ∈ net
  card_le : (net.card:ℝ) ≤ B
  edges : Index → Finset (Finset V)
  excess : Index → Finset V → ℝ
  bounded : ∀ i ∈ net, ProfileBound U (edges i) p (excess i) τ
  mean_ge : ∀ i ∈ net, m ≤ mass (edges i) p
  log_pos : ∀ n ∈ N, 0 < log n
  mean_close : ∀ n ∈ N, (1-τ)*log n ≤ 2*mass (edges (code n)) p ∧
    2*mass (edges (code n)) p ≤ (1+τ)*log n
  residual : Set (Finset V)
  risk_le : prob U p residual ≤ ρ
  selected_lo : ∀ x ⊆ U, x ∉ residual → ∀ n ∈ N,
      2*(∑ e ∈ edges (code n), hit e x) ≤ (sumRep (A x) n : ℝ)
  selected_hi : ∀ x ⊆ U, x ∉ residual → ∀ n ∈ N,
    ∃ F ⊆ edges (code n), (∀ e ∈ F, e ⊆ x) ∧ (F : Set (Finset V)).PairwiseDisjoint id ∧
       (sumRep (A x) n : ℝ) ≤ 2*(∑ e ∈ F, (1 + excess (code n) e)) + τ * log n

/-- Apply the risk estimate at any tolerance larger than the deterministic
error bounds of the construction. -/
theorem Witness.bound_risk {U : Finset V} {p : V → ℝ} {A : Finset V → Set ℕ}
    {N : Finset ℕ} {τ B m ρ : ℝ} (D : Witness U p A N τ B m ρ) (hp : Legal p)
    {η : ℝ} (hη : η ∈ Set.Icc 0 1) (hτη : τ ≤ η) (hm : 0 < m) :
    prob U p {x | ∃ n ∈ N, 6*η < |(sumRep (A x) n:ℝ)/log n - 1|} ≤
      ρ + B*(3*exp (-(η^2 * m)/8)) := by
  have h0 i (hi : i∈D.net) : 0 ≤ mass (D.edges i) p := (hm.trans_le (D.mean_ge i hi)).le
  refine (stage_risk hp N D.net D.code D.mem_net D.edges D.excess
    (fun n x => (sumRep (A x) n : ℝ)) (fun n => log n) hη hm ?_ D.mean_ge D.log_pos ?_
    D.residual D.selected_lo ?_).trans ?_
  · intro i hi
    have b := D.bounded i hi
    obtain ⟨W,hw,hW⟩ := b.rar
    exact ⟨b.supports,b.pairs,b.neigh,W,hw,hW.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hτη (h0 i hi)) (by norm_num))⟩
  · intro n hn
    obtain ⟨hl,hu⟩ := D.mean_close n hn
    have ht := mul_le_mul_of_nonneg_right hτη (D.log_pos n hn).le
    constructor <;> nlinarith
  · intro x hx hnot n hn
    obtain ⟨F,hF,ha,hd,hs⟩ := D.selected_hi x hx hnot n hn
    exact ⟨F,hF,ha,hd,hs.trans (by gcongr)⟩
  · exact add_le_add D.risk_le (mul_le_mul_of_nonneg_right D.card_le (by positivity))

/-- Sufficient certificate for the original limit, with automatically chosen
vanishing tolerance. Stage-risk summability uses only the asymptotic
inequality `(log(netSize)+stageIndex)/minMean → 0`.
-/
theorem realize (stage : ℕ → ℕ) (hs : Tendsto stage atTop atTop) (τ B m ρ : ℕ → ℝ)
    (hτ : Tendsto τ atTop (𝓝 0)) (hb : ∀ᶠ j in atTop, 0 ≤ B j) (hm : ∀ᶠ j in atTop, 0 < m j)
    (hc : Tendsto (fun j : ℕ => (log (3*B j+1)+j+1)/m j) atTop (𝓝 0))
    (hr0 : ∀ j, 0 ≤ ρ j) (hr : Summable ρ) (j₀ : ℕ)
    (model : ∀ N : ℕ, ∃ (U : Finset V) (p : V → ℝ) (A : Finset V → Set ℕ), Legal p ∧ ∀ j ≥ j₀,
      Nonempty (Witness.{u,v} U p A ((Finset.range (N+1)).filter (fun n => stage n=j)) (τ j) (B j) (m j) (ρ j))) :
    ∃ A : Set ℕ, Tendsto (fun n => (sumRep A n : ℝ)/log n) atTop (𝓝 1) := by
  obtain ⟨η,hη,ht⟩ := tolerance_envelope _ _ _ hτ hb hm hc
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (ht.and hm)
  have he : Summable (fun j : ℕ => exp (-(j:ℝ))) := by
    simpa only [← Real.exp_nat_mul, mul_neg_one] using summable_geometric_of_lt_one
      (Real.exp_nonneg (-1)) (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0))
  apply sumRep_tendsto_of_stage_risk (V:=V) stage hs 1 (fun j => 6*η j) (fun j : ℕ => ρ j +exp (-(j:ℝ)))
    (by simpa using hη.const_mul (6:ℝ)) (fun j => add_nonneg (hr0 j) (exp_nonneg _))
    (hr.add he) (max J j₀)
  intro N
  obtain ⟨U,p,A,hp,hmodel⟩ := model N
  refine ⟨U,p,A,hp,?_⟩
  intro j hj
  obtain ⟨D⟩ := hmodel j (le_trans (le_max_right ..) hj)
  obtain ⟨⟨hη',hτη,hsmall⟩,hm'⟩ := hJ j (le_trans (le_max_left ..) hj)
  have hbad := D.bound_risk hp hη' hτη hm'
  have hbad' : prob U p {x | ∃ n ≤ N, stage n = j ∧
        |(sumRep (A x) n:ℝ)/log n - 1| > 6*η j} ≤
      ρ j + B j*(3*exp (-(η j^2 * m j)/8)) := by
    convert hbad using 2
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, gt_iff_lt]
    tauto
  exact hbad'.trans (add_le_add (le_refl _) hsmall)
end
end Erdos66.Certificate
