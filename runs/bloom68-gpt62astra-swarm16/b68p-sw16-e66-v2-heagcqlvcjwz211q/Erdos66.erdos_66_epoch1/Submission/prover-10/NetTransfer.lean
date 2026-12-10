import Submission.ProductBernoulli
import Submission.CompactTransfer

/-! # Selecting a single set from finite Bernoulli estimates

Within a stage, estimates need only hold for a finite family of distinct
witnesses (such as distinct key graphs), not independently for every target.
Once the resulting single-stage probabilities have a summable majorant,
compactness produces the desired set.
-/
namespace Erdos66.ProductBernoulli
open Finset Filter AdditiveCombinatorics
open scoped Topology

variable {V : Type*} [DecidableEq V]

/-- Union bound using a finite certificate family, for samples contained in `U`. -/
theorem prob_le_net_sum {ι : Type*} (U : Finset V) (p : V → ℝ) (hp : Legal p)
    (bad : Set (Finset V)) (T : Finset ι) (B : ι → Set (Finset V))
    (cover : ∀ x ⊆ U, x ∈ bad → ∃ i ∈ T, x ∈ B i) :
    prob U p bad ≤ ∑ i ∈ T, prob U p (B i) := by
  classical
  unfold prob
  rw [← expect_sum]
  apply expect_mono hp
  intro s hs
  have hnn i : (0:ℝ) ≤ (if s ∈ B i then (1:ℝ) else 0) := by split_ifs <;> norm_num
  split_ifs with h
  · obtain ⟨i,hi,his⟩ := cover s hs h
    simpa only [if_pos his] using Finset.single_le_sum (fun j _ ↦ hnn j) hi
  · exact Finset.sum_nonneg fun i _ => hnn i

theorem prob_avoid {U : Finset V} {p : V → ℝ} {bad : Set (Finset V)}
    (h : prob U p bad < 1) : ∃ s ⊆ U, s ∉ bad := by
  classical
  by_contra! h0
  have hz : prob U p bad = 1 := by
    unfold prob
    calc
      _ = Expect U p (fun _ => (1:ℝ)) := expect_congr _ _ (fun s hs => if_pos (h0 s hs))
      _ = _ := expect_one _ _
  linarith

/-- It is enough to have a summably small budget for failure per 
*stage*, in every sufficiently long finite construction. The finite key set
and even the decoding of selectors to the set of integers may depend on the
prefix length `N`. -/
theorem sumRep_tendsto_of_stage_risk (stage : ℕ → ℕ) (hs : Tendsto stage atTop atTop)
    (c : ℝ) (δ β : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (β0 : ∀ i, 0 ≤ β i)
    (hβ : Summable β) (j₀ : ℕ)
    (model : ∀ N : ℕ, ∃ (U : Finset V) (p : V → ℝ) (A : Finset V → Set ℕ), Legal p ∧ ∀ j ≥ j₀,
        prob U p {s | ∃ n ≤ N, stage n = j ∧ |(sumRep (A s) n : ℝ) / Real.log n - c| > δ j} ≤ β j) :
    ∃ A : Set ℕ, Tendsto (fun n => (sumRep A n : ℝ)/Real.log n) atTop (𝓝 c) := by
  classical
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((tendsto_order.mp (tendsto_sum_nat_add β)).2 1 zero_lt_one)
  let I := max J j₀
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp ((tendsto_atTop.mp hs) I)
  apply exists_sumRep_tendsto_of_prefix c (δ ∘ stage) n₀ (hδ.comp hs)
  intro N
  obtain ⟨U,p,A,hp,hmodel⟩ := model N
  let B (j : ℕ) := {s : Finset V | ∃ n ≤ N, stage n = j ∧ |(sumRep (A s) n : ℝ)/Real.log n - c| > δ j}
  let bad := {s : Finset V | ∃ n, n₀ ≤ n ∧ n ≤ N ∧ |(sumRep (A s) n : ℝ)/Real.log n - c| > δ (stage n)}
  let T := (Finset.range (N+1)).image fun n => stage n - I
  have cov : ∀ s ⊆ U, s ∈ bad → ∃ k ∈ T, s ∈ B (k+I) := by
    rintro s _ ⟨n,hlo,hhi,hb⟩
    refine ⟨stage n - I, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)), ?_⟩
    have hI := hn₀ n hlo
    rw [Nat.sub_add_cancel hI]
    exact ⟨n, hhi, rfl, hb⟩
  have risk : prob U p bad < 1 := calc
    _ ≤ ∑ k ∈ T, prob U p (B (k+I)) := prob_le_net_sum U p hp bad T _ cov
    _ ≤ ∑ k ∈ T, β (k+I) := Finset.sum_le_sum fun k _ => hmodel _ (by dsimp [I]; omega)
    _ ≤ ∑' k, β (k+I) := ((summable_nat_add_iff I).2 hβ).sum_le_tsum _ fun k _ => β0 _
    _ < _ := hJ _ (le_max_left ..)
  obtain ⟨s, _, hs⟩ := prob_avoid risk
  refine ⟨A s, fun n hlo hhi => le_of_not_gt ?_⟩
  intro hb
  exact hs ⟨n, hlo, hhi, hb⟩

end Erdos66.ProductBernoulli
