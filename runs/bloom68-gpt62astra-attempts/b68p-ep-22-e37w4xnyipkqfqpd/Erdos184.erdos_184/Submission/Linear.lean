import Submission.Dense
import Submission.Sparse
import Submission.Potential

/-! # Induction on graph order

At bounded order use single edges. In a sparse graph the separator overlap
and peeled cycles are paid for by the decrease of the potential. In a dense
graph we have a single strictly smaller quotient, and pay in proportion to
the order saved. All coefficients and thresholds are independent of the graph.
-/
namespace EG
noncomputable section
open Hierarchy Budget
universe u

/-- A uniform linear bound for partitions into simple cycles and single edges. -/
theorem linearParts : ∃ c : ℝ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (E : Edges V) (S : Finset V), On E S → Parts E (c * S.card) := by
  obtain ⟨ns, hs⟩ := sparseStep.{u}
  let N := max ns denseThreshold
  let a : ℝ := max 1 (max denseRate N)
  have ha : 1 ≤ a := le_max_left ..
  have hapos : 0 ≤ a := zero_le_one.trans ha
  have hd : denseRate ≤ a := (le_max_left ..).trans (le_max_right ..)
  have hb : (N : ℝ) ≤ a := (le_max_right ..).trans (le_max_right ..)
  refine ⟨2*a, ?_⟩
  intro V _ _
  have claim (n : ℕ) : ∀ (E : Edges V) (S : Finset V), S.card = n → On E S → Parts E (a * potential n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro E S hcard hon
      by_cases hn : N ≤ n
      · have hn₁ : ns ≤ S.card := hcard ▸ (le_max_left _ _).trans hn
        have hn₂ : denseThreshold ≤ S.card := hcard ▸ (le_max_right _ _).trans hn
        have hn₃ : Protection.threshold ≤ S.card := (le_max_right _ _).trans hn₂
        have hlarge := (Filter.eventually_atTop.mp eventually_log_room).choose_spec S.card hn₃
        rw [hcard] at hlarge
        have hL := hlarge.2.1
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hlarge.1)
        by_cases hedge : (E.card : ℝ) ≤ (S.card : ℝ)^2 / (logOrder S.card)^6
        · obtain ⟨E₁,E₂,S₁,S₂,o₁,o₂,hm₁,hm₂,ht,restore⟩ := hs E S hn₁ hon hedge
          rw [hcard] at hm₁ hm₂ ht restore
          have hlt {m : ℕ} (hm : (m:ℝ) ≤ 3*n/4) : m < n := by exact_mod_cast (by linarith : (m:ℝ) < n)
          have p₁ := ih _ (hlt hm₁) E₁ S₁ rfl o₁
          have p₂ := ih _ (hlt hm₂) E₂ S₂ rfl o₂
          apply (restore _ _ p₁ p₂).mono
          have hsum := mul_le_mul_of_nonneg_left (potential_sparse hL hm₁ hm₂ ht) hapos
          have hcost : 0 ≤ (n:ℝ) / logOrder n ^ 4 := by positivity
          have hcheap := mul_le_mul_of_nonneg_right ha hcost
          change _ + (n:ℝ)/logOrder n ^ 4 ≤ _
          linarith only [hsum,hcheap]
        · obtain ⟨E',S',on',lt',restore⟩ := denseStep E S hn₂ hon (lt_of_not_ge hedge)
          rw [hcard] at lt' restore
          have p' := ih _ lt' E' S' rfl on'
          apply (restore _ p').mono
          have d := potential_diff lt'.le
          have dx := sub_nonneg.mpr (Nat.cast_le.mpr lt'.le : (S'.card:ℝ) ≤ n)
          linarith only [mul_le_mul_of_nonneg_left d hapos, mul_le_mul_of_nonneg_right hd dx]
      · apply (Parts.singles E).mono
        have hcap : (E.card:ℝ) ≤ (n:ℝ)*n := by
          have h := (card_le_inc hon).trans (inc_le_prod E S S)
          simpa only [sz, ElementaryBucketSampling.sz, hcard] using h
        have hn' : (n:ℝ) ≤ a := (Nat.cast_le.mpr (le_of_lt (lt_of_not_ge hn))).trans hb
        calc (E.card:ℝ) ≤ (n:ℝ)*n := hcap
             _ ≤ a*n := mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg _)
             _ ≤ a * potential n := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_factor n)) hapos
  intro E S hon
  apply (claim _ E S rfl hon).mono
  calc a * potential S.card ≤ a * ((S.card : ℝ) * 2) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (factor_le_two _) (Nat.cast_nonneg _)) hapos
       _ = _ := by ring

end
end EG
