import Submission.LoopMass
import Submission.NearRows
import Submission.ChartMean

/-! # Deterministic loop error for the canonical near-row graph -/

namespace Erdos66.NearRows
open Finset Roll
variable (c : Chart)
set_option backward.isDefEq.respectTransparency false

@[simp] theorem loopHits_eq_hits (j : ℕ) (v : ℤ) : c.loopHits j v = ChartMean.hits c j v := by
  ext x
  simp only [Chart.loopHits,ChartMean.hits,ChartMean.digits,DigitMean.digit,mem_filter,and_assoc]

private theorem filter_irrel {α : Type*} (D : Finset α) (p : α → Prop) (a b : DecidablePred p) :
    @Finset.filter α p a D = @Finset.filter α p b D := by rw [Subsingleton.elim a b]

theorem loops_le_prod (k n : ℕ) (U : ℕ → ℕ)
    (hU : ∀i∈({k-1,k}:Finset ℕ),∀j∈c.active i, ∀t:ℤ, #(ChartMean.hits c j t) ≤ U j) :
    loops c k n ≤ ∑ i∈({k-1,k}:Finset ℕ), 2 * ∏ j∈c.active i, (2:ℝ) * U j := by
  have H := c.sum_diagonal_le n (D c k n) (V c k) {k-1,k} U (filter_subset ..)
    (by intro u hu; obtain ⟨hl,hr⟩ := mem_V_stage hu; simp only [mem_insert,mem_singleton]; omega)
    (fun i hi j hj t => by rw [loopHits_eq_hits]; exact hU _ hi _ hj _)
  unfold loops W ChartRows.Mask.edge
  have H' := (Nat.cast_le (α := ℝ)).mpr H
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_prod,Nat.cast_ofNat] at H'
  convert H' using 1 <;> first | rfl | skip
  apply sum_congr rfl; intro u _
  congr 2
  apply filter_irrel

/-- Flat normalized count and a support-cardinality bound give a palette-independent loop cap.
Here `r=p²s²` and `|live|≤2 K p s²` (proved by the slot-section estimates). -/
theorem hits_le_cost {raw ε θ} (law : ChartMean.Laws c raw ε θ) (j : ℕ)
    (he : ε j ≤ 1) (p s K : ℕ) (hR : (c.slot j).r = (p*s)^2)
    (hD : #(ChartMean.digits c j) ≤ 2*K*p*s^2) (t : ℤ) :
    #(ChartMean.hits c j t) ≤ 8*s^2*K^2 := by
  have h := (law.flat j t).2
  set R := (c.slot j).r
  set A := #(ChartMean.digits c j)
  set X := #(ChartMean.hits c j t)
  have hr : (0:ℝ) < R := by exact_mod_cast (c.slot j).pos
  have ha : (0:ℝ) < A := by exact_mod_cast card_pos.mpr (law.nonempty j)
  change (X : ℝ) * ((R:ℝ) / (A:ℝ))^2 ≤ (1+ε j)*(R:ℝ) at h
  have h₁ : (X:ℝ) * (R:ℝ)^2 ≤ (1+ε j)*R*(A:ℝ)^2 := by
    rw [div_pow,mul_div_assoc'] at h
    exact (div_le_iff₀ (pow_pos ha _)).mp h
  have h₂ : (X:ℝ)*R ≤ 2*(A:ℝ)^2 := by
    apply (mul_le_mul_iff_left₀ hr).mp
    calc (X:ℝ)*R*R = X*(R:ℝ)^2 := by ring
         _ ≤ _ := h₁
         _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr he) (mul_nonneg hr.le (sq_nonneg (A:ℝ)))]
  have h₃ : (A : ℝ) ≤ 2*K*p*s^2 := by exact_mod_cast hD
  have h₄ : (A : ℝ)^2 ≤ (2*(K:ℝ)*p*s^2)^2 := pow_le_pow_left₀ ha.le h₃ _
  have hh : (R : ℝ) = (p*s : ℝ)^2 := by exact_mod_cast hR
  have E : (X:ℝ) ≤ 8*(s:ℝ)^2*K^2 := by
    apply (mul_le_mul_iff_left₀ hr).mp
    exact h₂.trans <| (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 2)).trans
      (by rw [hh]; ring_nf; rfl)
  exact_mod_cast E

/-- Pack the preceding uniform physical estimates in the units used by `NearRows.error_le`.
Only the two near windows are charged; no target entropy is spent on loops. -/
theorem loops_le_structural {raw ε θ} (law : ChartMean.Laws c raw ε θ) (k n : ℕ)
    (p s K : ℕ → ℕ)
    (h : ∀ i∈({k-1,k}:Finset ℕ), ∀j∈c.active i, ε j ≤ 1 ∧
      (c.slot j).r = (p j*s j)^2 ∧ #(ChartMean.digits c j) ≤ 2*K j*p j*(s j)^2) :
    loops c k n ≤ ∑ i∈({k-1,k}:Finset ℕ), 2 * ∏ j∈c.active i, 16*(s j:ℝ)^2*(K j:ℝ)^2 := by
  let U j := 8*s j^2*K j^2
  have H := loops_le_prod c k n U (by
    intro i hi j hj t
    obtain ⟨he,hr,hd⟩ := h i hi j hj
    exact hits_le_cost c law j he _ _ _ hr hd t)
  convert H using 1
  apply sum_congr rfl; intro i _; congr 1
  apply prod_congr rfl; intro j _; dsimp [U]; push_cast; ring

end Erdos66.NearRows
