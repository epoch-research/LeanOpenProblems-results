import Submission.Proof.CoreFailureBound
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-! Sum the LOCAL ten root colors. No global B-degree or second anchor
multiplier occurs. -/
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph Balance713
open scoped Classical
universe u v
attribute [local instance] Classical.propDecidable
noncomputable section

theorem sum_color_partition {X : Type u} {K : Type v} [Fintype K] [DecidableEq K]
    (A : Finset X) (color : X → K) (F : X → ℝ) :
    (∑ j : K, ∑ x ∈ A.filter (fun x => color x = j), F x) = ∑ x ∈ A, F x := by
  simp only [sum_filter]
  rw [sum_comm]
  simp

theorem card_color_partition {X : Type u} {K : Type v} [Fintype K] [DecidableEq K]
    (A : Finset X) (color : X → K) :
    (∑ j : K, ((A.filter (fun x => color x = j)).card : ℝ)) = A.card := by
  simpa using sum_color_partition A color (fun _ => (1:ℝ))

theorem ten_power_sum (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (N : Fin 10 → ℝ) (hN : ∀ j, 0 ≤ N j) :
    (∑ j, (N j)^p) ≤ (10:ℝ)^(1-p) * (∑ j, N j)^p := by
  have hj := (Real.concaveOn_rpow hp0 hp1).le_map_sum
    (t := (univ : Finset (Fin 10))) (w := fun _ => (1/10:ℝ)) (p := N)
    (by intro j _; norm_num) (by norm_num) (by intro j _; exact hN j)
  simp only [smul_eq_mul, ← mul_sum] at hj
  have hh : (∑ j, (N j)^p) ≤ 10 * ((∑ j, N j)/10)^p := by
    have he : (1/10:ℝ) * ∑ j, N j = (∑ j, N j)/10 := by ring
    rw [he] at hj
    linarith
  refine hh.trans_eq ?_
  rw [Real.div_rpow (sum_nonneg (fun j _ => hN j)) (by norm_num),
    Real.rpow_sub (by norm_num : (0:ℝ)<10),Real.rpow_one]
  ring

def anchorCost (eight : Bool) (N M : ℝ) : ℝ :=
  256 * ((if eight then (10:ℝ)^(1/4:ℝ)*N^(3/4:ℝ)*M^(1/2:ℝ)
    else (10:ℝ)^(1/3:ℝ)*N^(2/3:ℝ)*M^(2/3:ℝ)) + N + 10*M)

theorem sum_cycleCost (eight : Bool) (N : Fin 10 → ℝ) (hN : ∀ j, 0 ≤ N j)
    (M : ℝ) (hM : 0 ≤ M) :
    (∑ j, cycleCost eight (N j) M) ≤ anchorCost eight (∑ j, N j) M := by
  cases eight with
  | false =>
    have hp := ten_power_sum (2/3) (by norm_num) (by norm_num) N hN
    norm_num only [show (1-(2/3:ℝ)) = 1/3 by ring] at hp
    have he : (∑ j, cycleCost false (N j) M) =
        256 * ((∑ j, (N j)^(2/3:ℝ))*M^(2/3:ℝ) + (∑ j,N j) + 10*M) := by
      simp_rw [cycleCost, Bool.false_eq_true, if_false, Real.mul_rpow (hN _) hM]
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul]
      norm_num
    rw [he]
    unfold anchorCost
    simp only [Bool.false_eq_true,if_false]
    have hm := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hM (2/3))
    nlinarith only [hm]
  | true =>
    have hp := ten_power_sum (3/4) (by norm_num) (by norm_num) N hN
    norm_num only [show (1-(3/4:ℝ)) = 1/4 by ring] at hp
    have he : (∑ j, cycleCost true (N j) M) =
        256 * ((∑ j, (N j)^(3/4:ℝ))*M^(1/2:ℝ) + (∑ j,N j) + 10*M) := by
      simp only [cycleCost, if_true]
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul]
      norm_num
    rw [he]
    unfold anchorCost
    simp only [if_true]
    have hm := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hM (1/2))
    nlinarith only [hm]

variable {V : Type u} [Fintype V]
namespace Run
variable {G B : SimpleGraph V} {w : SquareWeight G} {α : ℝ} {f : ℕ}
    {A C : Finset (SquareKey V)} {L : List (Event V)}

/-- Both possible failed anchors are assigned, not duplicated: `a` is the one
recorded anchor of each member of this physical charge class. -/
theorem anchor_failure_bound (run : Run w B α f A C L)
    (D : Finset (GeoRecord V)) (a : V) (eight : Bool) (U W : Finset V)
    (hD : ∀ r ∈ D, Sum.inr r ∈ L)
    (ha : ∀ r ∈ D, r.anchor = a)
    (hlen : ∀ r ∈ D, r.length = if eight then 8 else 6)
    (hU : ∀ r ∈ D, r.root ∈ U) (hW : ∀ r ∈ D, r.partner ∈ W)
    (color : V → Fin 10)
    (hcolor : ∀ x ∈ U, ∀ y ∈ U, B.Adj x y → color x ≠ color y) :
    (D.card : ℝ) ≤ Sampling.Q f * anchorCost eight U.card W.card := by
  let Dj (j : Fin 10) := D.filter (fun r => color r.root = j)
  let Uj (j : Fin 10) := U.filter (fun x => color x = j)
  have hj (j : Fin 10) : ((Dj j).card : ℝ) ≤ Sampling.Q f * cycleCost eight (Uj j).card W.card := by
    apply run.failure_class_bound (Dj j) a eight (Uj j) W
    · intro r hr; exact hD r (mem_filter.mp hr).1
    · intro r hr; exact ha r (mem_filter.mp hr).1
    · intro r hr; exact hlen r (mem_filter.mp hr).1
    · intro r hr; exact mem_filter.mpr ⟨hU r (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩
    · intro r hr; exact hW r (mem_filter.mp hr).1
    · intro x hx y hy hxy
      have hx' := mem_filter.mp hx
      have hy' := mem_filter.mp hy
      exact hcolor x hx'.1 y hy'.1 hxy (hx'.2.trans hy'.2.symm)
  have hs := sum_le_sum (s := (univ : Finset (Fin 10))) (fun j _ => hj j)
  have hDsum : (∑ j : Fin 10, ((Dj j).card : ℝ)) = D.card := by
    simpa! only [Dj] using card_color_partition D (fun r => color r.root)
  have hUsum : (∑ j : Fin 10, ((Uj j).card : ℝ)) = U.card := by
    simpa! only [Uj] using card_color_partition U color
  rw [hDsum, ← mul_sum] at hs
  refine hs.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by unfold Sampling.Q; positivity)
  have hh := sum_cycleCost eight (fun j => ((Uj j).card : ℝ)) (fun j => Nat.cast_nonneg _) W.card (Nat.cast_nonneg _)
  simpa only [hUsum] using hh

end Run
end
end SquareCore
