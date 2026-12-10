import Submission.Erdos571.DualLargeRotation
import Submission.Erdos571.DualLargeSampling

/-! Rich central endpoints and the simultaneous choice of pole walks. The
rotation law is used on *all* pole pairs; the true-side restriction is used
only on the mass that has to be covered in the absence of a witness. -/
namespace E571Work.Dual.Large
open Finset Function
noncomputable section
open scoped Classical
variable {V M : Type} [Fintype V] (H : Host V M)

def Rich (k h : ℕ) (x y : V) : Prop := ∃ f : Fin h → Route V k,
  (∀ i, f i ∈ routes H k x y) ∧ Pairwise (fun i j ↦ compatible H (f i) (f j))

lemma badPairs_sum (k : ℕ) (x y : V) :
    (∑ p ∈ routes H k x y, ∑ q ∈ routes H k x y, if ¬compatible H p q then (1:ℝ) else 0) =
      badPairs H k x y := by
  rw [← sum_product', sum_boole]; rfl

lemma badPairs_nonneg (k : ℕ) (x y : V) : 0 ≤ badPairs H k x y := Nat.cast_nonneg _

/-- Fibrewise union bound for failure to pack. The square is the *endpoint
weight*, not the number of distinct endpoint pairs. -/
lemma poor_mass (k h : ℕ) (x y : V) :
    μ H k x y ^ 2 * (if ¬Rich H k h x y then (1:ℝ) else 0) ≤ (h:ℝ)^2 * badPairs H k x y := by
  by_cases hr : Rich H k h x y
  · simp only [hr, not_true_eq_false, if_false, mul_zero]
    exact mul_nonneg (sq_nonneg _) (badPairs_nonneg H k x y)
  · have ht := square_le_of_no_tuple (I := Fin h) (routes H k x y) (compatible H) hr
    simpa only [hr, not_false_eq_true, if_true, mul_one, μ, badPairs_sum, Fintype.card_fin] using ht

/-- Select a family of mutually compatible halves. For *every ordered pair
of distinct roles* the rotated endpoints also support an `h`-packing. -/
theorem select_poles (I : Type) [Fintype I] (s h : ℕ) (hf : WalkFormula H)
    (hW : 2 * ((Fintype.card I : ℝ)^2 * (1+(h:ℝ)^2)) * TotalBad H (s+1) < W H (s+1)) :
    ∃ (P Q : V) (f : I → Route V (s+1)), H.side P = true ∧ (∀ i, f i ∈ routes H (s+1) P Q) ∧
      Pairwise (fun i j ↦ compatible H (f i) (f j) ∧ Rich H (s+1) h (first (f i)) (penult (f j))) := by
  let k := s+1
  let N := (Fintype.card I : ℝ)^2
  let w (a b : V) : ℝ := if ¬ Rich H k h a b then 1 else 0
  let rot (x y : V) := ∑ p ∈ routes H k x y, ∑ q ∈ routes H k x y, w (first p) (penult q)
  have hN : 0 ≤ N := sq_nonneg _
  have hw (a b : V) : 0 ≤ w a b := by dsimp [w]; split <;> norm_num
  have hrot (x y : V) : 0 ≤ rot x y := sum_nonneg fun p _ ↦ sum_nonneg fun q _ ↦ hw _ _
  have poor : (∑ x, ∑ y, rot x y) ≤ (h:ℝ)^2 * TotalBad H k := calc
    _ = ∑ a, ∑ b, μ H k a b ^ 2 * w a b := antipodal_rotation H hf s w
    _ ≤ ∑ a, ∑ b, (h:ℝ)^2 * badPairs H k a b := sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ poor_mass H k h a b
    _ = _ := by simp only [TotalBad, mul_sum]
  by_contra hn
  have cover (x : V) (hx : H.side x = true) (y : V) : μ H k x y ^ 2 ≤ N*(badPairs H k x y + rot x y) := by
    let C (p q : Route V k) := compatible H p q ∧ Rich H k h (first p) (penult q)
    have noTuple : ¬ ∃ f : I → Route V k, (∀ i, f i ∈ routes H k x y) ∧ Pairwise (fun i j ↦ C (f i) (f j)) :=
      fun ⟨f,hm,hc⟩ ↦ hn ⟨x,y,f,hx,hm,hc⟩
    apply (square_le_of_no_tuple _ C noTuple).trans
    apply mul_le_mul_of_nonneg_left _ hN
    rw [← badPairs_sum]; dsimp only [rot]; rw [← sum_add_distrib]
    apply sum_le_sum; intro p _; rw [← sum_add_distrib]; apply sum_le_sum; intro q _
    by_cases hc : compatible H p q <;> by_cases hr : Rich H k h (first p) (penult q) <;>
      simp [C,w,hc,hr]
  have main : W H k / 2 ≤ (N * (1+(h:ℝ)^2)) * TotalBad H k := calc
    _ = ∑ x ∈ univ.filter (fun x ↦ H.side x = true), ∑ y, μ H k x y ^ 2 :=
      (μ_sum_sq_side H (Nat.zero_lt_succ s)).symm
    _ ≤ ∑ x ∈ univ.filter (fun x ↦ H.side x = true), ∑ y, N*(badPairs H k x y + rot x y) :=
      sum_le_sum fun x hx ↦ sum_le_sum fun y _ ↦ cover x (mem_filter.mp hx).2 y
    _ ≤ ∑ x, ∑ y, N*(badPairs H k x y + rot x y) := sum_le_univ_sum_of_nonneg fun x ↦
      sum_nonneg fun y _ ↦ mul_nonneg hN (add_nonneg (badPairs_nonneg H k x y) (hrot x y))
    _ = N*(TotalBad H k + ∑ x, ∑ y, rot x y) := by simp only [← mul_sum, sum_add_distrib, TotalBad]
    _ ≤ N*(TotalBad H k + (h:ℝ)^2 * TotalBad H k) := mul_le_mul_of_nonneg_left (by linarith only [poor]) hN
    _ = _ := by ring
  change 2 * (N * (1+(h:ℝ)^2)) * TotalBad H k < W H k at hW
  linarith only [main, hW]

end
end E571Work.Dual.Large
