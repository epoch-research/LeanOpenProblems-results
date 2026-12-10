import Submission.FlagLawDiffuse
import Submission.FlagEntropy713

/-! # Endpoint-dependent blockers in the forward and reversed half-walks -/
set_option warningAsError true

namespace FlagWalk.Complex
open Finset
set_option linter.style.openClassical false
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} (C : FlagWalk.Complex G)

/-- Tests at the four marks start, possible hit, midpoint, finish. -/
def thresholdHit (l : ℕ) (L : ℝ) (B : C.F → C.F → Finset V) (x u y z : C.F) : Prop :=
  C.labelHit (B x z) u ∧ C.powK l y z ≤ L * C.powK (l+l) x z

/-- Outside the bad likelihood event, one hit at a given noninitial time costs at
most `M L p`. The blocker can be an arbitrary function of *both* endpoints. -/
theorem pathProb_thresholdHit (l d M : ℕ) (hd₀ : 0 < d) (hd₁ : d ≤ l) {p L : ℝ}
    (hd : C.diffuse p) (hp : 0 ≤ p) (hL : 0 ≤ L)
    (B : C.F → C.F → Finset V) (card : ∀ x z, (B x z).card ≤ M) :
    C.pathProb (l+l) (fun w => C.thresholdHit l L B (w 0) (w d) (w l) (w (l+l))) ≤
      (M : ℝ)*L*p := by
  let b := l-d
  have len : d+b = l := by dsimp [b]; omega
  let R (x u y z : C.F) := (C.pi x * C.powK (l+l) x z * L) *
    (if C.labelHit (B x z) u then C.powK d x u else 0) * C.powK b u y
  have term (x u y z : C.F) : (if C.thresholdHit l L B x u y z then
      C.pi x * C.powK d x u * C.powK b u y * C.powK l y z else 0) ≤ R x u y z := by
    dsimp only [R]
    split
    next h =>
      rw [if_pos h.1]
      calc
        _ ≤ C.pi x * C.powK d x u * C.powK b u y * (L * C.powK (l+l) x z) :=
          mul_le_mul_of_nonneg_left h.2 (mul_nonneg (mul_nonneg (C.pi_nonneg x)
            (C.powK_nonneg d x u)) (C.powK_nonneg b u y))
        _ = _ := by ring
    next =>
      apply mul_nonneg _ (C.powK_nonneg b u y)
      apply mul_nonneg (mul_nonneg (mul_nonneg (C.pi_nonneg x) (C.powK_nonneg _ _ _)) hL)
      split <;> first | exact C.powK_nonneg d x u | rfl
  have rearrange (x : C.F) : (∑ u, ∑ y, ∑ z, R x u y z) = ∑ z, ∑ u, ∑ y, R x u y z := by
    calc
      _ = ∑ u, ∑ z, ∑ y, R x u y z := sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  calc
    _ = _ := by simpa only [len] using C.pathProb_four d b l (C.thresholdHit l L B)
    _ ≤ ∑ x, ∑ u, ∑ y, ∑ z, R x u y z := sum_le_sum fun x _ => sum_le_sum fun u _ =>
      sum_le_sum fun y _ => sum_le_sum fun z _ => term x u y z
    _ = ∑ x, ∑ z, (C.pi x * C.powK (l+l) x z * L) *
          ∑ u, if C.labelHit (B x z) u then C.powK d x u else 0 := by
      simp only [rearrange, R, ← Finset.mul_sum, powK_row_sum, mul_one]
    _ ≤ ∑ x, ∑ z, (C.pi x * C.powK (l+l) x z * L) * ((M:ℝ)*p) := by
      apply sum_le_sum; intro x _; apply sum_le_sum; intro z _
      exact mul_le_mul_of_nonneg_left ((C.powK_labelHit_le d hd₀ hd x (B x z)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card x z)) hp))
        (mul_nonneg (mul_nonneg (C.pi_nonneg x) (C.powK_nonneg _ _ _)) hL)
    _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum, powK_row_sum, mul_one, C.pi_sum, one_mul]; ring

/-- The corresponding hit counted back from the last flag, excluding that endpoint. -/
theorem pathProb_thresholdHit_rev (l d M : ℕ) (hd₀ : 0 < d) (hd₁ : d ≤ l) {p L : ℝ}
    (hd : C.diffuse p) (hp : 0 ≤ p) (hL : 0 ≤ L)
    (B : C.F → C.F → Finset V) (card : ∀ x z, (B x z).card ≤ M) :
    C.pathProb (l+l) (fun w => C.thresholdHit l L (fun z x => B x z)
      (w (l+l)) (w (l+l-d)) (w l) (w 0)) ≤ (M:ℝ)*L*p := by
  let b := l-d
  have len : d+b = l := by dsimp [b]; omega
  have last : l+b+d = l+l := by omega
  have mark : l+b = l+l-d := by omega
  have rev := C.pathProb_four_reverse d b l (C.thresholdHit l L (fun z x => B x z))
  rw [len,last,mark] at rev
  exact rev.symm.le.trans (C.pathProb_thresholdHit l d M hd₀ hd₁ hd hp hL _ fun z x => card x z)

/-- Some flag at time `1,...,l` hits the endpoint-dependent blocker. -/
def firstHits (l : ℕ) (B : C.F → C.F → Finset V) (w : C.Trace) : Prop :=
  ∃ i : Fin l, C.labelHit (B (w 0) (w (l+l))) (w (i.val+1))

/-- Same event in the reversed half: observed times `l,...,2l-1`. -/
def lastHits (l : ℕ) (B : C.F → C.F → Finset V) (w : C.Trace) : Prop :=
  ∃ i : Fin l, C.labelHit (B (w 0) (w (l+l))) (w (l+l-(i.val+1)))

theorem pathProb_firstHits_le (l M : ℕ) {p L : ℝ} (hd : C.diffuse p) (hp : 0 ≤ p) (hL : 0 ≤ L)
    (B : C.F → C.F → Finset V) (card : ∀ x z, (B x z).card ≤ M) :
    C.pathProb (l+l) (C.firstHits l B) ≤ C.badMass l L + (l:ℝ)*M*L*p := by
  let bad (w : C.Trace) := L * C.powK (l+l) (w 0) (w (l+l)) < C.powK l (w l) (w (l+l))
  let good (i : Fin l) (w : C.Trace) := C.thresholdHit l L B (w 0) (w (i.val+1)) (w l) (w (l+l))
  have one (i : Fin l) : C.pathProb (l+l) (good i) ≤ (M:ℝ)*L*p :=
    C.pathProb_thresholdHit l (i.val+1) M (Nat.succ_pos _) i.isLt hd hp hL B card
  have mass : C.pathProb (l+l) bad = C.badMass l L :=
    C.pathProb_three l l (fun x y z => L * C.powK (l+l) x z < C.powK l y z)
  calc
    _ ≤ C.pathProb (l+l) (fun w => bad w ∨ ∃ i, good i w) := by
      apply C.pathProb_mono_support; rintro w _ ⟨i,hit⟩
      exact or_iff_not_imp_left.mpr fun h => ⟨i,hit,le_of_not_gt h⟩
    _ ≤ _ := C.pathProb_union_le _ _ _
    _ ≤ C.badMass l L + ∑ i, C.pathProb (l+l) (good i) := add_le_add mass.le (C.pathProb_exists_le _ good)
    _ ≤ C.badMass l L + ∑ _i : Fin l, (M:ℝ)*L*p := add_le_add le_rfl (sum_le_sum fun i _ => one i)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem pathProb_lastHits_le (l M : ℕ) {p L : ℝ} (hd : C.diffuse p) (hp : 0 ≤ p) (hL : 0 ≤ L)
    (B : C.F → C.F → Finset V) (card : ∀ x z, (B x z).card ≤ M) :
    C.pathProb (l+l) (C.lastHits l B) ≤ C.badMassRev l L + (l:ℝ)*M*L*p := by
  let bad (w : C.Trace) := L * C.powK (l+l) (w (l+l)) (w 0) < C.powK l (w l) (w 0)
  let good (i : Fin l) (w : C.Trace) := C.thresholdHit l L (fun z x => B x z)
    (w (l+l)) (w (l+l-(i.val+1))) (w l) (w 0)
  have one (i : Fin l) : C.pathProb (l+l) (good i) ≤ (M:ℝ)*L*p :=
    C.pathProb_thresholdHit_rev l (i.val+1) M (Nat.succ_pos _) i.isLt hd hp hL B card
  have mass : C.pathProb (l+l) bad = C.badMassRev l L :=
    C.pathProb_three l l (fun x y z => L * C.powK (l+l) z x < C.powK l y x)
  calc
    _ ≤ C.pathProb (l+l) (fun w => bad w ∨ ∃ i, good i w) := by
      apply C.pathProb_mono_support; rintro w _ ⟨i,hit⟩
      exact or_iff_not_imp_left.mpr fun h => ⟨i,hit,le_of_not_gt h⟩
    _ ≤ _ := C.pathProb_union_le _ _ _
    _ ≤ C.badMassRev l L + ∑ i, C.pathProb (l+l) (good i) := add_le_add mass.le (C.pathProb_exists_le _ good)
    _ ≤ C.badMassRev l L + ∑ _i : Fin l, (M:ℝ)*L*p := add_le_add le_rfl (sum_le_sum fun i _ => one i)
    _ = _ := by simp [nsmul_eq_mul]; ring

end FlagWalk.Complex
