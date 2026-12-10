import Submission.Tree

/-! A recursive step on bit configurations and its effect on tree scores. -/

namespace Erdos1Tree

/-- The step is good if the root was off, or if it was on and both child steps are good. -/
def good : (h : ℕ) → (x : Bits h) → Bool
  | 0, x => !(x (root 0))
  | h + 1, x =>
    if x (root (h + 1)) then
      good h (fun i => x (left i)) && good h (fun i => x (right i))
    else true

/-- Flip the root. When turning off an internal root, always step left, and also step right
if the left step is good. -/
def step : (h : ℕ) → (x : Bits h) → Bits h
  | 0, x => fun i => !(x i)
  | h + 1, x =>
    let l : Bits h := fun i => x (left i)
    let r : Bits h := fun i => x (right i)
    if x (root (h + 1)) then
      join false (step h l) (if good h l then step h r else r)
    else join true l r

/-- Separate the change at the root from the changes in the two subtrees. -/
private theorem score_join_sub {h : ℕ} (f : V (h + 1) → ℤ) (x : Bits (h + 1))
    (b : Bool) (l r : Bits h) :
    score f (join b l r) - score f x =
      ((if b then f (root (h + 1)) else 0) - (if x (root (h + 1)) then f (root (h + 1)) else 0)) +
      ((score (fun i => f (left i)) l - score (fun i => f (left i)) (fun i => x (left i))) +
       (score (fun i => f (right i)) r - score (fun i => f (right i)) (fun i => x (right i)))) := by
  simp only [score_succ, add_sub_add_comm]
  rfl

theorem step_w (h : ℕ) (x : Bits h) :
    score (w h) (step h x) - score (w h) x = if good h x then q h else q h - (M h : ℤ) := by
  induction h with
  | zero => cases hb : x (root 0) <;> norm_num [score_zero, step, good, hb]
  | succ h ih =>
    cases hb : x (root (h + 1)) with
    | false => simp [step, good, hb, score_join_sub]
    | true =>
      cases hl : good h (fun i => x (left i))
      case' true => cases hr : good h (fun i => x (right i))
      all_goals
        simp [step, good, score_join_sub, score_mul, ← mul_sub, q_succ, M_succ, *]
        ring

theorem step_harmonic {h} {f : V h → ℤ} (hf : Harmonic h f) (x : Bits h)
    (hx : good h x = true) : score f (step h x) - score f x = f (root h) := by
  induction h with
  | zero => cases hb : x (root 0) <;> simp [step, good, hb, score_zero] at hx ⊢
  | succ h ih =>
    cases hb : x (root (h + 1)) with
    | false => simp [step, hb, score_join_sub]
    | true =>
      obtain ⟨he, hL, hR⟩ := hf
      obtain ⟨gl, gr⟩ : good h (fun i => x (left i)) = true ∧ good h (fun i => x (right i)) = true := by
        simpa [good, hb] using hx
      simp [step, hb, gl, score_join_sub, ih hL _ gl, ih hR _ gr, he]
      ring

end Erdos1Tree
