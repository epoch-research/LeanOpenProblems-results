import Submission.ChartLimit
import Submission.CutMasks

/-! # Signed quadratic tail estimates for the physical Bernoulli law -/

namespace Erdos66.Roll.Chart
open Finset Real MeasureTheory CutMasks

/-- Projection onto a finite set of keys, in the form of a Bernoulli mass sum. -/
theorem maskLaw_on (q : Key→unitInterval) (S : Finset Key) (f : (S→Bool)→Prop) [DecidablePred f] :
    (maskLaw q).real {ω | f (S.restrict ω)} =
      ∑ x : S→Bool, if f x then GatedLaplace.mass (fun i : S => (q i:ℝ)) x else 0 := by
  classical
  rw [maskLaw_test q S (fun ω => f (S.restrict ω))]
  · simp only [probTest,GatedLaplace.mass]
    apply sum_congr rfl; intro x _
    have H : S.restrict (completeMask S x) = x := by ext i; simp [completeMask,restrict]
    by_cases hx : f x
    · rw [if_pos hx, if_pos (H.symm ▸ hx)]
    · rw [if_neg hx, if_neg (H.symm ▸ hx)]
  · intro ω ω' he
    have H : S.restrict ω = S.restrict ω' := funext (fun i => he i i.2)
    rw [H]

/-- Actual masked quadratic form score over finitely many chart keys. -/
noncomputable def formRV (S : Finset Key) (w : S→S→ℝ) (ω : Key→Bool) : ℝ :=
  form w (fun i => val (ω i))

/-- The signed centered exponent hypothesis implies a two-sided tail for the physical, infinite
mask law. `N` is the stage bad event, possibly depending on keys far outside `S`. -/
theorem maskLaw_abs_tail_le (q : Key→unitInterval) (S : Finset Key) (w : S→S→ℝ)
    (N : Set (Key→Bool)) (m : ℕ) (t a B : ℝ) (ht : 0 ≤ t) (hm : 0 < m)
    (hw : ∀i,w i i=0)
    (hGate : ∀ω, ω ∉ N → ∀j, (univ.filter (fun i:S => ω i=true ∧ w i j≠0)).card ≤ m)
    (hB : ∀s : ℝ, (s=t ∨ s= -t) → ∀c,
      ((∑ i:S, (q i:ℝ)*(exp (GatedLaplace.reveal (fun i:S => (q i:ℝ)) (cut c w) m (4*s) i)-1))
        - (4*s)*form (cut c w) (fun i:S => (q i:ℝ))) ≤ B) :
    (maskLaw q).real ({ω | a ≤ |formRV S w ω - form w (fun i:S => (q i:ℝ))|} \ N) ≤
      2 * exp (B-t*a) := by
  classical
  let p (i:S) : ℝ := q i
  let G (x:S→Bool) := ∀j, (univ.filter (fun i:S => x i=true ∧ w i j≠0)).card ≤ m
  let f (x:S→Bool) := G x ∧ a ≤ |form w (fun i => val (x i)) - form w p|
  have H : (maskLaw q).real ({ω | a ≤ |formRV S w ω - form w p|} \ N) ≤
      (maskLaw q).real {ω | f (S.restrict ω)} := by
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω h; exact ⟨hGate ω h.2, h.1⟩
  refine H.trans <| le_trans (le_of_eq (maskLaw_on q S f)) ?_
  exact abs_tail_le p w G m t a B ht hm (fun i => (q i).2) hw (fun _ h => h) hB

end Erdos66.Roll.Chart
