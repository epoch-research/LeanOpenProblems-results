import Submission.Averages
import Submission.WalkStep
import Submission.SignMean

/-!
# A bound for centered walks

Take the mean over the origin of the walk. For each entry of the `k`th power
we may include a product of past signs. At the bottom of the recursion the
complete mean of this product is computed by CRT. During the recursion we pay
for a new prime or a new residue as prescribed by `fee`; `potential` controls
the previously paid-for residues that can be visited again without cost.
-/

noncomputable section
namespace ET.Walk
open Finset Real
variable {V : Type*} [Fintype V] [DecidableEq V]
  {P : Finset ℕ} {pos : V → ℕ} {w : V → ℕ → V → ℝ} {B : ℝ} {L : ℕ}

lemma signs_cons (l : History) (p x i : ℕ) :
    signs ((p,i%p)::l) x = mark p (x+i) * signs l x := by
  simp [signs, mark_add_mod]

/-- Peel the first matrix factor off the sum over walks, transferring the
sign attached to the departure point to the history. -/
lemma first_step (P : Finset ℕ) (pos : V → ℕ) (w : V → ℕ → V → ℝ)
    (k : ℕ) (l : History) (i j : V) :
    (avg (period P) fun x ↦ signs l x * (kernel P pos w x ^ (k+1)) i j) =
      ∑ p ∈ P, ∑ u, w i p u *
        avg (period P) fun x ↦ signs ((p,pos i%p)::l) x * (kernel P pos w x ^ k) u j := by
  simp_rw [← mul_avg, ← avg_sum]
  refine avg_congr fun x _ ↦ ?_
  rw [pow_succ', Matrix.mul_apply, mul_sum, sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  change signs l x * ((∑ p ∈ P, w i p u * mark p (x+pos i)) *
    (kernel P pos w x ^ k) u j) = _
  rw [sum_mul, mul_sum]
  exact sum_congr rfl fun p _ ↦ by rw [signs_cons]; ring

lemma one_le_potential (P : Finset ℕ) (l : History) (x : ℕ) : 1 ≤ potential P l x := by
  rw [potential]
  exact le_add_of_nonneg_right <| sum_nonneg fun _ _ ↦ by split <;> norm_num

theorem walk_mean (hp : ∀ p ∈ P, Nat.Prime p) (hH : 1 ≤ mass P)
    (hL : ∀ p ∈ P, L ≤ p) (hB : 0 < B) (hr : Rows P pos w B L)
    (k : ℕ) (l : History) (hv : Valid P l) (hl : l.length + k = L) (i j : V) :
    |avg (period P) (fun x ↦ signs l x * (kernel P pos w x ^ k) i j)| ≤
      ((2 * √(mass P))^L * (6*B)^k) * (fee (mass P) l * potential P l (pos i)) := by
  induction k generalizing l i with
  | zero =>
    rw [pow_zero, mul_one]
    have ha := sign_mean product_means hp hH hv
    simp only [Nat.add_zero] at hl
    rw [hl] at ha
    refine le_trans ?_ (le_trans ha ?_)
    · by_cases h : i = j
      · simp [h]
      · simp [h, avg]
    · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
        (WS.fee_nonneg (zero_le_one.trans hH) _) (one_le_potential ..)) (by positivity)
  | succ k ih =>
    let A := (2 * √(mass P))^L * (6*B)^k
    have hA : 0 ≤ A := by dsimp [A]; positivity
    let l' := fun p ↦ (p,pos i%p)::l
    have hv' (p : ℕ) (hpp : p ∈ P) : Valid P (l' p) := by
      intro a h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨hpp, Nat.mod_lt _ (hp p hpp).pos⟩
      · exact hv a h
    rw [first_step]
    calc
      _ ≤ A * ∑ p ∈ P, ∑ u, w i p u * (fee (mass P) (l' p) * potential P (l' p) (pos u)) := by
        rw [mul_sum]
        refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p hpp ↦ ?_)
        rw [mul_sum]
        refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun u _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hr.nonneg i p hpp u), mul_left_comm A]
        exact mul_le_mul_of_nonneg_left (ih (l' p) (hv' p hpp) (by simp only [l', List.length_cons]; omega) u)
          (hr.nonneg i p hpp u)
      _ ≤ A * (6*B * (fee (mass P) l * potential P l (pos i))) :=
        mul_le_mul_of_nonneg_left (step_bound hp hH hL hB hr hv (by omega) i) hA
      _ = _ := by simp only [A, pow_succ, mul_assoc]

/-- Complete mean of the trace, with no restrictions on the size of the
primes other than `p ≥ L`. -/
theorem trace_mean (hp : ∀ p ∈ P, Nat.Prime p) (hH : 1 ≤ mass P)
    (hL : ∀ p ∈ P, L ≤ p) (hB : 0 < B) (hr : Rows P pos w B L) :
    (avg (period P) fun x ↦ Matrix.trace (kernel P pos w x ^ L)) ≤
      Fintype.card V * (12 * B * √(mass P)) ^ L := by
  simp only [Matrix.trace, Matrix.diag_apply, avg_sum]
  refine (sum_le_sum (s := univ) (g := fun _ ↦ (12 * B * √(mass P)) ^ L) ?_).trans_eq ?_
  · intro i _
    have hw := walk_mean hp hH hL hB hr L [] (by simp [Valid]) (by simp) i i
    simp only [signs, List.map_nil, List.prod_nil, one_mul] at hw
    refine (le_abs_self _).trans (hw.trans_eq ?_)
    simp [fee, labels, potential, ← mul_pow, show 2 * √(mass P) * (6*B) = 12 * B * √(mass P) by ring]
  · rw [sum_const, card_univ, nsmul_eq_mul]

end ET.Walk
