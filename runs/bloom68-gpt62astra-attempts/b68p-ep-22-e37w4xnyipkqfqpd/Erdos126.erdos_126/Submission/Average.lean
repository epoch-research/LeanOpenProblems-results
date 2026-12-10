import Submission.Kernel
import Submission.Local
import Submission.Height

/-!
# The average height bound

All local kernels have nonnegative sum on a square `B × B`. Since their sum
is nonpositive off the diagonal, the sum of *one* local kernel on `B × B`
is bounded by the total diagonal budget. Apply this to each of the two colour
classes for a prime. The negative of the sum across colours is bounded by
the sum within colours, and controls that prime's contribution to the height.
-/

namespace Erdos126Aux

private def block (B : Finset ℕ) (k : ℕ → ℕ → ℝ) := ∑ a ∈ B, ∑ b ∈ B, k a b

private theorem sum_block (B S : Finset ℕ) (k : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ S, block B (k p) = block B (fun a b => ∑ p ∈ S, k p a b) := by
  unfold block
  rw [Finset.sum_comm (s := S) (t := B)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A two-colouring splits a square into two monochromatic squares and the
cross terms. Bound the latter from below using nonnegativity on the full square. -/
private theorem neg_cross_le (A : Finset ℕ) (k : ℕ → ℕ → ℝ) (c : ℕ → Bool) {M : ℝ}
    (hpos : 0 ≤ block A k) (hsub : ∀ B ⊆ A, block B k ≤ (B.card : ℝ) * M) :
    block A (fun a b => if c a = c b then 0 else -k a b) ≤ A.card * M := by
  classical
  let U := A.filter (fun a => c a = true)
  let V := A.filter (fun a => c a = false)
  have hmono : block A (fun a b => if c a = c b then k a b else 0) = block U k + block V k := by
    simp only [U, V, block, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases hca : c a <;> simp only [Bool.false_eq_true, Bool.true_eq_false, zero_add, add_zero, ↓reduceIte] <;>
      exact Finset.sum_congr rfl fun b _ => by cases hcb : c b <;> rfl
  have hcross : block A (fun a b => if c a = c b then 0 else -k a b) + block A k =
      block A (fun a b => if c a = c b then k a b else 0) := by
    simp only [block, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      by_cases h : c a = c b <;> simp [h]
  have hcard : (U.card : ℝ) + V.card = A.card := by
    exact_mod_cast (by simpa only [Bool.not_eq_true] using
      (Finset.card_filter_add_card_filter_not (s := A) (fun a => c a = true)) : U.card + V.card = A.card)
  calc
    _ ≤ block A (fun a b => if c a = c b then 0 else -k a b) + block A k := le_add_of_nonneg_right hpos
    _ = block U k + block V k := hcross.trans hmono
    _ ≤ U.card * M + V.card * M := add_le_add (hsub U (Finset.filter_subset _ _)) (hsub V (Finset.filter_subset _ _))
    _ = A.card * M := by rw [← add_mul, hcard]

/-- One common cutoff controls the average height with only a quadratic
loss in the number of available primes. -/
theorem average_height (A S : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, Nat.Prime p)
    (hfac : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) {H : ℝ}
    (h₂ : Real.log 2 ≤ H) (hdiam : ∀ a ∈ A, ∀ b ∈ A, height a b ≤ H) :
    (∑ a ∈ A, ∑ b ∈ A, height a b) ≤ 4 * (A.card : ℝ) * (S.card : ℝ)^2 * H := by
  classical
  let T := H + Real.log 2
  have hl₂ : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  have hT : 0 ≤ T := add_nonneg (hl₂.trans h₂) hl₂
  have hpos (B : Finset ℕ) (hB : B ⊆ A) (p : ℕ) (hp : p ∈ S) : 0 ≤ block B (kern T p) := by
    refine kern_sum_nonneg B (hS p hp) (fun a ha => hA a (hB ha)) hT ?_ ?_
    · intro a ha b hb _
      exact (weight_le_height_add (hS p hp) (hA a (hB ha)) (hA b (hB hb))).trans
        (add_le_add_left (hdiam a (hB ha) b (hB hb)) _)
    · intro a ha b hb hne
      exact (diffWeight_le_height (hS p hp) (hA a (hB ha)) (hA b (hB hb)) hne).trans
        ((hdiam a (hB ha) b (hB hb)).trans (le_add_of_nonneg_right hl₂))
  have hsub (p : ℕ) (hp : p ∈ S) (B : Finset ℕ) (hB : B ⊆ A) :
      block B (kern T p) ≤ B.card * (S.card * T) := by
    calc
      _ ≤ ∑ q ∈ S, block B (kern T q) := Finset.single_le_sum (hpos B hB) hp
      _ = block B (fun a b => ∑ q ∈ S, kern T q a b) := sum_block ..
      _ ≤ block B (fun a b => if a = b then S.card * T else 0) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        by_cases h : a = b
        · simp [kern, h, nsmul_eq_mul]
        · exact (sum_kern_nonpos S (T := T) (hA a (hB ha)) (hA b (hB hb)) h
            (hfac a (hB ha) b (hB hb) h)).trans_eq (if_neg h).symm
      _ = _ := by simp [block, nsmul_eq_mul]
  choose! c hc using (fun p hp => exists_colour (hS p hp))
  let X (p a b : ℕ) : ℝ := if c p a = c p b then 0 else -kern T p a b
  have hcross (p : ℕ) (hp : p ∈ S) : block A (X p) ≤ A.card * (S.card * T) :=
    neg_cross_le A (kern T p) (c p) (hpos A (fun _ h => h) p hp) (hsub p hp)
  let err (p : ℕ) : ℝ := if p = 2 then Real.log 2 else 0
  have herr : (∑ p ∈ S, err p) ≤ Real.log 2 := by
    simp only [err, Finset.sum_ite_eq']
    split_ifs <;> linarith only [hl₂]
  have hw (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) (hne : a ≠ b) (p : ℕ) (hp : p ∈ S) :
      weight p a b ≤ X p a b + err p := by
    have hdepth := hc p hp (hA a ha) (hA b hb) hne
    have hlim : ((if p = 2 then 1 else 0 : ℕ) : ℝ) * Real.log p = err p := by
      by_cases he : p = 2 <;> simp [err, he]
    by_cases h : c p a = c p b
    · rw [if_pos h] at hdepth
      simpa only [X, if_pos h, zero_add, weight, ← hlim] using
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdepth : (plusDepth p a b : ℝ) ≤ _)
          (Real.log_natCast_nonneg p))
    · rw [if_neg h] at hdepth
      have hh := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdepth : (minusDepth p a b : ℝ) ≤ _)
          (Real.log_natCast_nonneg p)).trans_eq hlim
      change diffWeight p a b ≤ err p at hh
      simp only [X, if_neg h, kern, if_neg hne]
      linarith only [hh]
  have hpair (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) : height a b / 2 ≤ ∑ p ∈ S, X p a b := by
    by_cases he : a = b
    · simp [he, X, height_self]
    have hhalf := half_height_le_sum_weight S (hA a ha) (hA b hb) (hfac a ha b hb he)
    have hh := Finset.sum_le_sum (hw a ha b hb he)
    rw [Finset.sum_add_distrib] at hh
    linarith only [hhalf, hh, herr]
  have hhalfBudget : (∑ a ∈ A, ∑ b ∈ A, height a b) / 2 ≤ S.card * (A.card * (S.card * T)) := by
    calc
      _ = ∑ a ∈ A, ∑ b ∈ A, height a b / 2 := by simp_rw [Finset.sum_div]
      _ ≤ block A (fun a b => ∑ p ∈ S, X p a b) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum (hpair a ha)
      _ = ∑ p ∈ S, block A (X p) := (sum_block A S X).symm
      _ ≤ ∑ _p ∈ S, A.card * (S.card * T) := Finset.sum_le_sum hcross
      _ = _ := by simp [nsmul_eq_mul]
  have hT' : T ≤ 2 * H := by dsimp [T]; linarith only [h₂]
  calc
    _ ≤ 2 * ((A.card : ℝ) * S.card^2) * T := by linarith only [hhalfBudget]
    _ ≤ 2 * ((A.card : ℝ) * S.card^2) * (2 * H) := by gcongr
    _ = _ := by ring

end Erdos126Aux
