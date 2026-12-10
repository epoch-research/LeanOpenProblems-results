import Submission.Proof.Packet126Moment

/-! # Truncate whole lists, conditionally on a fixed record

Markov is applied to the *number of trial symbols* at an individual target.
Only then average the erased targets in this row's bank. There is no claim
that the moment is small at every prime. Outputs use the rational
`Width` / `Fits` of LinePack125 directly.
-/
namespace Erdos970.Research.Packet126
open Finset LinePack125
noncomputable section

abbrev Score := (q : ℕ) → ZMod q → ℝ

def candidates (F : Score) (τ : ℝ) : Menu := fun q =>
  if h : q = 0 then ∅ else
    have : NeZero q := ⟨h⟩
    univ.filter fun v => τ ≤ F q v

def truncate (A : Menu) (S : ℕ) : Menu := fun q => if (A q).card ≤ S then A q else ∅

theorem truncate_width (A : Menu) (B : Bank) (S : ℕ) : Width B (truncate A S) S := by
  intro q _; unfold truncate; split_ifs <;> simp_all

def erased (B : Bank) (A : Menu) (S : ℕ) : ℝ :=
  ∑ q ∈ B.Q, if S < (A q).card then (B.weight q : ℝ) else 0

def alphabetMoment (F : Score) (l q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    have : NeZero q := ⟨h⟩
    ∑ v : ZMod q, F q v ^ l

/-- At a fixed record, price of all targets whose *whole lists* are erased. -/
theorem erased_bound (B : Bank) (F : Score) (l S : ℕ) {τ : ℝ} (ht : 0 < τ)
    (hn : ∀ q ∈ B.Q, ∀ v, 0 ≤ F q v) :
    erased B (candidates F τ) S ≤ (∑ q ∈ B.Q, (B.weight q : ℝ) * alphabetMoment F l q) /
      ((S+1 : ℕ) * τ^l) := by
  have cost : (0 : ℝ) < (S+1 : ℕ) * τ^l := by positivity
  apply (le_div_iff₀ cost).mpr
  rw [erased, sum_mul]
  apply sum_le_sum; intro q hq
  have qp := B.prime q hq
  let : Fact q.Prime := ⟨qp⟩
  have hw : 0 ≤ (B.weight q : ℝ) := by exact_mod_cast B.nonneg q hq
  have m : 0 ≤ alphabetMoment F l q := by
    simp only [alphabetMoment, dif_neg qp.ne_zero]; exact sum_nonneg fun v _ => pow_nonneg (hn q hq v) _
  split_ifs with her
  · apply mul_le_mul_of_nonneg_left _ hw
    calc _ ≤ ((candidates F τ q).card : ℝ) * τ^l :=
               mul_le_mul_of_nonneg_right (by exact_mod_cast her) (by positivity)
         _ = ∑ _ ∈ candidates F τ q, τ^l := by simp [nsmul_eq_mul]
         _ ≤ ∑ v ∈ candidates F τ q, F q v ^ l := by
               refine sum_le_sum fun v hv => pow_le_pow_left₀ ht.le ?_ l
               simp only [candidates, dif_neg qp.ne_zero, mem_filter] at hv
               exact hv.2
         _ ≤ alphabetMoment F l q := by
               simp only [alphabetMoment, dif_neg qp.ne_zero]
               exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => pow_nonneg (hn q hq v) _
  · simpa only [zero_mul] using mul_nonneg hw m

/-- Absolute true score yields hits to the truncated menu. The budget is
conditional: no averaging over owners or over fitting packets. -/
theorem fits_of_score (B : Bank) (g : Glyph) (p : ℕ) (F : Score) (S : ℕ) {τ : ℝ} (ht : 0 ≤ τ)
    {ρ : ℚ} (hb : ∀ q ∈ B.Q, F q (g q p) ≤ 1)
    (high : (ρ : ℝ) + τ + erased B (candidates F τ) S ≤ ∑ q ∈ B.Q, (B.weight q : ℝ) * F q (g q p)) :
    Fits B g (truncate (candidates F τ) S) ρ p := by
  let A := candidates F τ
  let M := truncate A S
  let hits := ∑ q ∈ B.Q, if g q p ∈ M q then B.weight q else 0
  have price : ∑ q ∈ B.Q, (B.weight q : ℝ) * F q (g q p) ≤ τ + erased B A S + (hits : ℝ) := calc
    _ ≤ ∑ q ∈ B.Q, ((B.weight q : ℝ)*τ + (if S < (A q).card then (B.weight q : ℝ) else 0) +
        (if g q p ∈ M q then (B.weight q : ℝ) else 0)) := by
      apply sum_le_sum; intro q hq
      have hw : (0 : ℝ) ≤ B.weight q := by exact_mod_cast B.nonneg q hq
      have wt := mul_nonneg hw ht
      have atMost := mul_le_mul_of_nonneg_left (hb q hq) hw
      rw [mul_one] at atMost
      split_ifs with h1 h2 h2
      · linarith
      · linarith
      · linarith
      · have notin : g q p ∉ A q := by simpa [M,truncate,le_of_not_gt h1] using h2
        have hq0 := (B.prime _ hq).ne_zero
        have below : F q (g q p) ≤ τ := by
          simp [A,candidates,hq0] at notin; exact notin.le
        linarith [mul_le_mul_of_nonneg_left below hw]
    _ = _ := by
      have tot : (∑ q ∈ B.Q, (B.weight q : ℝ)) = 1 := by exact_mod_cast B.total
      simp [sum_add_distrib, ← sum_mul, tot, erased, hits, apply_ite (fun x : ℚ => (x : ℝ))]
  change ρ ≤ hits
  exact_mod_cast (show (ρ : ℝ) ≤ hits by change _ + _ + erased B A S ≤ _ at high; linarith)

end
end Erdos970.Research.Packet126
