import FormalConjecturesUtil

/-!
# Negative continued fractions: explicit denominator-decreasing descent

`step n β = 1/(n+2-β)` is the graph operation of length `ell=n+1`.
For `0<β<1`, `parent β = ceil(1/β)-1/β` has reduced denominator EXACTLY
`β.num.natAbs < β.den`, including the terminal parent zero. `word` is an
actual well-founded recursive finite operation word, not a density closure
postulate. The head is the LAST operation, so evaluate from the tail.
-/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Erdos571.SplitApex.Rational

def step (n : ℕ) (β : ℚ) : ℚ := 1 / ((n : ℚ)+2-β)

def eval : List ℕ → ℚ
  | [] => 0
  | n :: w => step n (eval w)

/-- Number of middles in the last operation (path length is one larger). -/
def lastMiddles (β : ℚ) : ℕ := ⌈1/β⌉₊ - 2

/-- Inverse negative-CF step, using the natural ceiling. -/
def parent (β : ℚ) : ℚ := (⌈1/β⌉₊ : ℚ) - 1/β

theorem reduced_parameters (β : ℚ) (h0 : 0 ≤ β) (h1 : β < 1) :
    β.num.natAbs < β.den ∧ β = (β.num.natAbs : ℚ)/β.den := by
  have hn := Rat.num_nonneg.mpr h0
  have hc : (β.num.natAbs : ℚ) = (β.num : ℚ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hn]
  have he : β = (β.num.natAbs : ℚ)/β.den := by rw [hc,Rat.num_div_den]
  have hd : (0 : ℚ) < β.den := by exact_mod_cast β.den_pos
  refine ⟨?_,he⟩
  have hp := (div_lt_one hd).mp (he ▸ h1)
  exact_mod_cast hp

/-- The inverse digit is at least two, hence its length is positive. -/
theorem ceil_reciprocal_ge_two (β : ℚ) (h0 : 0 < β) (h1 : β < 1) :
    2 ≤ ⌈1/β⌉₊ := by
  have h : (1 : ℚ) < 1/β := (lt_div_iff₀ h0).mpr (by simpa using h1)
  have hh : 1 < ⌈1/β⌉₊ := Nat.lt_ceil.mpr h
  omega

theorem parent_nonneg (β : ℚ) : 0 ≤ parent β :=
  sub_nonneg.mpr (Nat.le_ceil _)

theorem parent_lt_one (β : ℚ) (h0 : 0 < β) : parent β < 1 := by
  have hc := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ 1/β by positivity)
  unfold parent
  linarith

/-- **Exact reduced denominator**, not merely a chosen unreduced denominator. -/
theorem parent_den (β : ℚ) (h0 : 0 < β) : (parent β).den = β.num.natAbs := by
  rw [parent,Rat.natCast_sub_den,one_div,Rat.den_inv_of_ne_zero h0.ne']

/-- The termination measure decreases strictly at every positive input. -/
theorem parent_den_lt (β : ℚ) (h0 : 0 < β) (h1 : β < 1) :
    (parent β).den < β.den := by
  rw [parent_den β h0]
  exact (reduced_parameters β h0.le h1).1

theorem reconstruct (β : ℚ) (h0 : 0 < β) (h1 : β < 1) :
    step (lastMiddles β) (parent β) = β := by
  have hc := ceil_reciprocal_ge_two β h0 h1
  have hn : (lastMiddles β : ℚ)+2 = (⌈1/β⌉₊ : ℚ) := by
    exact_mod_cast (Nat.sub_add_cancel hc)
  simp only [step,hn,parent,sub_sub_cancel,one_div_one_div]

/-- A computable-description recursion on reduced denominator. -/
def word (β : ℚ) : List ℕ :=
  if _h : 0 < β ∧ β < 1 then lastMiddles β :: word (parent β) else []
termination_by β.den
decreasing_by exact parent_den_lt β _h.1 _h.2

/-- All rationals in `[0,1)` are generated from the rooted-edge increment zero. -/
theorem word_correct (β : ℚ) (h0 : 0 ≤ β) (h1 : β < 1) : eval (word β) = β := by
  induction hd : β.den using Nat.strong_induction_on generalizing β with
  | h d ih =>
    by_cases hz : β = 0
    · subst β
      rw [word]
      norm_num [eval]
    · have hp : 0 < β := lt_of_le_of_ne h0 (Ne.symm hz)
      rw [word, dif_pos ⟨hp,h1⟩,eval]
      rw [ih (parent β).den (by rw [← hd]; exact parent_den_lt β hp h1)
        (parent β) (parent_nonneg β) (parent_lt_one β hp) rfl]
      exact reconstruct β hp h1

theorem step_range (n : ℕ) (β : ℚ) (_h0 : 0 ≤ β) (h1 : β < 1) :
    0 < step n β ∧ step n β < 1 := by
  have hd : (1 : ℚ) < (n : ℚ)+2-β := by have := (Nat.cast_nonneg n : (0 : ℚ) ≤ n); linarith
  exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr hd⟩

theorem eval_range (w : List ℕ) : 0 ≤ eval w ∧ eval w < 1 := by
  induction w with
  | nil => norm_num [eval]
  | cons n w ih =>
    have h := step_range n (eval w) ih.1 ih.2
    exact ⟨h.1.le,h.2⟩

theorem word_nonempty (β : ℚ) (h0 : 0 < β) (h1 : β < 1) : word β ≠ [] := by
  rw [word,dif_pos ⟨h0,h1⟩]
  simp

/-- Abstract closure usable independently of the graph construction or any upper theorem. -/
theorem closure (Q : ℚ → Prop) (seed : Q 0)
    (grow : ∀ n β, 0 ≤ β → β < 1 → Q β → Q (step n β))
    (β : ℚ) (h0 : 0 ≤ β) (h1 : β < 1) : Q β := by
  rw [← word_correct β h0 h1]
  generalize word β = w
  induction w with
  | nil => exact seed
  | cons n w ih => exact grow n (eval w) (eval_range w).1 (eval_range w).2 ih

end Erdos571.SplitApex.Rational
