import Submission.FlagEntropyKernel713

/-! # Finite stationary walk law on actual trajectories

`walkRun k n w` extends the prefix through time `n` by `k` transitions, writing the
new flags at their natural time indices. It is only a finite iterated sum. The
continuation outside the observed interval is irrelevant to all the marked-time laws.
-/
set_option warningAsError true

namespace FlagWalk.Complex
open Finset Function
set_option linter.style.openClassical false
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} (C : FlagWalk.Complex G)
abbrev Trace := ℕ → C.F

noncomputable def walkRun : ℕ → ℕ → C.Trace → (C.Trace → ℝ) → ℝ
  | 0, _, w, f => f w
  | k+1, n, w, f => ∑ y, C.K (w n) y * walkRun k (n+1) (update w (n+1) y) f

/-- Stationary expectation of a path functional. -/
noncomputable def pathLaw (t : ℕ) (f : C.Trace → ℝ) : ℝ :=
  ∑ x, C.pi x * C.walkRun t 0 (fun _ => x) f

/-- Mass of a path event; no conditioning, including at zero-weight endpoints. -/
noncomputable def pathProb (t : ℕ) (E : C.Trace → Prop) : ℝ :=
  C.pathLaw t (fun w => if E w then 1 else 0)

/-- The continuation rule (exact factorization over an arbitrary cut). -/
theorem walkRun_split (a b n : ℕ) (w : C.Trace) (f : C.Trace → ℝ) :
    C.walkRun (a+b) n w f = C.walkRun a n w (fun u => C.walkRun b (n+a) u f) := by
  induction a generalizing n w with
  | zero => simp [walkRun]
  | succ a ih =>
    rw [Nat.succ_add, walkRun, walkRun]
    apply sum_congr rfl
    intro y _
    rw [ih, show n+1+a = n+(a+1) by omega]

/-- Pointwise comparison is needed only on prefixes of strictly positive weight. -/
theorem walkRun_mono_support (k n : ℕ) (w : C.Trace) (f g : C.Trace → ℝ)
    (h : ∀ u : C.Trace, (∀ i ≤ n, u i = w i) →
      (∀ j, n ≤ j → j < n+k → 0 < C.K (u j) (u (j+1))) → f u ≤ g u) :
    C.walkRun k n w f ≤ C.walkRun k n w g := by
  induction k generalizing n w with
  | zero => exact h w (by simp) (by omega)
  | succ k ih =>
    apply sum_le_sum
    intro y _
    rcases (C.K_nonneg (w n) y).eq_or_lt with hz | hp
    · simp only [← hz, zero_mul, le_refl]
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply ih
    intro u pre steps
    apply h
    · intro i hi
      rw [pre i (by omega), update_of_ne (by omega : i ≠ n+1)]
    · intro j low high
      by_cases e : j = n
      · subst j
        rw [pre n (by omega), pre (n+1) le_rfl, update_self, update_of_ne (by omega : n ≠ n+1)]
        exact hp
      · exact steps j (by omega) (by omega)

theorem pathLaw_mono_support (t : ℕ) (f g : C.Trace → ℝ)
    (h : ∀ w : C.Trace, (∀ j < t, 0 < C.K (w j) (w (j+1))) → f w ≤ g w) :
    C.pathLaw t f ≤ C.pathLaw t g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (C.walkRun_mono_support t 0 _ f g fun w _ ok => h w fun j hj => ok j (Nat.zero_le _) (by omega))
    (C.pi_nonneg x)

private theorem walkRun_plus (k n : ℕ) (w : C.Trace) (f g : C.Trace → ℝ) :
    C.walkRun k n w (fun u => f u + g u) = C.walkRun k n w f + C.walkRun k n w g := by
  induction k generalizing n w with
  | zero => rfl
  | succ k ih => simp only [walkRun, ih, mul_add, sum_add_distrib]

theorem pathLaw_plus (t : ℕ) (f g : C.Trace → ℝ) :
    C.pathLaw t (fun u => f u + g u) = C.pathLaw t f + C.pathLaw t g := by
  simp only [pathLaw, walkRun_plus, mul_add, sum_add_distrib]

private theorem walkRun_sum {I : Type*} [Fintype I] (k n : ℕ) (w : C.Trace) (f : I → C.Trace → ℝ) :
    C.walkRun k n w (fun u => ∑ i, f i u) = ∑ i, C.walkRun k n w (f i) := by
  induction k generalizing n w with
  | zero => rfl
  | succ k ih => simp only [walkRun, ih, Finset.mul_sum]; exact sum_comm

theorem pathLaw_sum {I : Type*} [Fintype I] (t : ℕ) (f : I → C.Trace → ℝ) :
    C.pathLaw t (fun u => ∑ i, f i u) = ∑ i, C.pathLaw t (f i) := by
  simp only [pathLaw, walkRun_sum, Finset.mul_sum]; exact sum_comm

theorem pathProb_mono_support (t : ℕ) {E H : C.Trace → Prop}
    (h : ∀ w : C.Trace, (∀ j < t, 0 < C.K (w j) (w (j+1))) → E w → H w) :
    C.pathProb t E ≤ C.pathProb t H := by
  apply C.pathLaw_mono_support
  intro w pos
  by_cases e : E w
  · simp [e,h w pos e]
  · simp only [if_neg e]; split <;> norm_num

theorem pathProb_union_le (t : ℕ) (E H : C.Trace → Prop) :
    C.pathProb t (fun w => E w ∨ H w) ≤ C.pathProb t E + C.pathProb t H := by
  unfold pathProb
  rw [← pathLaw_plus]
  apply C.pathLaw_mono_support
  intro w _
  by_cases he : E w <;> by_cases hh : H w <;> norm_num [he,hh]

theorem pathProb_exists_le {I : Type*} [Fintype I] (t : ℕ) (E : I → C.Trace → Prop) :
    C.pathProb t (fun w => ∃ i, E i w) ≤ ∑ i, C.pathProb t (E i) := by
  unfold pathProb
  rw [← pathLaw_sum]
  apply C.pathLaw_mono_support
  intro w _
  have nn (i : I) : (0:ℝ) ≤ if E i w then 1 else 0 := by split <;> norm_num
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    simpa only [if_pos hi] using single_le_sum (fun i _ => nn i) (mem_univ i)
  next => exact sum_nonneg fun i _ => nn i

/-- Integrate one marked endpoint, allowing all earlier prefix observations to be frozen. -/
theorem walkRun_endpoint (k n : ℕ) (w : C.Trace) (f : C.Trace → ℝ) (g : C.F → ℝ)
    (h : ∀ u : C.Trace, (∀ i ≤ n, u i = w i) → f u = g (u (n+k))) :
    C.walkRun k n w f = ∑ z, C.powK k (w n) z * g z := by
  induction k generalizing n w with
  | zero => simpa [walkRun, ite_mul] using h w (by simp)
  | succ k ih =>
    calc
      _ = ∑ y, C.K (w n) y * ∑ z, C.powK k y z * g z := by
        apply sum_congr rfl
        intro y _
        congr 1
        convert ih (n+1) (update w (n+1) y) (fun u pre => ?_) using 1
        · simp
        rw [show n+1+k = n+(k+1) by omega]
        exact h u fun i hi => (pre i (by omega)).trans (update_of_ne (by omega : i ≠ n+1) ..)
      _ = _ := by simp only [powK_succ, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact sum_comm

end
end FlagWalk.Complex
