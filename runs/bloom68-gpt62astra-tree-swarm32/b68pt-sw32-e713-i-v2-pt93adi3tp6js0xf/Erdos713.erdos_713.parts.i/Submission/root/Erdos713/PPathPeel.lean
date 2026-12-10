import Submission.Erdos713.PPath

namespace E713.PPath.Peel
open Finset
variable {V W : Type*}
abbrev Gate (V : Type*) := V × (V × V × V)

theorem preAt_snoc {k : ℕ} (a : V) (r : Trace k V) (g : Gate V) (j : Fin (k+1)) :
    preAt a (Fin.snoc r g) j.castSucc = preAt a r j := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [preAt]
  · simp [preAt, Fin.castSucc_succ]

/-- Weight of the internal gates; the final cross step is not yet included. -/
noncomputable def wt₀ {k : ℕ} (P : V → V → (V × V × V) → ℝ) (a : V) (r : Trace k V) : ℝ :=
  ∏ i, P (preAt a r i.castSucc) (r i).1 (r i).2

theorem wt₀_nonneg {k : ℕ} {P : V → V → (V × V × V) → ℝ} (hn : ∀ a b u, 0 ≤ P a b u)
    (a : V) (r : Trace k V) : 0 ≤ wt₀ P a r := prod_nonneg (fun _ _ ↦ hn _ _ _)

theorem wt₀_snoc {k : ℕ} (P : V → V → (V × V × V) → ℝ) (a : V) (r : Trace k V) (g : Gate V) :
    wt₀ P a (Fin.snoc r g) = wt₀ P a r * P (last a r) g.1 g.2 := by
  unfold wt₀
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, preAt_snoc, last]

lemma sum_snoc {k : ℕ} [Fintype V] (f : Trace (k+1) V → ℝ) :
    ∑ r, f r = ∑ r : Trace k V, ∑ g : Gate V, f (Fin.snoc r g) := by
  classical
  let e := Fin.snocEquiv (fun _ : Fin (k+1) ↦ Gate V)
  rw [← e.sum_comp f, Fintype.sum_prod_type, sum_comm]
  rfl


variable [DecidableEq W] (marks : V → V → Finset W) (near : W → Finset V)

lemma guard_zero (a : V) (r : Trace 0 V) : Guard marks near a r := by
  constructor
  · rintro ⟨i,_⟩; exact Fin.elim0 i
  · rintro ⟨i,_⟩; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · simp [markSet]

section sum
variable [Fintype V]

theorem wt₀_mass_le (k : ℕ) (P : V → V → (V × V × V) → ℝ)
    (hP : ∀ a b u, 0 ≤ P a b u) (hrow : ∀ s, ∑ g : Gate V, P s g.1 g.2 ≤ 1) (a : V) :
    ∑ r : Trace k V, wt₀ P a r ≤ 1 := by
  classical
  induction k with
  | zero => simp [wt₀]
  | succ k ih =>
    rw [sum_snoc]
    simp only [wt₀_snoc, ← mul_sum]
    exact le_trans (sum_le_sum (fun r _ ↦ by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hrow (last a r)) (wt₀_nonneg hP a r))) ih

open scoped Classical in
/-- Chronological prefix loss. It suffices to control each *positive, surviving* prefix;
other rows need only be substochastic. The bound does not normalize the surviving sample. -/
theorem guard_loss (m : ℕ) (P : V → V → (V × V × V) → ℝ) (a : V) (err : ℝ)
    (hP : ∀ s b u, 0 ≤ P s b u) (hrow : ∀ s, ∑ g : Gate V, P s g.1 g.2 ≤ 1)
    (herr : 0 ≤ err)
    (hfresh : ∀ i < m, ∀ r : Trace i V, Guard marks near a r → 0 < wt₀ P a r →
      (∑ g : Gate V with ¬Guard marks near a (Fin.snoc r g), P (last a r) g.1 g.2) ≤ err) :
    (∑ r : Trace m V with ¬Guard marks near a r, wt₀ P a r) ≤ m * err := by
  classical
  induction m with
  | zero => simp [guard_zero]
  | succ m ih =>
    have hprev := ih (fun i hi ↦ hfresh i (by omega))
    have hrow' (r : Trace m V) (hp : 0 < wt₀ P a r) :
        (∑ g : Gate V with ¬Guard marks near a (Fin.snoc r g), P (last a r) g.1 g.2) ≤
        if Guard marks near a r then err else 1 := by
      by_cases hi : Guard marks near a r
      · rw [if_pos hi]
        exact hfresh m (by omega) r hi hp
      · rw [if_neg hi]
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun g _ _ ↦ hP _ _ _)).trans (hrow _)
    calc
      _ = ∑ r : Trace m V, wt₀ P a r *
          ∑ g : Gate V with ¬Guard marks near a (Fin.snoc r g), P (last a r) g.1 g.2 := by
        rw [sum_filter, sum_snoc]; simp only [wt₀_snoc, sum_filter, mul_sum, mul_ite, mul_zero]
      _ ≤ ∑ r : Trace m V, ((if ¬Guard marks near a r then wt₀ P a r else 0) + wt₀ P a r * err) := by
        apply sum_le_sum; intro r _
        rcases eq_or_lt_of_le (wt₀_nonneg hP a r) with hz | hp
        · simp [← hz]
        · refine le_trans (mul_le_mul_of_nonneg_left (hrow' r hp) hp.le) ?_
          by_cases hi : Guard marks near a r
          · simp [hi]
          · simp [hi, mul_nonneg hp.le herr]
      _ = (∑ r : Trace m V with ¬Guard marks near a r, wt₀ P a r) + (∑ r : Trace m V, wt₀ P a r) * err := by
        rw [sum_add_distrib, sum_filter, sum_mul]
      _ ≤ _ := by
        simpa [Nat.cast_add, add_mul] using add_le_add hprev
          (mul_le_mul_of_nonneg_right (wt₀_mass_le m P hP hrow a) herr)

end sum
end E713.PPath.Peel
