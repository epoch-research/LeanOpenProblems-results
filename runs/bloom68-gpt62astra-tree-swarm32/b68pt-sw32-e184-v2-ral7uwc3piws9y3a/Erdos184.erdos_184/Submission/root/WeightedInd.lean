import FormalConjecturesUtil

/-! # Charging cycle extractions and vertex eliminations

The hypotheses for a graph `G` exhibit a smaller graph on the same ground
set (with isolated vertices kept). The cost of the reduction is charged
either to degree decreases or to vertices that become isolated.
-/

open SimpleGraph
open scoped Classical

namespace EG184

private noncomputable def degreeAllowance (w : ℕ → ℝ) (d : ℕ) := ∑ k ∈ Finset.range d, w (k+1)

private lemma allowance_mono {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) : Monotone (degreeAllowance w) :=
  fun _ _ h ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ ↦ hw _)

private noncomputable def totalAllowance (w : ℕ → ℝ) (C : ℝ) (d : ℕ) :=
  (if d = 0 then 0 else C) + degreeAllowance w d

private lemma allowance_pay {w : ℕ → ℝ} {C : ℝ} (hw : ∀ n, 0 ≤ w n) (hC : 0 ≤ C)
    {a b : ℕ} (h : a < b) : totalAllowance w C a + w b ≤ totalAllowance w C b := by
  cases b with
  | zero => omega
  | succ b =>
    have hm := allowance_mono hw (show a ≤ b by omega)
    unfold totalAllowance
    rw [add_assoc]
    refine add_le_add ?_ ?_
    · split_ifs <;> simp_all
    · simpa only [degreeAllowance, Finset.sum_range_succ, add_le_add_iff_right, Nat.succ_eq_add_one]
        using hm

private lemma allowance_mono' {w : ℕ → ℝ} {C : ℝ} (hw : ∀ n, 0 ≤ w n) (hC : 0 ≤ C) :
    Monotone (totalAllowance w C) := by
  intro a b hab
  refine add_le_add ?_ (allowance_mono hw hab)
  split_ifs <;> simp_all

private lemma allowance_clear {w : ℕ → ℝ} {C : ℝ} (hw : ∀ n, 0 ≤ w n) {d : ℕ} (hd : 0 < d) :
    totalAllowance w C 0 + C ≤ totalAllowance w C d := by
  have h := allowance_mono hw (Nat.zero_le d)
  simp only [totalAllowance, hd.ne', if_false, if_true, zero_add]
  linarith

variable {V : Type*} [Fintype V]

private noncomputable def graphAllowance (w : ℕ → ℝ) (C : ℝ) (G : SimpleGraph V) :=
  ∑ v, totalAllowance w C (G.degree v)

private lemma allowance_sum {w : ℕ → ℝ} {C : ℝ} (hw : ∀ n, 0 ≤ w n) (hC : 0 ≤ C)
    {G H : SimpleGraph V} (hle : H ≤ G) (S : Finset V) (g : V → ℝ)
    (h : ∀ v ∈ S, totalAllowance w C (H.degree v) + g v ≤ totalAllowance w C (G.degree v)) :
    graphAllowance w C H + ∑ v ∈ S, g v ≤ graphAllowance w C G := by
  calc
    _ = ∑ v, (totalAllowance w C (H.degree v) + if v ∈ S then g v else 0) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [graphAllowance]
    _ ≤ _ := Finset.sum_le_sum fun v _ ↦ by
      by_cases hv : v ∈ S
      · simpa only [if_pos hv] using h v hv
      · simpa only [if_neg hv, add_zero] using allowance_mono' hw hC (SimpleGraph.degree_le_of_le (v := v) hle)

/-- In each reduction, `H < G`, and a piece count is charged either to
vertices of strictly decreased degree or to newly isolated vertices. -/
theorem weighted_delete_induction (w : ℕ → ℝ) (C M : ℝ) (hw : ∀ n, 0 ≤ w n) (hC : 0 ≤ C)
    (hwM : ∀ d, (∑ k ∈ Finset.range d, w (k + 1)) ≤ M)
    (cost : SimpleGraph V → ℕ) (h0 : cost ⊥ = 0)
    (hstep : ∀ G : SimpleGraph V, G ≠ ⊥ → ∃ H : SimpleGraph V, H < G ∧
      ((∃ S : Finset V, (∀ v ∈ S, H.degree v < G.degree v) ∧
          (cost G : ℝ) ≤ (cost H : ℝ) + ∑ v ∈ S, w (G.degree v)) ∨
        (∃ S : Finset V, (∀ v ∈ S, H.degree v = 0 ∧ 0 < G.degree v) ∧
          (cost G : ℝ) ≤ (cost H : ℝ) + (S.card : ℝ) * C)))
    (G : SimpleGraph V) : (cost G : ℝ) ≤ (C + M) * (Fintype.card V : ℝ) := by
  have hbound : ∀ G' : SimpleGraph V, (cost G' : ℝ) ≤ graphAllowance w C G' := by
    intro G'
    induction G' using (wellFounded_lt (α := SimpleGraph V)).induction with
    | h G' ih =>
      by_cases hG : G' = ⊥
      · subst G'
        simp [h0, graphAllowance, totalAllowance, degreeAllowance]
      obtain ⟨H, hH, ⟨S,hS,hcost⟩ | ⟨S,hS,hcost⟩⟩ := hstep G' hG
      · exact hcost.trans ((add_le_add_left (ih H hH) _).trans
          (allowance_sum hw hC hH.le S _ (fun v hv ↦ allowance_pay hw hC (hS v hv))))
      · have hpay := allowance_sum hw hC hH.le S (fun _ ↦ C) (fun v hv ↦ by
          rw [(hS v hv).1]; exact allowance_clear hw (hS v hv).2)
        calc
          (cost G' : ℝ) ≤ (cost H : ℝ) + S.card * C := hcost
          _ ≤ graphAllowance w C H + S.card * C := add_le_add_left (ih H hH) _
          _ ≤ _ := by simpa using hpay
  calc
    _ ≤ graphAllowance w C G := hbound _
    _ ≤ ∑ _v : V, (C+M) := Finset.sum_le_sum fun v _ ↦ by
      unfold totalAllowance
      exact add_le_add (by split_ifs <;> first | rfl | exact hC) (hwM _)
    _ = _ := by simp [mul_comm, add_mul]

end EG184
