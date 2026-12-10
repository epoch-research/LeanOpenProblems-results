import Submission.Wire

/-!
# Density and wrap bounds for adjacent averaging wires

The reverse updates preserve order and the total density. In a reverse
extension `pre ++ T`, only coefficients recorded during the preparation `T`
can wrap if all densities after `T` are below the normalized modulus.
-/

namespace ErdosWire

private theorem den_unit_bounds (L : List ℕ) (i : ℕ) : 0 ≤ den L i ∧ den L i ≤ 1 := by
  induction L generalizing i with
  | nil => rw [den_nil]; split <;> constructor <;> norm_num
  | cons j L ih =>
    rw [den_cons]
    split
    · obtain ⟨h₀, h₁⟩ := ih j
      obtain ⟨h₀', h₁'⟩ := ih (j + 1)
      constructor <;> linarith
    · exact ih i

theorem den_nonneg (L : List ℕ) (i : ℕ) : 0 ≤ den L i := (den_unit_bounds L i).1

theorem den_le_one (L : List ℕ) (i : ℕ) : den L i ≤ 1 := (den_unit_bounds L i).2

theorem den_antitone (L : List ℕ) : Antitone (den L) := by
  induction L with
  | nil =>
    intro a b hab
    by_cases hb : b = 0
    · have ha : a = b := by omega
      rw [ha]
    · simpa only [den_nil, if_neg hb] using den_nonneg [] a
  | cons j L ih =>
    intro a b hab
    rw [den_cons j L b, den_cons j L a]
    split <;> split
    · exact le_rfl
    · linarith [ih (show a ≤ j by omega), ih (Nat.le_succ j)]
    · linarith [ih (show j + 1 ≤ b by omega), ih (Nat.le_succ j)]
    · exact ih hab

theorem den_sum {L : List ℕ} {D : ℕ} (hD : 0 < D) (hf : Fits L D) :
    ∑ i ∈ Finset.range D, den L i = 1 := by
  induction L with
  | nil => simp [hD]
  | cons j L ih =>
    have hj := hf j List.mem_cons_self
    have htail : Fits L D := fun k hk => hf k (List.mem_cons_of_mem j hk)
    -- Exactly the amount removed at `j` is added at `j + 1`.
    let δ := (den L j - den L (j + 1)) / 2
    have step (i : ℕ) : den (j :: L) i = den L i +
        ((if i = j + 1 then δ else 0) - (if i = j then δ else 0)) := by
      by_cases h : i = j
      · subst i; simp [den_cons, δ]; ring
      by_cases h' : i = j + 1
      · subst i; simp [den_cons, δ]; ring
      · simp [den_cons, h, h']
    simp_rw [step]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ih htail]
    simp [hj, show j < D by omega]

theorem den_outside {L : List ℕ} {D : ℕ} (hD : 0 < D) (hf : Fits L D) {i : ℕ}
    (hi : D ≤ i) : den L i = 0 := by
  induction L with
  | nil => simp [show i ≠ 0 by omega]
  | cons j L ih =>
    have hj := hf j List.mem_cons_self
    have htail : Fits L D := fun k hk => hf k (List.mem_cons_of_mem j hk)
    simp [den_cons, show i ≠ j by omega, show i ≠ j + 1 by omega, ih htail]

/-- The average recorded by an operation, before scaling to integer coefficients. -/
private noncomputable def recorded (L : List ℕ) (i : Fin L.length) : ℝ :=
  (coef L i : ℝ) / (2 : ℝ) ^ L.length

private theorem recorded_zero (j : ℕ) (L : List ℕ) :
    recorded (j :: L) 0 = den (j :: L) j := by
  simp [recorded, den, mass]

private theorem recorded_succ (j : ℕ) (L : List ℕ) (i : Fin L.length) :
    recorded (j :: L) i.succ = recorded L i := by
  simp only [recorded, coef_succ, Int.cast_mul, Int.cast_ofNat, List.length_cons, pow_succ]
  ring

private theorem recorded_bounds (L : List ℕ) (i : Fin L.length) :
    0 ≤ recorded L i ∧ recorded L i ≤ 1 := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons j L ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [recorded_zero]; exact den_unit_bounds _ _
    · rw [recorded_succ]; exact ih k

theorem coef_nonneg (L : List ℕ) (i : Fin L.length) : 0 ≤ coef L i := by
  have hK : 0 < (2 : ℝ) ^ L.length := by positivity
  have h : (0 : ℝ) ≤ coef L i := by
    simpa using (le_div_iff₀ hK).mp (recorded_bounds L i).1
  exact_mod_cast h

private theorem den_append_lt (pre T : List ℕ) {d : ℝ} (ht : ∀ i, den T i < d) :
    ∀ i, den (pre ++ T) i < d := by
  induction pre with
  | nil => exact ht
  | cons j pre ih =>
    intro i
    rw [List.cons_append, den_cons]
    split
    · linarith [ih j, ih (j + 1)]
    · exact ih i

/-- If costs vanish below the threshold reached by `T`, each prefix step
contributes zero, and only the `T.length` preparation costs need to be paid. -/
private theorem sum_cost_bound (pre T : List ℕ) {d : ℝ} (ht : ∀ i, den T i < d) (s : ℤ)
    (cost : Fin (pre ++ T).length → ℤ)
    (hzero : ∀ i, recorded (pre ++ T) i < d → cost i = 0) (hub : ∀ i, cost i ≤ s) :
    (∑ i, cost i) ≤ (T.length : ℤ) * s := by
  induction pre with
  | nil =>
    calc
      (∑ i, cost i) ≤ ∑ _i : Fin T.length, s := Finset.sum_le_sum fun i _ => hub i
      _ = _ := by simp
  | cons j pre ih =>
    have hh := (recorded_zero j (pre ++ T)).trans_lt (den_append_lt (j :: pre) T ht j)
    change (∑ i : Fin ((pre ++ T).length + 1), cost i) ≤ _
    rw [Fin.sum_univ_succ, hzero _ hh, zero_add]
    exact ih (fun i => cost i.succ)
      (fun i hi => hzero i.succ ((recorded_succ j (pre ++ T) i).trans_lt hi))
      (fun i => hub i.succ)

/-- The wrap budget for a reverse extension. Integer division measures each
coefficient's number of wraps around `q`. -/
theorem wrap_bound (pre T : List ℕ) (q : ℤ) (hq : 0 < q) (s : ℕ)
    (hQ : (2 : ℝ) ^ (pre ++ T).length ≤ (s : ℝ) * (q : ℝ))
    (ht : ∀ i, den T i < (q : ℝ) / (2 : ℝ) ^ (pre ++ T).length) :
    (∑ i, coef (pre ++ T) i / q) ≤ (T.length : ℤ) * (s : ℤ) := by
  have hK : 0 < (2 : ℝ) ^ (pre ++ T).length := by positivity
  apply sum_cost_bound pre T ht (s : ℤ) (fun i => coef (pre ++ T) i / q)
  · intro i hi
    have h : (coef (pre ++ T) i : ℝ) < q := (div_lt_div_iff_of_pos_right hK).mp hi
    exact Int.ediv_eq_zero_of_lt (coef_nonneg _ _) (by exact_mod_cast h)
  · intro i
    apply Int.ediv_le_of_le_mul hq
    have h : (coef (pre ++ T) i : ℝ) ≤ (2 : ℝ) ^ (pre ++ T).length :=
      (div_le_one hK).mp (recorded_bounds _ i).2
    exact_mod_cast h.trans hQ

end ErdosWire
