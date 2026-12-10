import Submission.Block

/-! Scalarization, one cyclic coordinate at a time. Each step inserts a low
digit with enough room for the sum of the old residues and for a multiple of
the modulus carrying the new binary slots. -/
namespace DSS.Transfer

/-- The scalar sum together with the remaining cyclic sums determines a subset. -/
def Separates {I : Type} {r : ℕ} {q : Fin r → ℕ} (a : I → ℕ)
    (g : (j : Fin r) → I → ZMod (q j)) : Prop :=
  ∀ s t : Finset I, s.sum a = t.sum a → (∀ j, s.sum (g j) = t.sum (g j)) → s = t

private def binary {p : ℕ} (s : Finset (Fin p)) : ℕ := s.sum fun h => 2 ^ h.val

private theorem binary_lt {p : ℕ} (s : Finset (Fin p)) : binary s < 2 ^ p := by
  have h : ∀ k ∈ s.map Fin.valEmbedding, k < p := by
    intro k hk
    obtain ⟨h, _, rfl⟩ := Finset.mem_map.mp hk
    exact h.isLt
  simpa [binary] using Nat.geomSum_lt (m := 2) le_rfl h

private theorem binary_injective {p : ℕ} : Function.Injective (@binary p) := by
  intro s t h
  apply Finset.map_injective Fin.valEmbedding
  apply Finset.geomSum_injective (n := 2) le_rfl
  simpa [binary] using h

private def radix (I : Type) [Fintype I] (q p : ℕ) := q * (2 ^ p + Fintype.card I)

private def liftWeight {I : Type} [Fintype I] {q : ℕ} (p : ℕ) (a : I → ℕ)
    (g : I → ZMod q) : I ⊕ Fin p → ℕ :=
  Sum.elim (fun i => radix I q p * a i + (g i).val) (fun h => q * 2 ^ h.val)

private def low {I : Type} {q p : ℕ} (g : I → ZMod q) (s : Finset (I ⊕ Fin p)) : ℕ :=
  (s.toLeft.sum fun i => (g i).val) + q * binary s.toRight

private theorem sum_liftWeight {I : Type} [Fintype I] {q p : ℕ} (a : I → ℕ)
    (g : I → ZMod q) (s : Finset (I ⊕ Fin p)) :
    s.sum (liftWeight p a g) = radix I q p * s.toLeft.sum a + low g s := by
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp only [liftWeight, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, ← Finset.mul_sum,
    low, binary, add_assoc]

private theorem low_lt {I : Type} [Fintype I] {q p : ℕ} (hq : 0 < q)
    (g : I → ZMod q) (s : Finset (I ⊕ Fin p)) : low g s < radix I q p := by
  have : NeZero q := ⟨hq.ne'⟩
  have hold : (s.toLeft.sum fun i => (g i).val) ≤ q * Fintype.card I := calc
    _ ≤ ∑ _ ∈ s.toLeft, q := Finset.sum_le_sum fun i _ => (g i).val_lt.le
    _ = q * s.toLeft.card := by simp [mul_comm]
    _ ≤ q * Fintype.card I := Nat.mul_le_mul_left q s.toLeft.card_le_univ
  calc
    low g s < q * Fintype.card I + q * 2 ^ p :=
      add_lt_add_of_le_of_lt hold (Nat.mul_lt_mul_of_pos_left (binary_lt _) hq)
    _ = radix I q p := by rw [radix, Nat.mul_add, add_comm]

private theorem digits_unique {R a b x y : ℕ} (hx : x < R) (hy : y < R)
    (h : R * a + x = R * b + y) : a = b ∧ x = y := by
  have hxy : x = y := by
    simpa only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
      using congrArg (fun n => n % R) h
  subst y
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h), rfl⟩

private def tailLabel {I : Type} {r : ℕ} {q : Fin (r + 1) → ℕ} (p : ℕ)
    (g : (j : Fin (r + 1)) → I → ZMod (q j)) (j : Fin r) : I ⊕ Fin p → ZMod (q j.succ) :=
  Sum.elim (g j.succ) (fun _ => 0)

/-- Decode the old scalar sum and the low digit. Reducing the latter modulo
`q 0` restores the eliminated check. After the old subset is known the same
digit uniquely determines the auxiliary binary subset. -/
private theorem separates_step {I : Type} [Fintype I] {r : ℕ} {q : Fin (r + 1) → ℕ}
    {a : I → ℕ} {g : (j : Fin (r + 1)) → I → ZMod (q j)} (hs : Separates a g)
    (hq : 0 < q 0) (p : ℕ) : Separates (liftWeight p a (g 0)) (tailLabel p g) := by
  intro s t he ht
  have : NeZero (q 0) := ⟨hq.ne'⟩
  rw [sum_liftWeight, sum_liftWeight] at he
  obtain ⟨hhi, hlo⟩ := digits_unique (low_lt hq _ s) (low_lt hq _ t) he
  have hg0 : s.toLeft.sum (g 0) = t.toLeft.sum (g 0) := by
    simpa [low] using congrArg (fun n : ℕ => (n : ZMod (q 0))) hlo
  have htail (j : Fin r) : s.toLeft.sum (g j.succ) = t.toLeft.sum (g j.succ) := by
    simpa only [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight s,
      Finset.sum_sum_eq_sum_toLeft_add_sum_toRight t, tailLabel, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const_zero, add_zero] using ht j
  have hleft := hs _ _ hhi (fun j => Fin.cases hg0 htail j)
  have hbits : binary s.toRight = binary t.toRight := by
    unfold low at hlo
    rw [hleft] at hlo
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel hlo)
  rw [← Finset.toLeft_disjSum_toRight (u := s), hleft, binary_injective hbits,
    Finset.toLeft_disjSum_toRight]

private def nextCap (I : Type) [Fintype I] (q p A : ℕ) := q * (2 ^ p + Fintype.card I + 1) * A

private theorem liftWeight_le {I : Type} [Fintype I] {q p A : ℕ} (hq : 0 < q) (hA : 0 < A)
    {a : I → ℕ} (ha : ∀ i, a i ≤ A) (g : I → ZMod q) (x : I ⊕ Fin p) :
    liftWeight p a g x ≤ nextCap I q p A := by
  have : NeZero q := ⟨hq.ne'⟩
  have hcap : radix I q p * A + q * A = nextCap I q p A := by unfold radix nextCap; ring
  rw [← hcap]
  cases x with
  | inl i =>
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ha i))
      ((g i).val_lt.le.trans (Nat.le_mul_of_pos_right q hA))
  | inr j =>
    calc
      _ ≤ q * 2 ^ p := Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by decide : 0 < 2) j.isLt.le)
      _ ≤ radix I q p := Nat.mul_le_mul_left q (Nat.le_add_right ..)
      _ ≤ radix I q p * A := Nat.le_mul_of_pos_right _ hA
      _ ≤ _ := Nat.le_add_right ..

private theorem exists_precision (x y k : ℝ) (h : x < y) :
    ∃ p : ℕ, x * (2 ^ p + k) < y * 2 ^ p := by
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt (x * k / (y - x)) (by norm_num : (1 : ℝ) < 2)
  have h' := (div_lt_iff₀ (sub_pos.mpr h)).mp hp
  exact ⟨p, by linarith only [h']⟩

/-- Scalarize any finite list of cyclic checks. The strict budget is kept
throughout the induction by choosing a fresh binary precision at each step. -/
theorem scalarize (c : ℝ) (r : ℕ) :
    ∀ (I : Type) [Fintype I] (q : Fin r → ℕ) (g : (j : Fin r) → I → ZMod (q j))
      (a : I → ℕ) (A : ℕ), (∀ j, 0 < q j) → 0 < A → (∀ i, a i ≤ A) → Separates a g →
      (A : ℝ) * ↑(∏ j, q j) < c * 2 ^ Fintype.card I → Witness c := by
  induction r with
  | zero =>
    intro I instI q g a A hq hA ha hs hbudget
    refine ⟨I, instI, a, A, hA, ha, ?_, ?_⟩
    · intro s t h
      exact hs s t h (fun j => Fin.elim0 j)
    · simpa using hbudget.le
  | succ r ih =>
    intro I instI q g a A hq hA ha hs hbudget
    obtain ⟨p, hp⟩ := exists_precision _ _ ((Fintype.card I : ℝ) + 1) hbudget
    refine ih (I ⊕ Fin p) (fun j => q j.succ) (tailLabel p g) (liftWeight p a (g 0))
      (nextCap I (q 0) p A) (fun j => hq _) ?_ (liftWeight_le (hq 0) hA ha _) (separates_step hs (hq 0) p) ?_
    · unfold nextCap
      have := hq 0
      positivity
    · rw [Fin.prod_univ_succ] at hp
      rw [Fintype.card_sum, Fintype.card_fin, pow_add]
      unfold nextCap
      push_cast at hp ⊢
      linarith only [hp]

end DSS.Transfer
