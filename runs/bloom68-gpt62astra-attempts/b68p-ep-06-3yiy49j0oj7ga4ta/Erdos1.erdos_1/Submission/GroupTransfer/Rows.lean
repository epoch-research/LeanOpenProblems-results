import Submission.GroupTransfer.Radix

/-!
# Buffered rows for a product of cyclic groups

Input weights are a top place minus their packed residue representatives.
For each slot `j`, append `r` binary weights multiplied by `q j * place b j`.
The slot budget explicitly bounds every signed difference, including all buffers.
-/
namespace Erdos1.GroupTransfer
open Finset

variable {m k r : ℕ}

/-- Absence of nonzero balanced ternary relations in cyclic coordinates.
The representatives need not be canonical for this predicate. -/
def ModularSeparated (q : Fin k → ℕ) (h : Fin m → Fin k → ℕ) : Prop :=
  ∀ e : Fin m → ℤ, (∀ i, |e i| ≤ 1) → (∑ i, e i) = 0 →
    (∀ j, (q j : ℤ) ∣ ∑ i, e i * (h i j : ℤ)) → ∀ i, e i = 0

/-- Distinct subset sums in signed-difference form, for an indexed natural row. -/
def TernaryFree {X : Type*} [Fintype X] (w : X → ℕ) : Prop :=
  ∀ e : X → ℤ, (∀ i, |e i| ≤ 1) → (∑ i, e i * (w i : ℤ)) = 0 → ∀ i, e i = 0

/-- It is enough to use `1 +` the budget on the left as the base. -/
def SlotBudget (r : ℕ) (q b : Fin k → ℕ) (h : Fin m → Fin k → ℕ) : Prop :=
  ∀ j, (∑ i, h i j) + q j * (2^r - 1) < b j

def labelWeight (b d : Fin k → ℕ) : ℕ := (∏ j, b j) - ∑ j, place b j * d j

/-- The complete positive-integer row, with the original bits indexed on the left. -/
def bufferedRow (r : ℕ) (q b : Fin k → ℕ) (h : Fin m → Fin k → ℕ) :
    Fin m ⊕ (Fin k × Fin r) → ℕ :=
  Sum.elim (fun i => labelWeight b (h i)) (fun p => place b p.1 * (q p.1 * 2^p.2.val))

private theorem SlotBudget.pos {q b : Fin k → ℕ} {h : Fin m → Fin k → ℕ}
    (H : SlotBudget r q b h) (j) : 0 < b j := Nat.zero_lt_of_lt (H j)

private theorem SlotBudget.main_lt {q b : Fin k → ℕ} {h : Fin m → Fin k → ℕ}
    (H : SlotBudget r q b h) (i j) : h i j < b j := by
  have hi : h i j ≤ ∑ t, h t j := single_le_sum (f := fun t => h t j) (by simp) (mem_univ i)
  have := H j
  omega

private theorem SlotBudget.extra_lt {q b : Fin k → ℕ} {h : Fin m → Fin k → ℕ}
    (H : SlotBudget r q b h) (j) (l : Fin r) : q j * 2^l.val < b j := by
  have hp : (2:ℕ)^l.val < 2^r := pow_lt_pow_right₀ (by decide) l.isLt
  have := Nat.mul_le_mul_left (q j) (show 2^l.val ≤ 2^r - 1 by omega)
  have := H j
  omega

/-- Every entry is positive and at most the top place, even at the tight slot budgets. -/
theorem bufferedRow_bounds (q b : Fin k → ℕ) (h : Fin m → Fin k → ℕ)
    (hq : ∀ j, 0 < q j) (H : SlotBudget r q b h) (x) :
    0 < bufferedRow r q b h x ∧ bufferedRow r q b h x ≤ ∏ j, b j := by
  cases x with
  | inl i =>
    change 0 < labelWeight b (h i) ∧ labelWeight b (h i) ≤ _
    exact ⟨Nat.sub_pos_of_lt (word_lt b (h i) (H.main_lt i)), Nat.sub_le _ _⟩
  | inr p =>
    rcases p with ⟨j,l⟩
    change 0 < place b j * (q j * 2^l.val) ∧ _
    refine ⟨Nat.mul_pos (place_pos b H.pos j) (Nat.mul_pos (hq j) (by positivity)), ?_⟩
    let d t := if t = j then q t * 2^l.val else 0
    have hd (t) : d t < b t := by
      by_cases ht : t = j
      · simpa [d, ht] using H.extra_lt j l
      · simpa [d, ht] using H.pos t
    simpa [bufferedRow, d, mul_ite] using (word_lt b d hd).le

private theorem main_eval (b : Fin k → ℕ) (h : Fin m → Fin k → ℕ)
    (hlo : ∀ i j, h i j < b j) (e : Fin m → ℤ) :
    ∑ i, e i * (labelWeight b (h i) : ℤ) =
    (↑(∏ j, b j) : ℤ) * (∑ i, e i) - ∑ j, (place b j : ℤ) * ∑ i, e i * (h i j : ℤ) := by
  have hc (i) : (labelWeight b (h i) : ℤ) =
      (↑(∏ j, b j) : ℤ) - ∑ j, (place b j : ℤ) * (h i j : ℤ) := by
    simp [labelWeight, Nat.cast_sub (word_lt b (h i) (hlo i)).le]
  simp_rw [hc, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  · exact sum_congr rfl (fun i _ => mul_comm ..)
  · rw [sum_comm]
    exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => by ring))

private theorem extra_eval (q b : Fin k → ℕ) (f : Fin k × Fin r → ℤ) :
    ∑ p : Fin k × Fin r, f p * (↑(place b p.1 * (q p.1 * 2^p.2.val)) : ℤ) =
    ∑ j, (place b j : ℤ) * ((q j : ℤ) * ∑ l, f (j,l) * (2 : ℤ)^l.val) := by
  rw [Fintype.sum_prod_type]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_sum]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun l _ => by ring))

/-- From balanced modular separation to *ordinary*, unrestricted integer DSS. -/
theorem bufferedRow_free (q b : Fin k → ℕ) (h : Fin m → Fin k → ℕ)
    (hq : ∀ j, 0 < q j) (H : SlotBudget r q b h) (hsep : ModularSeparated q h) :
    TernaryFree (bufferedRow r q b h) := by
  intro v hv hz
  let e (i : Fin m) := v (.inl i)
  let f (p : Fin k × Fin r) := v (.inr p)
  let bits (j : Fin k) := ∑ l : Fin r, f (j,l) * (2 : ℤ)^l.val
  let lab (j : Fin k) := ∑ i, e i * (h i j : ℤ)
  let d (j : Fin k) := (q j : ℤ) * bits j - lab j
  have he i : |e i| ≤ 1 := hv (.inl i)
  have hf p : |f p| ≤ 1 := hv (.inr p)
  have hshort (j) : |d j| < (b j : ℤ) := by
    have hb : |bits j| ≤ (↑((2:ℕ)^r-1) : ℤ) := by
      simpa [bits, binary_sum] using ternary_bound (fun l : Fin r => (2:ℕ)^l.val)
        (fun l => f (j,l)) (fun l => hf (j,l))
    have hl : |lab j| ≤ (↑(∑ i, h i j) : ℤ) := ternary_bound _ _ he
    have hu : (↑(∑ i, h i j) : ℤ) + ↑(q j) * ↑((2:ℕ)^r-1) < (b j : ℤ) := by
      exact_mod_cast H j
    calc
      |d j| ≤ |(q j : ℤ) * bits j| + |lab j| := abs_sub ((q j : ℤ) * bits j) (lab j)
      _ = (q j : ℤ) * |bits j| + |lab j| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) hl
      _ < _ := by linarith
  have hpacked : (↑(∏ j, b j) : ℤ) * (∑ i, e i) + ∑ j, (place b j : ℤ) * d j = 0 := by
    rw [Fintype.sum_sum_type] at hz
    change (∑ i, e i * (labelWeight b (h i) : ℤ)) +
      (∑ p, f p * (↑(place b p.1 * (q p.1 * 2^p.2.val)) : ℤ)) = 0 at hz
    rw [main_eval b h H.main_lt e, extra_eval q b f] at hz
    dsimp only [d, bits, lab]
    simp only [mul_sub, sum_sub_distrib]
    linarith
  obtain ⟨hmass, hd⟩ := noCarry b d _ hshort hpacked
  have hein : ∀ i, e i = 0 := hsep e he hmass fun j => ⟨bits j, (sub_eq_zero.mp (hd j)).symm⟩
  have hbits j : bits j = 0 := by
    have hz' := sub_eq_zero.mp (hd j)
    have hl : lab j = 0 := by simp [lab, hein]
    rw [hl] at hz'
    exact (mul_eq_zero.mp hz').resolve_left (by exact_mod_cast (hq j).ne')
  rintro (i | ⟨j,l⟩)
  · exact hein i
  · exact binary_zero (fun l => f (j,l)) (fun l => hf (j,l)) (hbits j) l

/-- A convenient common scaling; no estimate depending on the dimension is hidden here. -/
theorem paddedBudget (r : ℕ) (q : Fin k → ℕ) (h : Fin m → Fin k → ℕ)
    (hq : ∀ j, 0 < q j) (hv : ∀ i j, h i j < q j) :
    SlotBudget r q (fun j => q j * (2^r + m)) h := by
  intro j
  have hs : ∑ i, h i j ≤ m * q j := by
    simpa using sum_le_sum (s := univ) (fun i _ => (hv i j).le)
  have hpow : 0 < (2:ℕ)^r := by positivity
  have hlt : q j * (2^r - 1) < q j * 2^r := Nat.mul_lt_mul_of_pos_left (by omega) (hq j)
  calc
    _ < m * q j + q j * 2^r := Nat.add_lt_add_of_le_of_lt hs hlt
    _ = _ := by ring

end Erdos1.GroupTransfer
