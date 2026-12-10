import Submission.SlotMean

/-! Indexed versions of the mixed-radix sum bounds and product expansion. -/

namespace Erdos66.DigitMean
open Finset

/-- The place of index `j` in the mixed radix list `s`. -/
def place {d : ℕ} (s : Fin d → Slot) (j : Fin d) : ℕ :=
  ∏ i, if i < j then (s i).base else 1

/-- Signed input allows using the reflected summand even across period boundaries. -/
def digAt {d : ℕ} (s : Fin d → Slot) (a : ℤ) (j : Fin d) : ℕ :=
  digit (s j).base (a / place s j)

@[simp] theorem place_zero {d : ℕ} (s : Fin (d+1) → Slot) : place s 0 = 1 := by simp [place]

theorem place_succ {d : ℕ} (s : Fin (d+1) → Slot) (j : Fin d) :
    place s j.succ = (s 0).base * place (fun i => s i.succ) j := by
  simp only [place, Fin.prod_univ_succ (fun i : Fin (d+1) => if i < j.succ then (s i).base else 1),
    Fin.succ_lt_succ_iff, Fin.succ_pos, if_true]

@[simp] theorem digAt_zero {d : ℕ} (s : Fin (d+1) → Slot) (a : ℤ) :
    digAt s a 0 = digit (s 0).base a := by simp [digAt]

theorem digAt_succ {d : ℕ} (s : Fin (d+1) → Slot) (a : ℤ) (j : Fin d) :
    digAt s a j.succ = digAt (fun i => s i.succ) (a / (s 0).base) j := by
  simp [digAt, place_succ, Int.ediv_ediv_of_nonneg (Nat.cast_nonneg (s 0).base)]

theorem period_ofFn {d : ℕ} (s : Fin d → Slot) : period (List.ofFn s) = ∏ i, (s i).base := by
  induction d with
  | zero => simp [period]
  | succ d ih => rw [List.ofFn_succ, period, Fin.prod_univ_succ, ih]

theorem wt_ofFn {d : ℕ} (s : Fin d → Slot) (a b : ℤ) :
    wt (List.ofFn s) a b = ∏ i, (s i).total (digAt s a i) (digAt s b i) := by
  induction d generalizing a b with
  | zero => simp [wt]
  | succ d ih => rw [List.ofFn_succ, wt, Fin.prod_univ_succ, ih]; simp only [digAt_zero, digAt_succ]

theorem clean_ofFn {d : ℕ} (s : Fin d → Slot) (a b : ℤ) :
    clean (List.ofFn s) a b = ∏ i,
      ((s i).total (digAt s a i) (digAt s b i) - (s i).marked (digAt s a i) (digAt s b i)) := by
  induction d generalizing a b with
  | zero => simp [clean]
  | succ d ih => rw [List.ofFn_succ, clean, Fin.prod_univ_succ, ih]; simp only [digAt_zero, digAt_succ]

lemma digAt_nat {d : ℕ} (s : Fin d → Slot) (a : ℕ) (i : Fin d) :
    digAt s a i = a / place s i % (s i).base := by
  simp only [digAt, digit, ←Int.natCast_ediv, ←Int.natCast_emod, Int.toNat_natCast]

/-- If the bases are those of the first `d` slots of an `ℕ`-indexed sequence, the local
place is the product over the range of earlier indices. -/
lemma place_eq_prod_range {d : ℕ} (s : Fin d → Slot) {r : ℕ → ℕ}
    (h : ∀ i, (s i).base = r i) (j : Fin d) :
    place s j = ∏ i ∈ range j.val, r i := by
  unfold place
  simp_rw [h]
  calc
    (∏ i : Fin d, if i < j then r i else 1) =
        ∏ i ∈ range d, if i < j.val then r i else 1 := by
          exact Fin.prod_univ_eq_prod_range (fun i => if i < j.val then r i else 1) d
    _ = ∏ i ∈ range j.val, r i := by
          rw [←prod_filter]
          congr 1
          ext x
          simp only [mem_filter, mem_range]
          omega

lemma localRow_nonneg (s : Slot) (z : ℤ) : 0 ≤ localRow s.base s.total z :=
  sum_nonneg fun _ _ => s.total_nonneg ..

/-- Local majorants and minorants may differ even for repeated, definitionally equal slot types. -/
theorem row_bounds_ofFn {d : ℕ} (s : Fin d → Slot) (lo hi : Fin d → ℝ)
    (hnn : ∀ i, 0 ≤ lo i)
    (hloc : ∀ i z, lo i ≤ localRow (s i).base (s i).total z ∧
      localRow (s i).base (s i).total z ≤ hi i) (n : ℤ) :
    (∏ i, lo i) ≤ row (List.ofFn s) n ∧ row (List.ofFn s) n ≤ ∏ i, hi i := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    let st (i : Fin d) := s i.succ
    let l (i : Fin d) := lo i.succ
    let h (i : Fin d) := hi i.succ
    have ht (z : ℤ) := ih st l h (fun i => hnn i.succ) (fun i => hloc i.succ) z
    have H := hloc 0 n
    have hl0 : 0 ≤ ∏ i, l i := prod_nonneg fun _ _ => hnn _
    have hh0 : 0 ≤ ∏ i, h i := prod_nonneg fun _ _ => (localRow_nonneg _ _).trans (hloc _ 0).2
    rw [List.ofFn_succ, row_cons, Fin.prod_univ_succ lo, Fin.prod_univ_succ hi]
    constructor
    · calc
        _ ≤ localRow (s 0).base (s 0).total n * (∏ i, l i) := mul_le_mul_of_nonneg_right H.1 hl0
        _ = _ := sum_mul ..
        _ ≤ _ := sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (ht _).1 ((s 0).total_nonneg ..)
    · calc
        _ ≤ ∑ i ∈ range (s 0).base, (s 0).total i (digit (s 0).base (n-i)) * ∏ j, h j :=
          sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (ht _).2 ((s 0).total_nonneg ..)
        _ = localRow (s 0).base (s 0).total n * (∏ i, h i) := (sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right H.2 hh0

/-- The expected *number* of marks on a word is bounded above by the sum of the local
mark rates times the product of total caps. -/
theorem markedRow_bound_ofFn {d : ℕ} (s : Fin d → Slot) (hi eps : Fin d → ℝ)
    (hloc : ∀ i z, localRow (s i).base (s i).total z ≤ hi i ∧
      localRow (s i).base (s i).marked z ≤ eps i * hi i)
    (heps : ∀ i, 0 ≤ eps i) (n : ℤ) :
    markedRow (List.ofFn s) n ≤ (∑ i, eps i) * ∏ i, hi i := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    let st (i : Fin d) := s i.succ
    let h (i : Fin d) := hi i.succ
    let e (i : Fin d) := eps i.succ
    have ht (z : ℤ) := ih st h e (fun i => hloc i.succ) (fun i => heps i.succ) z
    have hu (z : ℤ) := (row_bounds_ofFn st (fun _ => 0) h (fun _ => le_rfl)
      (fun i v => ⟨localRow_nonneg _ _, (hloc i.succ v).1⟩) z).2
    have hh0 : 0 ≤ ∏ i, h i := prod_nonneg fun _ _ => (localRow_nonneg _ _).trans (hloc _ 0).1
    have he0 : 0 ≤ ∑ i, e i := sum_nonneg fun _ _ => heps _
    have hh := hloc 0 n
    rw [List.ofFn_succ, markedRow_cons, Fin.prod_univ_succ hi, Fin.sum_univ_succ eps]
    calc
      _ ≤ ∑ i ∈ range (s 0).base, ((s 0).marked i (digit (s 0).base (n-i)) * (∏ j, h j) +
          (s 0).total i (digit (s 0).base (n-i)) * ((∑ j, e j) * ∏ j, h j)) :=
        sum_le_sum fun _ _ => add_le_add
          (mul_le_mul_of_nonneg_left (hu _) ((s 0).marked_nonneg ..))
          (mul_le_mul_of_nonneg_left (ht _) ((s 0).total_nonneg ..))
      _ = localRow (s 0).base (s 0).marked n * (∏ i, h i) +
          localRow (s 0).base (s 0).total n * ((∑ i, e i) * ∏ i, h i) := by
        simp [localRow, sum_add_distrib, sum_mul]
      _ ≤ eps 0 * hi 0 * (∏ i, h i) + hi 0 * ((∑ i, e i) * ∏ i, h i) :=
        add_le_add (mul_le_mul_of_nonneg_right hh.2 hh0)
          (mul_le_mul_of_nonneg_right hh.1 (mul_nonneg he0 hh0))
      _ = _ := by dsimp [h,e]; ring

/-- The weight with at least one marked slot (discarding clean choices). -/
theorem any_mark_ofFn {d : ℕ} (s : Fin d → Slot) (hi eps : Fin d → ℝ)
    (hloc : ∀ i z, localRow (s i).base (s i).total z ≤ hi i ∧
      localRow (s i).base (s i).marked z ≤ eps i * hi i) (heps : ∀ i, 0 ≤ eps i)
    (hle : ∀ l i j, (s l).marked i j ≤ (s l).total i j) (n : ℤ) :
    row (List.ofFn s) n - (∑ a ∈ range (period (List.ofFn s)), clean (List.ofFn s) a (n-a)) ≤
      (∑ i, eps i) * ∏ i, hi i := by
  rw [row, ←sum_sub_distrib]
  refine (?_ : _ ≤ markedRow (List.ofFn s) n).trans (markedRow_bound_ofFn s hi eps hloc heps n)
  refine sum_le_sum fun a _ => (marked_weight_bounds _ (fun q hq => ?_) a (n-a)).2.2
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  exact hle i

end Erdos66.DigitMean
