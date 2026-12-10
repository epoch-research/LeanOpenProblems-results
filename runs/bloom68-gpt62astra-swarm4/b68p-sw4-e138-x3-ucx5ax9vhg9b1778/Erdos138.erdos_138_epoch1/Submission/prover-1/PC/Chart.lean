import Submission.PC.Interface
import Submission.PC.CarryLibrary

/-! Ordinary base-`B` digits of fitting progressions, and a finite dictionary for their
low hash words. The carries are computed from the actual initial point and step. -/

namespace PC
open Finset

/-- Carry into position `i` on the `j`th progression term. -/
def carry (B a d i j : ℕ) : ℕ := ((a % B^i) + j*(d % B^i)) / B^i

@[simp] theorem carry_zero (B a d j : ℕ) : carry B a d 0 j = 0 := by
  simp [carry, Nat.mod_one]

theorem carry_top {B a d t j : ℕ} (hfit : a+j*d < B^t) : carry B a d t j = 0 :=
  Nat.div_eq_of_lt <| lt_of_le_of_lt
    (Nat.add_le_add (Nat.mod_le a _) (Nat.mul_le_mul_left j (Nat.mod_le d _))) hfit

theorem carry_le {B : ℕ} (hB : 0 < B) (a d i j : ℕ) : carry B a d i j ≤ j := by
  have hp : 0 < B^i := pow_pos hB _
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  calc
    _ < B^i + j*B^i := Nat.add_lt_add_of_lt_of_le (Nat.mod_lt _ hp)
      (Nat.mul_le_mul_left j (Nat.mod_lt _ hp).le)
    _ = _ := by rw [Nat.succ_eq_add_one]; ring

theorem carry_mono (B a d i : ℕ) : Monotone (carry B a d i) :=
  fun _ _ h => Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

/-- The quotient splits into the high parts and exactly one carry. -/
private theorem quotient_add_mul {B : ℕ} (hB : 0 < B) (a d i j : ℕ) :
    (a+j*d)/B^i = a/B^i + j*(d/B^i) + carry B a d i j := by
  have eqn : a+j*d = (a%B^i + j*(d%B^i)) + B^i*(a/B^i + j*(d/B^i)) := calc
    _ = (a%B^i + B^i*(a/B^i)) + j*(d%B^i + B^i*(d/B^i)) := by rw [Nat.mod_add_div, Nat.mod_add_div]
    _ = _ := by ring
  rw [eqn, Nat.add_mul_div_left _ _ (pow_pos hB _), add_comm]
  rfl

private theorem digit_step (B n i : ℕ) : digit B n i + B*(n/B^(i+1)) = n/B^i := by
  simp only [digit, pow_succ, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]

theorem digit_add_mul {B : ℕ} (hB : 0 < B) (a d i j : ℕ) :
    (digit B (a+j*d) i : ℤ) = (digit B a i : ℤ) + (j:ℤ)*digit B d i +
      carry B a d i j - (B:ℤ)*carry B a d (i+1) j := by
  have q (l : ℕ) : (((a+j*d)/B^l : ℕ) : ℤ) = (a/B^l : ℕ) + (j:ℤ)*(d/B^l : ℕ) +
      carry B a d l j := by exact_mod_cast quotient_add_mul hB a d l j
  have s (n l : ℕ) : (digit B n l : ℤ) + (B:ℤ)*(n/B^(l+1) : ℕ) = (n/B^l : ℕ) := by
    exact_mod_cast digit_step B n l
  have eqn := s (a+j*d) i
  rw [q i, q (i+1)] at eqn
  linear_combination eqn - s a i - (j:ℤ)*s d i

/-- Evaluating the digits recovers every integer below the place-value cutoff. -/
theorem digit_expansion {B t n : ℕ} (hn : n < B^t) : ∑ i ∈ range t, B^i * digit B n i = n := by
  have aux (l : ℕ) : (∑ i ∈ range l, B^i * digit B n i) + B^l*(n/B^l) = n := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ]
      calc
        _ = (∑ i ∈ range l, B^i * digit B n i) + B^l*(digit B n l + B*(n/B^(l+1))) := by
          rw [pow_succ B l]; ring
        _ = n := by rw [digit_step, ih]
  simpa [Nat.div_eq_of_lt hn] using aux t

/-- Conversely, bounded input digits are really the digits of the evaluated number. -/
theorem digit_of_sum {B t : ℕ} (f : ℕ → ℕ) (hf : ∀ i < t, f i < B) {i : ℕ} (hi : i<t) :
    digit B (∑ l ∈ range t, B^l * f l) i = f i := by
  induction t generalizing f i with
  | zero => omega
  | succ t ih =>
    have h0 := hf 0 (Nat.zero_lt_succ t)
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) h0
    let tail := ∑ l ∈ range t, B^l * f (l+1)
    have eqn : (∑ l ∈ range (t+1), B^l*f l) = f 0 + B*tail := by
      rw [sum_range_succ', add_comm]
      simp only [pow_zero, one_mul, tail, mul_sum, pow_succ', mul_assoc]
    rw [eqn]
    cases i with
    | zero => simp [digit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      have hf' (l : ℕ) (hl : l<t) : f (l+1)<B := hf _ (Nat.succ_lt_succ hl)
      change (f 0+B*tail)/(B^(i+1))%B = f (i+1)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun l => f (l+1)) hf' (Nat.lt_of_succ_lt_succ hi)

/-- Uniform bounds for the two physical coordinates. -/
theorem hash_le {B R : ℕ} (hB : 0<B) (hR : 0<R) (t n : ℕ) : hash B R t n ≤ t*R^t*B := calc
  _ ≤ ∑ _i ∈ range t, R^t*B := Finset.sum_le_sum fun i hi =>
    Nat.mul_le_mul (Nat.pow_le_pow_right hR (mem_range.mp hi).le) (Nat.mod_lt _ hB).le
  _ = _ := by simp [Nat.mul_assoc]

theorem energy_le {B : ℕ} (hB : 0<B) (t n : ℕ) : energy B t n ≤ t*B^2 := calc
  _ ≤ ∑ _i ∈ range t, B^2 := Finset.sum_le_sum fun _ _ =>
    Nat.pow_le_pow_left (Nat.mod_lt _ hB).le 2
  _ = _ := by simp

private theorem hash_succ_int (B R t n : ℕ) :
    (hash B R (t+1) n : ℤ) = (hash B R t n : ℤ) + (R:ℤ)^t * digit B n t := by
  simp only [hash, sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]

/-- Hash-word formula with the harmless final zero carry retained in the sum. -/
theorem hash_add_mul_full {B R t a d j : ℕ} (hB : 0 < B) (hfit : a+j*d < B^t) :
    (hash B R t (a+j*d) : ℤ) = (hash B R t a : ℤ) + (j:ℤ)*hash B R t d +
      ((R:ℤ)-B)*(∑ i ∈ range t, (R:ℤ)^i * carry B a d (i+1) j) := by
  have aux (l : ℕ) : (hash B R l (a+j*d) : ℤ) + (R:ℤ)^l * carry B a d l j =
      (hash B R l a : ℤ) + (j:ℤ)*hash B R l d +
      ((R:ℤ)-B)*(∑ i ∈ range l, (R:ℤ)^i * carry B a d (i+1) j) := by
    induction l with
    | zero => simp [hash]
    | succ l ih =>
      simp only [hash_succ_int, sum_range_succ, pow_succ, digit_add_mul hB]
      linear_combination ih
  simpa [carry_top hfit] using aux t

theorem hash_add_mul {B R t a d j : ℕ} (hB : 0 < B) (hfit : a+j*d < B^t) :
    (hash B R t (a+j*d) : ℤ) = (hash B R t a : ℤ) + (j:ℤ)*hash B R t d +
      ((R:ℤ)-B)*(∑ i ∈ range (t-1), (R:ℤ)^i * carry B a d (i+1) j) := by
  rw [hash_add_mul_full hB hfit]
  cases t with
  | zero => rfl
  | succ t => simp [sum_range_succ, carry_top hfit]

/-- Three bounded natural numbers encode an entire row of carries (all `k` times). -/
private abbrev ChartCode (k : ℕ) := Fin (2*k+1) × Fin (2*k+1) × Fin (2*k+1)

private noncomputable def decodeCarry {k : ℕ} (c : ChartCode k) (j : Fin k) : ℤ :=
  ⌊((c.2.1.val : ℝ) + j.val*(c.2.2.val : ℝ))/(c.1.val : ℝ)⌋

private theorem carry_row_code {k B : ℕ} (hk : 0 < k) (hB : 0 < B) (a d i : ℕ) :
    ∃ c : ChartCode k, ∀ j : Fin k, (carry B a d i j.val : ℤ) = decodeCarry c j := by
  let P := B^i
  have hp : 0<P := pow_pos hB i
  let frac (v : ℕ) : ℝ := ((v%P : ℕ) : ℝ)/(P : ℝ)
  have hfrac (v) : 0 ≤ frac v ∧ frac v < 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_lt_one (Nat.cast_pos.mpr hp)).mpr (Nat.cast_lt.mpr (Nat.mod_lt v hp))⟩
  obtain ⟨n,A,D,hn,hnk,hA,hAn,hD,hDn,hw⟩ :=
    CarryLibrary138.small_code hk (frac a) (frac d) (hfrac a) (hfrac d)
  let nc : Fin (2*k+1) := ⟨n.toNat, by omega⟩
  let ac : Fin (2*k+1) := ⟨A.toNat, by omega⟩
  let dc : Fin (2*k+1) := ⟨D.toNat, by omega⟩
  have hn' : (nc.val : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn.le
  have ha' : (ac.val : ℝ) = A := by exact_mod_cast Int.toNat_of_nonneg hA
  have hd' : (dc.val : ℝ) = D := by exact_mod_cast Int.toNat_of_nonneg hD
  refine ⟨(nc, ac, dc), fun j => ?_⟩
  change (((a%P+j.val*(d%P))/P : ℕ) : ℤ) = ⌊((ac.val:ℝ) + j.val*(dc.val:ℝ))/(nc.val:ℝ)⌋
  rw [hn', ha', hd', ← hw j]
  have he : frac a + j.val * frac d = ((a%P+j.val*(d%P) : ℕ) : ℝ)/(P:ℝ) := by
    simp only [frac, Nat.cast_add, Nat.cast_mul, div_eq_mul_inv]; ring
  rw [he, Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]

/-- A single finite dictionary covers all actual hash words of fitting ordinary progressions.
Only the two raw hashes and one bounded three-integer code per digit are used. -/
theorem hash_dictionary {B R t k : ℕ} (hB : 0<B) (hR : 0<R) (hk : 0<k) :
    ∃ D : Finset (Fin k → ℕ), D.card ≤ (t*R^t*B+1)^2 * ((2*k+1)^3)^t ∧
      ∀ a d : ℕ, a+(k-1)*d<B^t → (fun j : Fin k => hash B R t (a+j.val*d)) ∈ D := by
  classical
  let K := t*R^t*B
  let S := (Fin (K+1) × Fin (K+1)) × (Fin t → ChartCode k)
  let word (s : S) (j : Fin k) : ℕ :=
    ((s.1.1.val : ℤ) + (j.val:ℤ)*s.1.2.val +
      ((R:ℤ)-B)*(∑ i : Fin t, (R:ℤ)^i.val * decodeCarry (s.2 i) j)).toNat
  refine ⟨univ.image word, ?_, fun a d hfit => ?_⟩
  · calc
      _ ≤ Fintype.card S := card_image_le
      _ = _ := by simp [S, K, ChartCode, pow_succ _ 2, pow_two, Nat.mul_assoc]
  · choose c hc using fun i : Fin t => carry_row_code hk hB a d (i.val+1)
    let A : Fin (K+1) := ⟨hash B R t a, Nat.lt_succ_of_le (hash_le hB hR t a)⟩
    let D : Fin (K+1) := ⟨hash B R t d, Nat.lt_succ_of_le (hash_le hB hR t d)⟩
    refine mem_image.mpr ⟨((A,D),c), mem_univ _, ?_⟩
    funext j
    have hj : a+j.val*d<B^t := lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_pred_of_lt j.isLt)) a) hfit
    have sc : (∑ i : Fin t, (R:ℤ)^i.val * decodeCarry (c i) j) =
        ∑ i ∈ range t, (R:ℤ)^i * carry B a d (i+1) j.val := calc
      _ = ∑ i : Fin t, (R:ℤ)^i.val * carry B a d (i.val+1) j.val :=
        sum_congr rfl fun i _ => by rw [hc i j]
      _ = _ := Fin.sum_univ_eq_sum_range (fun i => (R:ℤ)^i * carry B a d (i+1) j.val) t
    change ((hash B R t a : ℤ) + (j.val:ℤ)*hash B R t d +
      ((R:ℤ)-B)*(∑ i : Fin t, (R:ℤ)^i.val * decodeCarry (c i) j)).toNat = _
    rw [sc, ← hash_add_mul_full hB hj, Int.toNat_natCast]

end PC
