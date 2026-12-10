import Mathlib

/-!
# A mixed-radix transfer for the integer Erdős distinct-subset-sums problem

`Drift M H` concerns nonzero ternary vectors in the *column lattice* of `M`.
`transfer_matrix` constructs a natural-number sum-distinct set from one full-rank
matrix with drift at least 2. For any positive integer `m` its ratio of height to
`2^card` is at most `(1 + 1/m) * |det M| / 2^(k+1)` in ordinary rational notation.

`conditional_disproof` derives the negation of the integer statement from a
*supplied* family of matrices with a common index saving and arbitrary drift.
It does not assert that any such family exists. Nothing from Submission is used.

Column additions alone give a triangular certificate. Binary padding along its
columns with staggered lengths realizes the determinant in a carry-free mixed
radix. There is no Smith form, primitive approximation, or real openness step.
Run from the Lean project root: `lake env lean /mnt/data/DriftRadixTransfer.lean`.
-/
namespace DriftRadix
open Finset

def place : {k : ℕ} → (Fin k → ℤ) → Fin k → ℤ
  | 0, _, i => i.elim0
  | k+1, L, i => Fin.cases 1 (fun j => L 0 * place (fun t : Fin k => L t.succ) j) i

@[simp] theorem place_zero {k} (L : Fin (k+1) → ℤ) : place L 0 = 1 := rfl
@[simp] theorem place_succ {k} (L : Fin (k+1) → ℤ) (j : Fin k) :
    place L j.succ = L 0 * place (fun t => L t.succ) j := rfl

/-- No carries in the *difference* of two expansions; the top digit `y` is unbounded. -/
theorem unpack {k} (L x : Fin k → ℤ) (y : ℤ) (hx : ∀ i, |x i| < L i)
    (h : (∑ i, place L i * x i) + (∏ i, L i) * y = 0) : x = 0 ∧ y = 0 := by
  induction k generalizing y with
  | zero => exact ⟨funext (fun i => i.elim0), by simpa using h⟩
  | succ k ih =>
    let t := (∑ i : Fin k, place (fun j => L j.succ) i * x i.succ) + (∏ i : Fin k, L i.succ) * y
    have ht : x 0 + L 0 * t = 0 := by
      simpa only [Fin.sum_univ_succ, Fin.prod_univ_succ, place_zero, place_succ, one_mul,
        mul_assoc, ← Finset.mul_sum, ← mul_add, t, add_assoc] using h
    have h0 : x 0 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-t, by rw [mul_neg]; linarith⟩ (hx 0)
    have hp : 0 < L 0 := lt_of_le_of_lt (abs_nonneg _) (hx 0)
    have ht0 : t = 0 := (mul_eq_zero.mp (by simpa [h0] using ht)).resolve_left hp.ne'
    obtain ⟨hh, hy⟩ := ih (fun i => L i.succ) (fun i => x i.succ) y (fun i => hx i.succ) ht0
    exact ⟨funext (Fin.cases h0 (fun i => congrFun hh i)), hy⟩

def bin {r} (v : Fin r → ℤ) := ∑ s, v s * 2^(s : ℕ)

theorem bin_succ {r} (v : Fin (r+1) → ℤ) : bin v = v 0 + 2 * bin (fun i => v i.succ) := by
  rw [bin, Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
    ← mul_assoc, ← Finset.sum_mul, bin]; ring

/-- Both the bound and zero decoding for signed binary differences. -/
theorem bin_spec {r} (v : Fin r → ℤ) (hv : ∀ i, |v i| ≤ 1) :
    |bin v| < 2^r ∧ (bin v = 0 → v = 0) := by
  induction r with
  | zero => exact ⟨by simp [bin], fun _ => funext (fun i => i.elim0)⟩
  | succ r ih =>
    obtain ⟨hb, hi⟩ := ih (fun i => v i.succ) (fun i => hv i.succ)
    have h0 := hv 0
    rw [bin_succ, pow_succ]
    constructor
    · have := abs_add_le (v 0) (2 * bin (fun i => v i.succ)); rw [abs_mul] at this
      norm_num at this; omega
    · intro hh
      have hz : v 0 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-bin (fun i => v i.succ), by linarith⟩ (by omega : |v 0| < (2 : ℤ))
      have ht := hi (by omega)
      exact funext (Fin.cases hz (fun i => congrFun ht i))

abbrev Index {k} (r : Fin k → ℕ) := Option (Fin k) ⊕ (Σ j, Fin (r j))

def radix {k} (T : Matrix (Fin k) (Fin k) ℤ) (r : Fin k → ℕ) (i : Fin k) :=
  2 + ∑ j, |T i j| * ((2:ℤ)^(r j) - 1)

def weight {k} (T : Matrix (Fin k) (Fin k) ℤ) (r : Fin k → ℕ) (L : Fin k → ℤ) : Index r → ℤ
  | .inl none => ∏ i, L i
  | .inl (some i) => (∏ j, L j) - place L i
  | .inr ⟨j,s⟩ => 2^(s:ℕ) * ∑ i, place L i * T i j

abbrev Good {k} (T : Matrix (Fin k) (Fin k) ℤ) := ∀ z : Fin k → ℤ,
  (∀ i, |(T.mulVec z) i| ≤ 1) → |∑ i, (T.mulVec z) i| ≤ 1 → z = 0

theorem weight_sum {k} (T : Matrix (Fin k) (Fin k) ℤ) (r : Fin k → ℕ) (L : Fin k → ℤ)
    (c : Index r → ℤ) :
    let w := fun i => c (.inl (some i))
    let z := fun j => bin (fun s : Fin (r j) => c (.inr ⟨j,s⟩))
    (∑ u, c u * weight T r L u) =
      (∑ i, place L i * ((T.mulVec z) i - w i)) + (∏ i, L i) * (c (.inl none) + ∑ i, w i) := by
  dsimp only
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_sigma]
  simp only [weight, Matrix.mulVec, dotProduct, bin]
  let p := place L
  let P := ∏ i, L i
  let w (i : Fin k) := c (.inl (some i))
  let v (j : Fin k) (s : Fin (r j)) := c (.inr ⟨j,s⟩)
  change c (.inl none) * P + (∑ i, w i * (P - p i)) +
    (∑ j, ∑ s : Fin (r j), v j s * (2^(s:ℕ) * (∑ i, p i * T i j))) =
    (∑ i, p i * ((∑ j, T i j * (∑ s : Fin (r j), v j s * 2^(s:ℕ))) - w i)) +
      P * (c (.inl none) + ∑ i, w i)
  have hpad : (∑ j, ∑ s : Fin (r j), v j s * (2^(s:ℕ) * (∑ i, p i * T i j))) =
      ∑ i, p i * (∑ j, T i j * (∑ s : Fin (r j), v j s * 2^(s:ℕ))) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j => ∑ s : Fin (r j), p i * (T i j * (v j s * 2^(s:ℕ))))]
    apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm (s := (univ : Finset (Fin k))) (t := univ)]
    apply Finset.sum_congr rfl; intro s _; exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hpad]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_add, ← Finset.sum_mul]
  rw [show (∑ i, w i * p i) = ∑ i, p i * w i from Finset.sum_congr rfl (fun i _ => mul_comm _ _)]
  ring

theorem no_relation {k} (T : Matrix (Fin k) (Fin k) ℤ) (hT : Good T) (r : Fin k → ℕ)
    (c : Index r → ℤ) (hc : ∀ u, |c u| ≤ 1) (he : ∑ u, c u * weight T r (radix T r) u = 0) : c = 0 := by
  let w (i : Fin k) := c (.inl (some i))
  let z (j : Fin k) := bin (fun s : Fin (r j) => c (.inr ⟨j,s⟩))
  have hbin (j : Fin k) := bin_spec (fun s : Fin (r j) => c (.inr ⟨j,s⟩)) (fun s => hc _)
  have hz (j : Fin k) : |z j| ≤ 2^(r j) - 1 := by have := (hbin j).1; dsimp [z]; omega
  have hd (i : Fin k) : |(T.mulVec z) i - w i| < radix T r i := by
    have hi : |(T.mulVec z) i| ≤ ∑ j, |T i j| * (2^(r j) - 1) := by
      change |∑ j, T i j * z j| ≤ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
    have hh := abs_add_le ((T.mulVec z) i) (-w i); rw [abs_neg, ← sub_eq_add_neg] at hh
    have hw : |w i| ≤ 1 := hc _; dsimp [radix]; omega
  rw [weight_sum] at he
  obtain ⟨hx,hy⟩ := unpack (radix T r) (fun i => (T.mulVec z) i - w i) _ hd he
  have heq : T.mulVec z = w := funext (fun i => sub_eq_zero.mp (congrFun hx i))
  have hb := hc (.inl none)
  have hz0 := hT z (fun i => by rw [heq]; exact hc _) (by
    rw [heq]; change c (.inl none) + ∑ i, w i = 0 at hy; rw [show (∑ i, w i) = -c (.inl none) by linarith, abs_neg]; exact hb)
  have hw0 : w = 0 := by rw [← heq, hz0]; simp
  funext u; cases u with
  | inl u => cases u with
    | none => change c (.inl none) + ∑ i, w i = 0 at hy; simpa [hw0] using hy
    | some i => exact congrFun hw0 i
  | inr u => exact congrFun ((hbin u.1).2 (congrFun hz0 u.1)) u.2
end DriftRadix

namespace DriftRadix
open Finset

theorem radix_two {k} (T : Matrix (Fin k) (Fin k) ℤ) (r : Fin k → ℕ) (i : Fin k) :
    2 ≤ radix T r i := by
  have h : 0 ≤ ∑ j, |T i j| * (2 ^ r j - 1) := sum_nonneg (fun j _ =>
    mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (one_le_pow₀ (by decide : (1:ℤ) ≤ 2))))
  dsimp [radix]; omega

theorem place_pos {k} (L : Fin k → ℤ) (hL : ∀ i, 2 ≤ L i) (i : Fin k) : 0 < place L i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ i => exact mul_pos (by have := hL 0; omega) (ih _ (fun j => hL j.succ) i)

theorem telescope {k} (L : Fin k → ℤ) :
    ∑ i, place L i * (L i - 1) = (∏ i, L i) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, place_succ, place_zero, one_mul,
      mul_assoc, ← Finset.mul_sum, ih]; ring

theorem weight_height {k} (T : Matrix (Fin k) (Fin k) ℤ) (r : Fin k → ℕ) (u : Index r) :
    |weight T r (radix T r) u| ≤ ∏ i, radix T r i := by
  let L := radix T r
  let P := ∏ i, L i
  have hL : ∀ i, 2 ≤ L i := radix_two T r
  have hp := place_pos L hL
  have hP : 0 < P := Finset.prod_pos (fun i _ => by have := hL i; omega)
  have hnn (i : Fin k) : 0 ≤ place L i * (L i - 1) := mul_nonneg (hp i).le (by have := hL i; omega)
  cases u with
  | inl u => cases u with
    | none => exact (abs_of_pos hP).le
    | some i =>
      have hs := single_le_sum (fun j _ => hnn j) (mem_univ i); rw [telescope] at hs
      have he : place L i * 1 ≤ place L i * (L i - 1) := mul_le_mul_of_nonneg_left (by have := hL i; omega) (hp i).le
      change |(∏ i, L i) - place L i| ≤ _
      rw [abs_of_nonneg (by rw [mul_one] at he; omega)]; have := hp i; dsimp [L] at *; omega
  | inr u =>
    obtain ⟨j,s⟩ := u
    have hpow : (2:ℤ)^(s:ℕ) ≤ 2^(r j) - 1 := by
      have := pow_lt_pow_right₀ (by decide : (1:ℤ) < 2) s.isLt; omega
    have hcoord (i : Fin k) : |(2:ℤ)^(s:ℕ) * T i j| ≤ L i - 1 := by
      have hnn' (t : Fin k) : 0 ≤ |T i t| * (2^(r t) - 1) := mul_nonneg (abs_nonneg _)
        (sub_nonneg.mpr (one_le_pow₀ (by decide : (1:ℤ) ≤ 2)))
      have hsingle := single_le_sum (fun t _ => hnn' t) (mem_univ j)
      have hle := mul_le_mul_of_nonneg_left hpow (abs_nonneg (T i j))
      rw [abs_mul, abs_of_pos (by positivity), mul_comm]
      dsimp [L,radix]; omega
    change |(2:ℤ)^(s:ℕ) * (∑ i, place L i * T i j)| ≤ ∏ i, L i
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum (g := fun i => place L i * (L i - 1)) (fun i _ => ?_)) ?_)
    · rw [mul_left_comm, abs_mul, abs_of_pos (hp i)]; exact mul_le_mul_of_nonneg_left (hcoord i) (hp i).le
    · rw [telescope]; omega

end DriftRadix
namespace DriftRadix
open Finset

def lengths (k s : ℕ) (i : Fin k) := (k - i.val) * s

/-- After multiplying by `Q^k` (where `Q = 2^s`), an integer-only relative error estimate. -/
theorem radix_product {k} (T : Matrix (Fin k) (Fin k) ℤ) (ht : T.IsUpperTriangular)
    (hd : ∀ i, 1 ≤ |T i i|) (C : ℤ) (hc : 0 ≤ C) (hC : ∀ i, 2 + ∑ j, |T i j| ≤ C) (s : ℕ) :
    (∏ i, radix T (lengths k s) i) * ((2:ℤ)^s)^k ≤
      |T.det| * ((2:ℤ)^s + C)^k * (2:ℤ)^(∑ i, lengths k s i) := by
  let Q := (2 : ℤ)^s
  let r := lengths k s
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hloc (i : Fin k) : radix T r i * Q ≤ |T i i| * (Q+C) * (2:ℤ)^(r i) := by
    let t := (k-1-i.val)*s
    let B := (2:ℤ)^t
    have hB : 1 ≤ B := one_le_pow₀ (by decide)
    have hlen : r i = t + s := by
      change (k-i.val)*s = (k-1-i.val)*s+s
      rw [show k-i.val = (k-1-i.val)+1 by have := i.isLt; omega, Nat.add_mul, one_mul]
    have hsplit : (2:ℤ)^(r i) = B * Q := by rw [hlen,pow_add]
    have hoff : (∑ j ∈ univ.erase i, |T i j| * (2^(r j)-1)) ≤ (∑ j, |T i j|) * B := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum (g := fun j => |T i j| * B) (fun j hj => ?_)).trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset i univ) (fun j _ _ => mul_nonneg (abs_nonneg _) (by omega)))
      by_cases h : j < i
      · simp [ht (i := i) (j := j) h]
      · have hj' : j ≠ i := (mem_erase.mp hj).1
        have hij : i < j := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hj')
        change i.val < j.val at hij
        have hr : r j ≤ t := Nat.mul_le_mul_right s (by omega)
        have hp : (2:ℤ)^(r j) ≤ B := pow_le_pow_right₀ (by decide) hr
        exact mul_le_mul_of_nonneg_left (by omega) (abs_nonneg _)
    have hrad : radix T r i ≤ |T i i| * (2:ℤ)^(r i) + C * B := by
      dsimp [radix]
      rw [← Finset.add_sum_erase univ _ (mem_univ i)]
      have hCB := mul_le_mul_of_nonneg_right (hC i) (show 0 ≤ B by omega)
      have hab := abs_nonneg (T i i)
      nlinarith only [hoff, hCB, hB, hab]
    refine (mul_le_mul_of_nonneg_right hrad hQ.le).trans ?_
    rw [hsplit]; have hD := mul_nonneg (sub_nonneg.mpr (hd i)) hc
    calc
      _ = (|T i i| * Q + C) * (B*Q) := by ring
      _ ≤ (|T i i| * (Q+C)) * (B*Q) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h := Finset.prod_le_prod (s := univ) (fun i _ => mul_nonneg (by have := radix_two T r i; omega) hQ.le) (fun i _ => hloc i)
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, ← Finset.abs_prod, Matrix.det_of_isUpperTriangular ht, Q, r] using h

/-- Elementary binomial-error bound, with no division. -/
theorem power_slack (k : ℕ) {C Q : ℤ} (hC : 0 ≤ C) (hCQ : C ≤ Q) :
    (Q+C)^k * Q ≤ Q^k * (Q + ((2:ℤ)^k-1)*C) := by
  have hQ : 0 ≤ Q := hC.trans hCQ
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    calc
      _ = ((Q+C)^k * Q) * (Q+C) := by ring
      _ ≤ (Q^k * (Q + (2^k-1)*C)) * (Q+C) := mul_le_mul_of_nonneg_right ih (by omega)
      _ = Q^k * ((Q + (2^k-1)*C) * (Q+C)) := by ring
      _ ≤ Q^k * (Q * (Q + (2^k*2-1)*C)) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hQ _)
        have h2 := one_le_pow₀ (n:=k) (by decide : (1:ℤ) ≤ 2)
        nlinarith only [mul_nonneg (sub_nonneg.mpr h2) (mul_nonneg hC (sub_nonneg.mpr hCQ))]
      _ = _ := by ring

/-- Pick an explicit exponent `s` large enough for relative precision `1/m`. -/
theorem choose_lengths {k} (T : Matrix (Fin k) (Fin k) ℤ) (ht : T.IsUpperTriangular)
    (hd : ∀ i, 1 ≤ |T i i|) (m : ℕ) (hm : 1 ≤ m) :
    ∃ r : Fin k → ℕ, (m : ℤ) * (∏ i, radix T r i) ≤
      (m+1 : ℤ) * |T.det| * 2^(∑ i, r i) := by
  let C : ℤ := 2 + ∑ i, ∑ j, |T i j|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrow (i : Fin k) : 2 + ∑ j, |T i j| ≤ C := by
    apply add_le_add_right; exact single_le_sum (fun j _ => Finset.sum_nonneg (fun t _ => abs_nonneg (T j t))) (mem_univ i)
  let s := m * 2^k * C.natAbs
  let Q := (2:ℤ)^s
  have hs : (m:ℤ) * 2^k * C ≤ Q := by
    have he : (s : ℤ) = (m:ℤ) * 2^k * C := by simp [s,Int.natAbs_of_nonneg hC]
    rw [← he]; dsimp only [Q]; exact_mod_cast (Nat.lt_two_pow_self (n:=s)).le
  have hm' : (1:ℤ) ≤ m := by exact_mod_cast hm
  have h2 := one_le_pow₀ (n:=k) (by decide : (1:ℤ) ≤ 2)
  have hCQ : C ≤ Q := (le_mul_of_one_le_left hC (one_le_mul_of_one_le_of_one_le hm' h2)).trans hs
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hcost : (m:ℤ) * (Q+C)^k ≤ (m+1:ℤ)*Q^k := by
    apply le_of_mul_le_mul_right (a := Q) _ hQ
    have h1 := mul_le_mul_of_nonneg_left (power_slack k hC hCQ) (show 0 ≤ (m:ℤ) by positivity)
    have h2' : (m:ℤ) * (Q+(2^k-1)*C) ≤ (m+1:ℤ)*Q := by nlinarith only [hs,mul_nonneg (show 0 ≤ (m:ℤ) by positivity) hC]
    calc
      _ = (m:ℤ) * ((Q+C)^k * Q) := by ring
      _ ≤ (m:ℤ) * (Q^k * (Q+(2^k-1)*C)) := h1
      _ = Q^k * ((m:ℤ)*(Q+(2^k-1)*C)) := by ring
      _ ≤ Q^k * ((m+1:ℤ)*Q) := mul_le_mul_of_nonneg_left h2' (pow_nonneg hQ.le _)
      _ = _ := by ring
  refine ⟨lengths k s, ?_⟩
  apply le_of_mul_le_mul_right (a := Q^k) _ (pow_pos hQ _)
  have hp := radix_product T ht hd C hC hrow s
  let B : ℤ := 2 ^ (∑ i, lengths k s i)
  change (∏ i, radix T (lengths k s) i) * Q^k ≤ |T.det| * (Q+C)^k * B at hp
  change _ ≤ (m+1:ℤ) * |T.det| * B * Q^k
  calc
    _ = (m:ℤ) * ((∏ i, radix T (lengths k s) i) * Q^k) := by ring
    _ ≤ (m:ℤ) * (|T.det| * (Q+C)^k*B) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (|T.det| * B) * ((m:ℤ)*(Q+C)^k) := by ring
    _ ≤ (|T.det| * B) * ((m+1:ℤ)*Q^k) := mul_le_mul_of_nonneg_left hcost (by dsimp [B]; positivity)
    _ = _ := by ring

end DriftRadix
namespace DriftRadix
open Finset

/-- Indexed ternary dissociation gives the literal powerset clause of the integer Erdős problem. -/
theorem to_finset {I : Type*} [Fintype I] (a : I → ℤ) (N : ℕ) (ha : ∀ i, (a i).natAbs ≤ N)
    (hf : ∀ c : I → ℤ, (∀ i, |c i| ≤ 1) → ∑ i, c i * a i = 0 → c = 0) :
    ∃ A : Finset ℕ, A.card = Fintype.card I ∧ A ⊆ Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  classical
  let b (i : I) := (a i).natAbs
  have hab (c : I → ℤ) (hc : ∀ i, |c i| ≤ 1) (he : ∑ i, c i * (b i : ℤ) = 0) : c = 0 := by
    let d (i : I) := if a i < 0 then -c i else c i
    have hd := hf d (fun i => by dsimp [d]; split <;> simp [hc i]) (by
      convert he using 1
      apply Finset.sum_congr rfl; intro i _
      simp only [d,b,Int.natCast_natAbs]; split_ifs with h
      · rw [abs_of_neg h]; ring
      · rw [abs_of_nonneg (le_of_not_gt h)])
    funext i; have hh := congrFun hd i; by_cases hn : a i < 0 <;> simpa [d, hn] using hh
  have hi : Function.Injective (fun S : Finset I => ∑ i ∈ S, b i) := by
    intro S T he
    let c (i : I) : ℤ := (if i ∈ S then 1 else 0) - (if i ∈ T then 1 else 0)
    have hc := hab c (fun i => by dsimp [c]; split <;> split <;> norm_num) (by
      have hh : (∑ i ∈ S, (b i : ℤ)) = ∑ i ∈ T, (b i : ℤ) := by exact_mod_cast he
      simp only [c, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
      simpa using sub_eq_zero.mpr hh)
    ext i; have hh := congrFun hc i; by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs, ht] <;> norm_num [c,hs,ht] at hh
  have hb : Function.Injective b := by
    intro i j h; have h' : ({i} : Finset I) = {j} := hi (by simpa using h); simpa using h'
  have hp (i : I) : 0 < b i := by
    by_contra! bad
    have h' : ({i} : Finset I) = ∅ := hi (by simp [show b i = 0 by omega]); simp at h'
  let e : I ↪ ℕ := ⟨b, hb⟩
  refine ⟨univ.map e, by simp, ?_, ?_⟩
  · intro x hx; obtain ⟨i,_,rfl⟩ := mem_map.mp hx; exact mem_Icc.mpr ⟨hp i, ha i⟩
  · rintro ⟨S,hS⟩ ⟨T,hT⟩ he
    obtain ⟨S',_,rfl⟩ := subset_map_iff.mp (mem_powerset.mp hS)
    obtain ⟨T',_,rfl⟩ := subset_map_iff.mp (mem_powerset.mp hT)
    have h' : S' = T' := hi (by simpa [Finset.sum_map,e] using he)
    exact Subtype.ext (congrArg (Finset.map e) h')
end DriftRadix
namespace DriftRadix
open Finset

/-- One triangular input, arbitrary integer precision; the exact natural-number target predicate. -/
theorem transfer_triangular {k} (T : Matrix (Fin k) (Fin k) ℤ) (ht : T.IsUpperTriangular)
    (hdet : T.det ≠ 0) (hT : Good T) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (N : ℕ) (A : Finset ℕ), 0 < N ∧ A ⊆ Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧
      m * 2^(k+1) * N ≤ (m+1) * T.det.natAbs * 2^A.card := by
  have hd : ∀ i, 1 ≤ |T i i| := by
    rw [Matrix.det_of_isUpperTriangular ht, Finset.prod_ne_zero_iff] at hdet
    intro i; have := abs_pos.mpr (hdet i (mem_univ _)); omega
  obtain ⟨r,hr⟩ := choose_lengths T ht hd m hm
  let P := ∏ i, radix T r i
  have hP : 0 < P := Finset.prod_pos (fun i _ => by have := radix_two T r i; omega)
  have hPN : (P.natAbs : ℤ) = P := Int.natAbs_of_nonneg hP.le
  have ha (i : Index r) : (weight T r (radix T r) i).natAbs ≤ P.natAbs := by
    exact_mod_cast (show ((weight T r (radix T r) i).natAbs:ℤ) ≤ (P.natAbs:ℤ) by
      rw [Int.natCast_natAbs,hPN]; exact weight_height T r i)
  obtain ⟨A,hA,hN,hi⟩ := to_finset _ _ ha (no_relation T hT r)
  have hc : A.card = k+1+∑ i, r i := by simpa [Index,Fintype.card_sigma] using hA
  refine ⟨P.natAbs, A, Int.natAbs_pos.mpr hP.ne', hN, hi, ?_⟩
  have he : m * P.natAbs ≤ (m+1) * T.det.natAbs * 2^(∑ i, r i) := by
    exact_mod_cast (show (m:ℤ) * (P.natAbs:ℤ) ≤ (m+1:ℤ) * (T.det.natAbs:ℤ) * (2:ℤ)^(∑ i, r i) by
      rw [hPN,Int.natCast_natAbs]; exact hr)
  rw [hc,pow_add (2:ℕ) (k+1) (∑ i, r i)]; nlinarith only [Nat.mul_le_mul_left (2^(k+1)) he]

/-- To use an original relation basis `M`, a column-operation certificate `T = M * U`
    suffices; `U` need not be inverted in this proof. -/
theorem good_of_certificate {k} (M U T : Matrix (Fin k) (Fin k) ℤ) (hTU : T = M * U)
    (hdet : T.det ≠ 0) (hM : ∀ v : Fin k → ℤ, (∀ i, |(M.mulVec v) i| ≤ 1) →
      |∑ i, (M.mulVec v) i| ≤ 1 → M.mulVec v = 0) : Good T := by
  intro z hw hs
  apply Matrix.eq_zero_of_mulVec_eq_zero hdet
  rw [hTU, ← Matrix.mulVec_mulVec] at hw hs ⊢
  exact hM _ hw hs
end DriftRadix
namespace DriftRadix
open Matrix Finset

private abbrev Sq (k : ℕ) := Matrix (Fin k) (Fin k) ℤ

private def keeps {k} (A B : Sq k) (j p : Fin k) : Prop :=
  (∀ x y, y ≠ j → y ≠ p → B x y = A x y) ∧
  (∀ x, A x j = 0 → A x p = 0 → B x j = 0 ∧ B x p = 0)

private theorem keeps_trans {k} {A B D : Sq k} {j p : Fin k}
    (h : keeps A B j p) (h' : keeps B D j p) : keeps A D j p :=
  ⟨fun x y hy hy' => (h'.1 x y hy hy').trans (h.1 x y hy hy'),
    fun x h1 h2 => h'.2 x (h.2 x h1 h2).1 (h.2 x h1 h2).2⟩

/-- Euclidean elimination using only two column additions per reduction. -/
private theorem clear_pair {k} (A : Sq k) (i j p : Fin k) (hjp : j ≠ p) :
    ∃ U : Sq k, U.det = 1 ∧ (A*U) i j = 0 ∧ keeps A (A*U) j p := by
  by_cases ha : A i j = 0
  · refine ⟨1, det_one, by simpa, ?_⟩
    simp only [mul_one]; exact ⟨fun _ _ _ _ => rfl, fun _ h1 h2 => ⟨h1,h2⟩⟩
  let t := -(A i p / A i j) - 1
  let U : Sq k := transvection j p t
  let V : Sq k := transvection p j 1
  let B := A * U * V
  have hdet : U.det = 1 := det_transvection_of_ne _ _ hjp _
  have hdet' : V.det = 1 := det_transvection_of_ne _ _ hjp.symm _
  have hstep : B i j = A i p % A i j := by
    simp only [B,U,V,mul_transvection_apply_same,one_mul, mul_transvection_apply_of_ne _ _ _ _ hjp, t]
    linarith only [Int.emod_add_ediv_mul (A i p) (A i j)]
  have hmeas : (B i j).natAbs < (A i j).natAbs := by
    rw [hstep]; exact_mod_cast (show ((A i p % A i j).natAbs:ℤ) < ((A i j).natAbs:ℤ) by
      rw [Int.natAbs_of_nonneg (Int.emod_nonneg _ ha), Int.natCast_natAbs]; exact Int.emod_lt_abs _ ha)
  have hkeep : keeps A B j p := by
    constructor
    · intro x y hy hy'; simp [B,U,V,hy,hy']
    · intro x hx hx'; simp [B,U,V,hjp,hjp.symm,hx,hx']
  obtain ⟨W,hw,hz,hw'⟩ := clear_pair B i j p hjp
  exact ⟨U*(V*W), by simp [det_mul,hdet,hdet',hw], by simpa [B,Matrix.mul_assoc] using hz,
    by simpa [B,Matrix.mul_assoc] using keeps_trans hkeep hw'⟩
termination_by (A i j).natAbs
decreasing_by exact hmeas

private def Below {k} (A : Sq k) (p : Fin k) := ∀ x y, p < x → y < x → A x y = 0

private theorem clear_row {k} (A : Sq k) (p : Fin k) (hb : Below A p) (s : Finset (Fin k))
    (hs : ∀ j ∈ s, j < p) : ∃ U : Sq k, U.det = 1 ∧ Below (A*U) p ∧ ∀ j ∈ s, (A*U) p j = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, det_one, by simpa using hb, by simp⟩
  | @insert j s hjs ih =>
    obtain ⟨V,hv,hb',hr⟩ := ih (fun t ht => hs t (mem_insert_of_mem ht))
    have hj := hs j (mem_insert_self _ _)
    obtain ⟨W,hw,hz,hk⟩ := clear_pair (A*V) p j p hj.ne
    refine ⟨V*W, by simp [det_mul,hv,hw], ?_, ?_⟩
    · intro x y hpx hyx; rw [← Matrix.mul_assoc]
      have hZ := hk.2 x (hb' x j hpx (hj.trans hpx)) (hb' x p hpx hpx)
      by_cases hy : y = j
      · simpa only [hy] using hZ.1
      by_cases hy' : y = p
      · simpa only [hy'] using hZ.2
      exact (hk.1 x y hy hy').trans (hb' x y hpx hyx)
    · intro t ht; rw [← Matrix.mul_assoc]
      rcases mem_insert.mp ht with rfl | hts
      · exact hz
      · exact (hk.1 p t (fun h => hjs (h ▸ hts)) (hs t ht).ne).trans (hr t hts)

/-- Unreduced column triangularization. The determinant-one certificate preserves both the
    original relation coordinates and the absolute determinant. No normal form is invoked. -/
theorem triangular_certificate {k} (M : Matrix (Fin k) (Fin k) ℤ) :
    ∃ U : Matrix (Fin k) (Fin k) ℤ, U.det = 1 ∧ (M*U).IsUpperTriangular := by
  suffices aux : ∀ (n : ℕ) (A : Sq k), (∀ x y, n ≤ x.val → y < x → A x y = 0) →
      ∃ U : Sq k, U.det = 1 ∧ (A*U).IsUpperTriangular by
    exact aux k M (fun x _ hx _ => (not_le.mpr x.isLt hx).elim)
  intro n; induction n with
  | zero =>
    intro A h; exact ⟨1, det_one, by rw [mul_one]; exact fun {x y} hy => h x y (Nat.zero_le _) hy⟩
  | succ n ih =>
    intro A h; by_cases hn : n < k
    · let p : Fin k := ⟨n,hn⟩
      have hb : Below A p := fun x y hx hy => h x y (by exact hx) hy
      obtain ⟨V,hv,hb',hh⟩ := clear_row A p hb (univ.filter (· < p)) (fun _ h => (mem_filter.mp h).2)
      obtain ⟨W,hw,ht⟩ := ih (A*V) (by
        intro x y hx hy; by_cases he : x = p
        · subst x; exact hh y (by simp [hy])
        · have hne : x.val ≠ n := fun e => he (Fin.ext e)
          exact hb' x y (show n < x.val by omega) hy)
      exact ⟨V*W, by simp [det_mul,hv,hw], by simpa [Matrix.mul_assoc] using ht⟩
    · exact ih A (fun x _ hx _ => by have := x.isLt; omega)
end DriftRadix
namespace DriftRadix
open Matrix Finset

abbrev Drift {I : Type*} [Fintype I] (M : Matrix I I ℤ) (H : ℕ) := ∀ v : I → ℤ,
  (∀ i, |(M.mulVec v) i| ≤ 1) → M.mulVec v ≠ 0 → (H:ℤ) ≤ |∑ i, (M.mulVec v) i|

private theorem drift_pair {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix J J ℤ) (ha : Drift A 2) (hb : Drift B (Fintype.card I + 2)) :
    Drift (fromBlocks A 0 0 B) 2 := by
  intro v hv hn
  let x := A.mulVec (v ∘ Sum.inl); let y := B.mulVec (v ∘ Sum.inr)
  have he : (fromBlocks A 0 0 B).mulVec v = Sum.elim x y := by simp [fromBlocks_mulVec, x, y]
  rw [he] at hv hn ⊢
  rw [Fintype.sum_sum_type]; change (2:ℤ) ≤ |(∑ i, x i) + ∑ j, y j|
  have hx (i : I) : |x i| ≤ 1 := hv (.inl i)
  have hy (j : J) : |y j| ≤ 1 := hv (.inr j)
  by_cases h : y = 0
  · have hx' : x ≠ 0 := by
      intro hh; apply hn; funext u; cases u <;> simp [hh,h]
    simpa [h] using ha _ hx hx'
  · have hbig := hb _ hy h
    change ((Fintype.card I + 2 : ℕ) : ℤ) ≤ |∑ j, y j| at hbig
    push_cast at hbig
    have hxsum : |∑ i, x i| ≤ (Fintype.card I : ℤ) := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using (sum_le_sum (s := univ) (fun i _ => hx i)))
    have hh := abs_add_le ((∑ i, x i) + ∑ j, y j) (-(∑ i, x i))
    rw [add_right_comm, add_neg_cancel, zero_add, abs_neg] at hh
    omega

private theorem drift_reindex {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I I ℤ) (e : J ≃ I) {H} (hM : Drift M H) : Drift (M.submatrix e e) H := by
  intro v hv hn
  rw [submatrix_mulVec_equiv] at hv hn ⊢
  let w := M.mulVec (v ∘ e.symm)
  have hs (i : I) : |w i| ≤ 1 := by simpa [w,Function.comp_def] using hv (e.symm i)
  have hw : w ≠ 0 := fun h => hn (by change w ∘ e = 0; rw [h]; rfl)
  change (H:ℤ) ≤ |∑ i, w (e i)|; rw [e.sum_comp]; exact hM _ hs hw

/-- Quantifier order: the same `c` works at every prescribed integer drift. -/
def Family (c : ℝ) := ∀ H : ℕ, ∃ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℤ),
  M.det ≠ 0 ∧ (M.det.natAbs:ℝ) ≤ c * 2^k ∧ Drift M H

theorem amplify {c : ℝ} (hc : 0 ≤ c) (hf : Family c) (t : ℕ) :
    ∃ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℤ), M.det ≠ 0 ∧ (M.det.natAbs : ℝ) ≤ c^t * 2^k ∧ Drift M 2 := by
  induction t with
  | zero =>
    refine ⟨0, 1, by simp, by simp, ?_⟩
    intro v _ hn; exact (hn (funext (fun i => i.elim0))).elim
  | succ t ih =>
    obtain ⟨k,A,hA,hAr,ha⟩ := ih
    obtain ⟨l,B,hB,hBr,hb⟩ := hf (k+2)
    let M := Matrix.fromBlocks A 0 0 B
    let e : Fin (k+l) ≃ Fin k ⊕ Fin l := finSumFinEquiv.symm
    have hd : (M.submatrix e e).det = A.det * B.det := by simp [M,det_fromBlocks_zero₂₁]
    refine ⟨k+l,M.submatrix e e,by rw [hd]; exact mul_ne_zero hA hB, ?_, ?_⟩
    · rw [hd, Int.natAbs_mul, Nat.cast_mul, pow_succ, pow_add (2:ℝ)]
      calc _ ≤ (c^t*2^k)*(c*2^l) := mul_le_mul hAr hBr (by positivity) (by positivity)
           _ = _ := by ring
    · exact drift_reindex M e (drift_pair A B ha (by simpa using hb))
end DriftRadix
namespace DriftRadix
open Finset Matrix

/-- Transfer at the determinant scale (up to `1+1/m`) for an arbitrary full-rank input matrix. -/
theorem transfer_matrix {k} (M : Matrix (Fin k) (Fin k) ℤ) (hdet : M.det ≠ 0)
    (hM : Drift M 2) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (N : ℕ) (A : Finset ℕ), 0 < N ∧ A ⊆ Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧
      m * 2^(k+1) * N ≤ (m+1) * M.det.natAbs * 2^A.card := by
  obtain ⟨U,hU,ht⟩ := triangular_certificate M
  have hd : (M*U).det = M.det := by simp [det_mul,hU]
  have hT : Good (M*U) := good_of_certificate M U _ rfl (hd ▸ hdet) (by
    intro v hv hs; by_contra! h
    have := hM v hv h; omega)
  simpa only [hd] using transfer_triangular (M*U) ht (hd ▸ hdet) hT m hm

/-- This type uses only the predicate and statement of the integer problem, not any Spec theorem. -/
abbrev IntegerClaim := ∃ C > (0:ℝ), ∀ (N : ℕ) (A : Finset ℕ),
    (A ⊆ Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective) →
      N ≠ 0 → C * 2^A.card < N

/-- The hypothetical block family is an input, not constructed by this theorem. -/
theorem conditional_disproof {c : ℝ} (hc : c < 1) (hf : Family c) : ¬ IntegerClaim := by
  have hc0 : 0 ≤ c := by
    obtain ⟨k,M,_,h,_⟩ := hf 0
    by_contra! hneg
    have := mul_neg_of_neg_of_pos hneg (show (0:ℝ) < 2^k by positivity)
    have : (0:ℝ) ≤ M.det.natAbs := by positivity
    linarith
  rintro ⟨C,hC,hbound⟩
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one hC hc
  obtain ⟨k,M,hdet,hsize,hM⟩ := amplify hc0 hf t
  obtain ⟨N,A,hN,ha,hi,hr⟩ := transfer_matrix M hdet hM 1 (by decide)
  have hn : 2^k * N ≤ M.det.natAbs * 2^A.card := by
    simp only [one_mul, pow_succ (2:ℕ) k] at hr; nlinarith only [hr]
  have hn' : (2:ℝ)^k * N ≤ M.det.natAbs * (2:ℝ)^A.card := by exact_mod_cast hn
  have hu : (N:ℝ) ≤ c^t * 2^A.card := by
    apply le_of_mul_le_mul_left (a := (2:ℝ)^k) _ (by positivity)
    calc _ ≤ _ := hn'
         _ ≤ c^t * 2^k * 2^A.card := mul_le_mul_of_nonneg_right hsize (by positivity)
         _ = _ := by ring
  exact (not_lt_of_ge (hu.trans (mul_le_mul_of_nonneg_right ht.le (by positivity))))
    (hbound N A ⟨ha,hi⟩ hN.ne')
end DriftRadix
