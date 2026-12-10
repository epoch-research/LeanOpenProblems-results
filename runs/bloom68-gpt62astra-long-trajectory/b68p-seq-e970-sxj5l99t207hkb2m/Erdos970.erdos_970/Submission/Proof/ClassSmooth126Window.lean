import Mathlib

/-! # A common physical majorant on integer offsets

`b+1` is the length of each short uniform box. Independently subtract `k`
box digits from an index in `[0,N+k*b)`. The pushforward of counting measure
on the long index, and probability measure on the digits, has density `weight`.
It is fixed *before* any modulus or residue is supplied.
-/
namespace Erdos970.Research.ClassSmooth126
open Finset
noncomputable section

abbrev Digits (b k : ℕ) := Fin k → Fin (b+1)
def shift {b k : ℕ} (v : Digits b k) : ℕ := ∑ j, (v j).val
def width (N b k : ℕ) : ℕ := N + k*b
def sites (N b k : ℕ) : Finset ℤ := Ico (-(k*b : ℕ) : ℤ) (width N b k : ℤ)

theorem shift_le {b k : ℕ} (v : Digits b k) : shift v ≤ k*b := calc
  _ ≤ ∑ _j : Fin k, b := sum_le_sum fun j _ => Nat.le_of_lt_succ (v j).isLt
  _ = _ := by simp

/-- The finite interval density, with no residue or owner parameter. -/
def weight (N b k : ℕ) (x : ℤ) : ℝ :=
  (∑ v : Digits b k, if 0 ≤ x + shift v ∧ x + shift v < width N b k then (1:ℝ) else 0) /
    Fintype.card (Digits b k)

private theorem card_pos (b k : ℕ) : 0 < (Fintype.card (Digits b k) : ℝ) := by
  exact_mod_cast Fintype.card_pos

theorem weight_nonneg (N b k : ℕ) (x : ℤ) : 0 ≤ weight N b k x := by unfold weight; positivity

theorem weight_le_one (N b k : ℕ) (x : ℤ) : weight N b k x ≤ 1 := by
  rw [weight, div_le_one (card_pos b k)]
  calc _ ≤ ∑ _v : Digits b k, (1:ℝ) := sum_le_sum fun _ _ => by split_ifs <;> norm_num
       _ = _ := by simp

theorem weight_eq_one {N : ℕ} (b k : ℕ) {x : ℤ} (hx : 0 ≤ x) (hx' : x < N) :
    weight N b k x = 1 := by
  have h (v : Digits b k) : 0 ≤ x + shift v ∧ x + shift v < width N b k := by
    have := shift_le v; dsimp [width]; omega
  simp only [weight, if_pos (h _), sum_const, card_univ, nsmul_eq_mul, mul_one, div_self (card_pos b k).ne']

theorem weight_eq_zero_of_notMem {N b k : ℕ} {x : ℤ} (hx : x ∉ sites N b k) :
    weight N b k x = 0 := by
  have h (v : Digits b k) : ¬ (0 ≤ x + shift v ∧ x + shift v < width N b k) := by
    have := shift_le v; simp only [sites, mem_Ico] at hx; omega
  simp [weight, h]

/-- Integration against the physical weight as an average of translated boxes. -/
theorem sum_weight_mul (N b k : ℕ) (f : ℤ → ℝ) :
    ∑ x ∈ sites N b k, weight N b k x * f x =
    (∑ v : Digits b k, ∑ i ∈ range (width N b k), f ((i : ℤ) - shift v)) /
      Fintype.card (Digits b k) := by
  classical
  simp only [weight, div_mul_eq_mul_div, sum_mul, ← sum_div, ite_mul, one_mul, zero_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl; intro v _
  rw [← sum_filter]
  symm
  apply sum_bij' (fun (i : ℕ) _ => (i : ℤ) - shift v) (fun (x : ℤ) _ => (x + shift v).toNat)
  · intro i hi; have := shift_le v; simp only [mem_range] at hi
    simp only [mem_filter, sites, mem_Ico]; omega
  · intro x hx; simp only [mem_filter, sites, mem_Ico] at hx; simp only [mem_range]; omega
  · intro i _; omega
  · intro x hx; simp only [mem_filter] at hx; omega
  · intro _ _; rfl

@[simp] theorem mass (N b k : ℕ) : ∑ x ∈ sites N b k, weight N b k x = width N b k := by
  simpa only [mul_one, sum_const, card_range, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (card_pos b k).ne'] using sum_weight_mul N b k (fun _ => 1)

/-- Numerical log-scale smoothing radius (floor only once for all classes). -/
def radius (N : ℕ) (L : ℝ) : ℕ := ⌊(N:ℝ)/L^3⌋₊

/-- In particular take `L = log N ≥ 1`. The relative mass excess is at most
`k/L³`; the inverse short-box length costs at most `L³/N`, without a rounding loss. -/
theorem window_scale {N : ℕ} (k : ℕ) {L : ℝ} (hN : 0 < N) (hL : 1 ≤ L) :
    1 ≤ (width N (radius N L) k : ℝ)/N ∧
    (width N (radius N L) k : ℝ)/N ≤ 1 + (k:ℝ)/L^3 ∧
    (N:ℝ) ≤ ((radius N L : ℝ)+1)*L^3 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hl : 0 < L^3 := pow_pos (zero_lt_one.trans_le hL) _
  have hlo := Nat.floor_le (div_nonneg hN'.le hl.le)
  have hhi := Nat.lt_floor_add_one ((N:ℝ)/L^3)
  simp only [width, radius, Nat.cast_add, Nat.cast_mul]
  refine ⟨(one_le_div hN').2 (le_add_of_nonneg_right (by positivity)), (div_le_iff₀ hN').2 ?_, ((div_lt_iff₀ hl).1 hhi).le⟩
  calc _ ≤ (N:ℝ) + k * (N/L^3) := by gcongr
       _ = _ := by ring

/-- Any finite sample of first differences costs at most two, even at the boundary. -/
theorem variation_le (N b k : ℕ) (S : Finset ℤ) :
    ∑ x ∈ S, |weight N b k (x+1) - weight N b k x| ≤ 2 := by
  classical
  let A := width N b k
  let T (v : Digits b k) (x : ℤ) : ℝ := if 0 ≤ x + shift v ∧ x + shift v < A then 1 else 0
  have diff (v : Digits b k) (x : ℤ) : |T v (x+1) - T v x| ≤
      (if x = -(shift v : ℤ)-1 then (1:ℝ) else 0) + (if x = (A:ℤ)-shift v-1 then 1 else 0) := by
    dsimp [T]; split_ifs <;> norm_num <;> omega
  have single (a : ℤ) : (∑ x ∈ S, if x = a then (1:ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']; split_ifs <;> norm_num
  have h (v : Digits b k) : ∑ x ∈ S, |T v (x+1) - T v x| ≤ 2 := calc
    _ ≤ _ := sum_le_sum fun x _ => diff v x
    _ ≤ _ := by rw [sum_add_distrib]; linarith [single (-(shift v : ℤ)-1), single ((A:ℤ)-shift v-1)]
  change ∑ x ∈ S, |(∑ v, T v (x+1)) / _ - (∑ v, T v x) / _| ≤ 2
  simp only [← sub_div, ← sum_sub_distrib, abs_div, abs_of_nonneg (card_pos b k).le, ← sum_div]
  rw [div_le_iff₀ (card_pos b k)]
  calc _ ≤ ∑ x ∈ S, ∑ v, |T v (x+1) - T v x| := sum_le_sum fun _ _ => abs_sum_le_sum_abs ..
       _ ≤ _ := by rw [sum_comm]; simpa [mul_comm] using sum_le_sum (s := (univ : Finset (Digits b k))) (fun v _ => h v)

/-- The actual (periodized) mass on a physical class, also when the interval wraps. -/
def cell {s : ℕ} (N b k : ℕ) (r : ZMod s) : ℝ :=
  ∑ x ∈ sites N b k, weight N b k x * (if (x : ZMod s) = r then 1 else 0)

theorem cell_boxes {s : ℕ} (N b k : ℕ) (r : ZMod s) : cell N b k r =
    (∑ v : Digits b k, ∑ i ∈ range (width N b k),
      if (i : ZMod s) - shift v = r then (1:ℝ) else 0) / Fintype.card (Digits b k) := by
  simpa only [cell, Int.cast_sub, Int.cast_natCast] using
    sum_weight_mul N b k (fun x => if (x : ZMod s) = r then 1 else 0)

private theorem count_error {s : ℕ} [NeZero s] (A : ℕ) (a : ZMod s) :
    |(∑ i ∈ range A, if (i : ZMod s) = a then (1:ℝ) else 0) - (A:ℝ)/s| ≤ 1 := by
  have hlo := Nat.cast_div_le (m := A) (n := s) (α := ℝ)
  have hhi : (A:ℝ)/s < (↑(A/s):ℝ)+1 := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (NeZero.pos s)), mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ A (NeZero.pos s)
  have he (i : ℕ) : (i : ZMod s) = a ↔ Nat.ModEq s i a.val := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  simp_rw [he]; rw [sum_boole, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card A (NeZero.pos s) a.val, abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

/-- One-unit rounding, not a harmonic logarithm, for the *whole* nonzero error. -/
theorem cell_rounding {s : ℕ} [NeZero s] (N b k : ℕ) (r : ZMod s) :
    |cell N b k r - (width N b k : ℝ)/s| ≤ 1 := by
  let M := (width N b k : ℝ)/s
  let V (v : Digits b k) := ∑ i ∈ range (width N b k), if (i : ZMod s) = r + shift v then (1:ℝ) else 0
  have he : cell N b k r - M = (∑ v, (V v-M)) / Fintype.card (Digits b k) := by
    rw [cell_boxes]; simp only [sub_eq_iff_eq_add,V,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    field_simp [(card_pos b k).ne']; ring
  rw [he, abs_div, abs_of_nonneg (card_pos b k).le, div_le_one (card_pos b k)]
  calc _ ≤ ∑ v, |V v-M| := abs_sum_le_sum_abs ..
       _ ≤ ∑ _v : Digits b k, (1:ℝ) := sum_le_sum fun v _ => count_error _ _
       _ = _ := by simp

/-- Private sites in the original interval may be used without paying for
boundary sites of the smoothed interval. `F` may be an entire sieve square. -/
theorem private_test (N b k : ℕ) (E : Finset ℤ) (F : ℤ → ℝ) (G : ℝ)
    (hE : ∀ x ∈ E, 0 ≤ x ∧ x < N) (hF : ∀ x ∈ E, F x = G)
    {s : ℕ} (r : ZMod s) (hr : ∀ x ∈ E, (x : ZMod s) = r) :
    (E.card : ℝ)*G^2 ≤ ∑ x ∈ sites N b k, weight N b k x *
      (if (x : ZMod s) = r then F x ^ 2 else 0) := by
  have sub : E ⊆ sites N b k := by
    intro x hx; have := hE x hx; simp only [sites, mem_Ico, width]; omega
  calc _ = ∑ _x ∈ E, G^2 := by simp
       _ = ∑ x ∈ E, weight N b k x * (if (x : ZMod s) = r then F x ^ 2 else 0) := by
             exact sum_congr rfl fun x hx => by rw [weight_eq_one b k (hE x hx).1 (hE x hx).2, if_pos (hr x hx), hF x hx, one_mul]
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun x _ _ => mul_nonneg (weight_nonneg ..) (by positivity)

end
end Erdos970.Research.ClassSmooth126
