import Submission.Block

/-!
# The congruence lattice of the crossed twin strip

We number the stages in **reverse**: cap 0 is the final cap, cap `m` the
initial one. Row `i < m` is the triple on the passage from cap `i+1` to cap
`i`. This convention makes reconstruction from the finite syndrome a forward
recursion on the index.
-/

namespace DSS.Twin

abbrev Slot (m : ℕ) := Fin 2 ⊕ (Fin m × Fin 3)
abbrev W (m : ℕ) := Word (Slot m)

variable {m : ℕ}

def x (v : W m) : ℤ := v (.inl 0)
def y (v : W m) : ℤ := v (.inl 1)

/-- Extend the physical stage coordinates by zero for natural-number recursion. -/
def row (v : W m) (i : ℕ) (k : Fin 3) : ℤ :=
  if h : i < m then v (.inr (⟨i, h⟩, k)) else 0

@[simp] theorem row_fin (v : W m) (i : Fin m) (k : Fin 3) :
    row v i k = v (.inr (i, k)) := by simp [row, i.isLt]

theorem row_add (a b : W m) (i : ℕ) (k : Fin 3) :
    row (a + b) i k = row a i k + row b i k := by
  by_cases h : i < m <;> simp [row, h]

def t (v : W m) (i : ℕ) : ℤ := row v i 0 + row v i 1 + row v i 2
def e (v : W m) (i : ℕ) : ℤ := row v i 1 - row v i 2

def nextE (v : W m) : ℕ → ℤ
  | 0 => x v - y v
  | i+1 => e v i

/-- Horner form of the weighted sum of the `e`'s. -/
def acc (v : W m) : ℕ → ℤ
  | 0 => 0
  | i+1 => 2 * acc v i + e v i

def den (m : ℕ) : ℕ := 2 ^ (m+1) + 1
instance (m : ℕ) : NeZero (den m) := ⟨by unfold den; positivity⟩

def num (v : W m) : ℤ := x v - y v + 2 * acc v m

def check4 (v : W m) (i : ℕ) : ℤ := t v i + 2 * e v i - 2 * nextE v i

private theorem e_add (a b : W m) (i : ℕ) : e (a+b) i = e a i + e b i := by
  simp only [e, row_add]; abel

private theorem nextE_add (a b : W m) (i : ℕ) :
    nextE (a+b) i = nextE a i + nextE b i := by
  cases i with
  | zero => simp only [nextE, x, y, Pi.add_apply]; abel
  | succ i => exact e_add a b i

private theorem acc_add (a b : W m) (i : ℕ) : acc (a+b) i = acc a i + acc b i := by
  induction i with
  | zero => simp [acc]
  | succ i ih => rw [acc, ih, e_add, acc, acc]; ring

theorem num_add (a b : W m) : num (a+b) = num a + num b := by
  simp only [num, acc_add, x, y, Pi.add_apply]; ring

private theorem check4_add (a b : W m) (i : ℕ) :
    check4 (a+b) i = check4 a i + check4 b i := by
  simp only [check4, t, row_add, e_add, nextE_add]; ring

abbrev Target (m : ℕ) := ZMod (den m) × (Fin m → ZMod 4)

/-- One odd-order check for the crossed seam, and one mod-four check per stage. -/
def syndrome (m : ℕ) : W m →+ Target m :=
  AddMonoidHom.mk' (fun v => ((num v : ZMod (den m)), fun i : Fin m => (check4 v i : ZMod 4)))
    (by
      intro a b
      apply Prod.ext
      · change (num (a+b) : ZMod (den m)) = (num a : ZMod (den m)) + num b
        rw [num_add, Int.cast_add]
      · funext i
        change (check4 (a+b) i : ZMod 4) = (check4 a i : ZMod 4) + check4 b i
        rw [check4_add, Int.cast_add])

abbrev K (m : ℕ) := (syndrome m).ker

theorem mem_K {v : W m} : v ∈ K m ↔
    (den m : ℤ) ∣ num v ∧ ∀ i < m, (4 : ℤ) ∣ check4 v i := by
  change (((num v : ZMod (den m)), fun i : Fin m => (check4 v i : ZMod 4)) = 0) ↔ _
  constructor
  · intro h
    constructor
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrArg Prod.fst h)
    · intro i hi
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
        (congrArg (fun p : Target m => p.2 ⟨i, hi⟩) h)
  · rintro ⟨h0, h4⟩
    apply Prod.ext
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h0
    · funext i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (h4 i i.isLt)

theorem index_ne (m : ℕ) : (K m).index ≠ 0 := by
  rw [K, AddSubgroup.index_ker]
  exact Nat.card_pos.ne'

theorem index_le (m : ℕ) : (K m).index ≤ den m * 4 ^ m := by
  rw [K, AddSubgroup.index_ker]
  calc
    _ ≤ Nat.card (Target m) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = _ := by simp [Nat.card_eq_fintype_card, Target, ZMod.card]

theorem height_eq (v : W m) : height v = x v + y v + ∑ i ∈ Finset.range m, t v i := by
  rw [height, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    ← Fin.sum_univ_eq_sum_range]
  simp only [Fin.sum_univ_three, t, row_fin, x, y]

/-! ## Reconstructing integral potentials

`s` and `d` are the sum and difference of the two cap potentials. At the
output end, the sum is the ordinary height, while the difference is supplied
by the odd check. Going backward a stage subtracts half the triple sum from
`s` and replaces `d` with `2*d - e`.
-/

def terminalD (v : W m) : ℤ := num v / (den m : ℤ)

def d (v : W m) (i : ℕ) : ℤ := 2 ^ i * terminalD v - acc v i

def s (v : W m) (i : ℕ) : ℤ := height v - ∑ j ∈ Finset.range i, t v j / 2

@[simp] theorem d_zero (v : W m) : d v 0 = terminalD v := by simp [d, acc]
@[simp] theorem s_zero (v : W m) : s v 0 = height v := by simp [s]

theorem d_succ (v : W m) (i : ℕ) : d v (i+1) = 2 * d v i - e v i := by
  simp only [d, pow_succ, acc]; ring

theorem s_succ (v : W m) (i : ℕ) : s v (i+1) = s v i - t v i / 2 := by
  simp only [s, Finset.sum_range_succ]; abel

theorem terminalD_exact {v : W m} (hv : v ∈ K m) : (den m : ℤ) * terminalD v = num v :=
  Int.mul_ediv_cancel' (mem_K.mp hv).1

theorem seam_d {v : W m} (hv : v ∈ K m) : 2 * d v m + d v 0 = x v - y v := by
  have h := terminalD_exact hv
  simp only [den, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_succ, Nat.cast_mul, num] at h
  rw [d_zero, d]
  linear_combination h

theorem t_even {v : W m} (hv : v ∈ K m) {i : ℕ} (hi : i < m) : 2 * (t v i / 2) = t v i := by
  obtain ⟨q, hq⟩ := (mem_K.mp hv).2 i hi
  unfold check4 at hq
  omega

theorem seam_s {v : W m} (hv : v ∈ K m) : 2 * s v m - s v 0 = x v + y v := by
  have h : 2 * (∑ j ∈ Finset.range m, t v j / 2) = ∑ j ∈ Finset.range m, t v j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => t_even hv (Finset.mem_range.mp hj)
  rw [s_zero, s]
  have := height_eq v
  omega

/-- At each cap both the sum and the difference have the parity of the `e`
from the stage on the output side (the seam difference at index zero). -/
theorem parity {v : W m} (hv : v ∈ K m) {i : ℕ} (hi : i ≤ m) :
    s v i % 2 = nextE v i % 2 ∧ d v i % 2 = nextE v i % 2 := by
  induction i with
  | zero =>
    have hs := seam_s hv
    have hd := seam_d hv
    simp only [nextE]
    omega
  | succ i ih =>
    have hp := ih (by omega)
    obtain ⟨q, hq⟩ := (mem_K.mp hv).2 i (by omega)
    unfold check4 at hq
    rw [s_succ, d_succ, nextE]
    omega

def left (v : W m) (i : ℕ) : ℤ := (s v i + d v i) / 2
def right (v : W m) (i : ℕ) : ℤ := (s v i - d v i) / 2
def middle (v : W m) (i : ℕ) : ℤ := (row v i 0 + s v (i+1)) / 2

theorem cap_spec {v : W m} (hv : v ∈ K m) {i : ℕ} (hi : i ≤ m) :
    left v i + right v i = s v i ∧ left v i - right v i = d v i := by
  have hp := parity hv hi
  unfold left right
  omega

theorem middle_spec {v : W m} (hv : v ∈ K m) {i : ℕ} (hi : i < m) :
    2 * middle v i = row v i 0 + s v (i+1) := by
  have hp := (parity hv (show i+1 ≤ m from hi)).1
  have he := t_even hv hi
  simp only [nextE, e] at hp
  unfold t at he
  unfold middle
  omega

/-- Rows of the physical word evaluated on a family of cap and middle potentials. -/
structure Rows (v : W m) (L R C : ℕ → ℤ) : Prop where
  seamL : x v = 2 * L m - R 0
  seamR : y v = 2 * R m - L 0
  stage : ∀ i < m, row v i 0 = 2 * C i - L (i+1) - R (i+1) ∧
      row v i 1 = 2 * L i - L (i+1) - C i ∧ row v i 2 = 2 * R i - R (i+1) - C i

theorem rows_of_mem {v : W m} (hv : v ∈ K m) : Rows v (left v) (right v) (middle v) := by
  have h0 := cap_spec hv (Nat.zero_le m)
  have hm := cap_spec hv (le_refl m)
  have hs := seam_s hv
  have hd := seam_d hv
  constructor
  · omega
  · omega
  · intro i hi
    have h1 := cap_spec hv hi.le
    have h2 := cap_spec hv (show i+1 ≤ m from hi)
    have hc := middle_spec hv hi
    have ht : 2 * (s v i - s v (i+1)) = t v i := by
      have := s_succ v i
      have := t_even hv hi
      omega
    have he := d_succ v i
    unfold t at ht
    unfold e at he
    omega

theorem height_from_cap {v : W m} (hv : v ∈ K m) : height v = left v 0 + right v 0 := by
  simpa using (cap_spec hv (Nat.zero_le m)).1.symm

/-! ## The integral port on the entire kernel -/

theorem terminalD_add {a b : W m} (ha : a ∈ K m) (hb : b ∈ K m) :
    terminalD (a+b) = terminalD a + terminalD b := by
  apply mul_left_cancel₀ (show (den m : ℤ) ≠ 0 by exact_mod_cast NeZero.ne (den m))
  rw [mul_add, terminalD_exact ha, terminalD_exact hb, terminalD_exact ((K m).add_mem ha hb),
    num_add]

theorem twice_left {v : W m} (hv : v ∈ K m) : 2 * left v 0 = height v + terminalD v := by
  have h := cap_spec hv (Nat.zero_le m)
  rw [s_zero, d_zero] at h
  omega

def port (m : ℕ) : K m →+ ℤ :=
  AddMonoidHom.mk' (fun a => left (a : W m) 0) (by
    intro a b
    have h := twice_left ((K m).add_mem a.property b.property)
    have hheight : height ((a : W m) + (b : W m)) = height (a : W m) + height (b : W m) := by
      simp [height, Finset.sum_add_distrib]
    rw [hheight, terminalD_add a.property b.property] at h
    have ha := twice_left a.property
    have hb := twice_left b.property
    change left ((a : W m) + (b : W m)) 0 = left (a : W m) 0 + left (b : W m) 0
    omega)

/-- The physical word coming from constant potential `z`. -/
def constantReturn (m : ℕ) (z : ℤ) : W m := Sum.elim (fun _ => z) (fun _ => 0)

@[simp] theorem row_constantReturn (m i : ℕ) (z : ℤ) (k : Fin 3) :
    row (constantReturn m z) i k = 0 := by
  by_cases hi : i < m <;> simp [row, hi, constantReturn]

private theorem acc_constantReturn (m : ℕ) (z : ℤ) (i : ℕ) : acc (constantReturn m z) i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [acc, ih, e]

private theorem num_constantReturn (m : ℕ) (z : ℤ) : num (constantReturn m z) = 0 := by
  rw [num, acc_constantReturn]
  simp [x, y, constantReturn]

theorem port_onto (m : ℕ) : Function.Surjective (port m) := by
  intro z
  have hv : constantReturn m z ∈ K m := by
    apply mem_K.mpr
    constructor
    · simp [num_constantReturn]
    · intro i hi
      have hn : nextE (constantReturn m z) i = 0 := by
        cases i with
        | zero => simp [nextE, x, y, constantReturn]
        | succ i => simp [nextE, e]
      simp [check4, hn, t, e]
  refine ⟨⟨constantReturn m z, hv⟩, ?_⟩
  change left (constantReturn m z) 0 = z
  have h := twice_left hv
  simp only [height_eq, terminalD, num_constantReturn, Int.zero_ediv, t, row_constantReturn,
    add_zero, Finset.sum_const_zero] at h
  change 2 * left (constantReturn m z) 0 = z + z at h
  omega

end DSS.Twin
