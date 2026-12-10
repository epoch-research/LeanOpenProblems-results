import Submission.Block
import Submission.TwinKernel

/-!
# The height-two twin block

A short physical word forces each switch potential to lie between its inputs.
Thus the interval occupied by the initial cap contains both final outputs, and
the crossed feedback contracts this interval. Ordering of the two sides is
preserved along the strip, ruling out unequal final outputs.
-/

namespace DSS.Twin

variable {m : ℕ} {L R C : ℕ → ℤ}

private def Between (z a b : ℤ) : Prop := a ≤ z ∧ z ≤ b ∨ b ≤ z ∧ z ≤ a

private theorem round_between {z a b : ℤ} (h : |2*z - a - b| ≤ 1) : Between z a b := by
  have := abs_le.mp h
  unfold Between
  omega

private theorem Between.bounds {z a b lo hi : ℤ} (h : Between z a b)
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) : lo ≤ z ∧ z ≤ hi := by
  rcases h with h | h <;> omega

private structure Rounding (m : ℕ) (L R C : ℕ → ℤ) : Prop where
  seamL : -1 ≤ 2 * L m - R 0 ∧ 2 * L m - R 0 ≤ 1
  seamR : -1 ≤ 2 * R m - L 0 ∧ 2 * R m - L 0 ≤ 1
  stage : ∀ i < m, Between (C i) (L (i+1)) (R (i+1)) ∧
      Between (L i) (L (i+1)) (C i) ∧ Between (R i) (R (i+1)) (C i)

private theorem rounding_of_short {v : W m} (hr : Rows v L R C) (hs : Short v) :
    Rounding m L R C := by
  constructor
  · rw [← hr.seamL]
    exact abs_le.mp (hs (.inl 0))
  · rw [← hr.seamR]
    exact abs_le.mp (hs (.inl 1))
  · intro i hi
    have hk (k : Fin 3) : |row v i k| ≤ 1 := by
      simpa only [row, dif_pos hi] using hs (.inr (⟨i, hi⟩, k))
    obtain ⟨hu, hv, hw⟩ := hr.stage i hi
    exact ⟨round_between (hu ▸ hk 0), round_between (hv ▸ hk 1), round_between (hw ▸ hk 2)⟩

/-- No stage can leave an interval containing both values of its input cap. -/
private theorem Rounding.bounds (h : Rounding m L R C) {lo hi : ℤ}
    (hL : lo ≤ L m ∧ L m ≤ hi) (hR : lo ≤ R m ∧ R m ≤ hi) {j : ℕ} (hj : j ≤ m) :
    (lo ≤ L j ∧ L j ≤ hi) ∧ (lo ≤ R j ∧ R j ≤ hi) := by
  refine Nat.decreasingInduction
    (motive := fun i _ => (lo ≤ L i ∧ L i ≤ hi) ∧ (lo ≤ R i ∧ R i ≤ hi)) ?_ ⟨hL, hR⟩ hj
  intro i hi' ih
  obtain ⟨hc, hl, hr⟩ := h.stage i hi'
  have hc' := hc.bounds ih.1 ih.2
  exact ⟨hl.bounds ih.1 hc', hr.bounds ih.2 hc'⟩

/-- Either orientation of the initial cap is preserved. -/
private theorem Rounding.order (h : Rounding m L R C) {j : ℕ} (hj : j ≤ m) :
    (L m ≤ R m → L j ≤ R j) ∧ (R m ≤ L m → R j ≤ L j) := by
  refine Nat.decreasingInduction
    (motive := fun i _ => (L m ≤ R m → L i ≤ R i) ∧ (R m ≤ L m → R i ≤ L i)) ?_ ⟨id, id⟩ hj
  intro i hi ih
  obtain ⟨hc, hl, hr⟩ := h.stage i hi
  unfold Between at hc hl hr
  constructor
  · intro ho
    have := ih.1 ho
    omega
  · intro ho
    have := ih.2 ho
    omega

/-- The first cap contracts the extremal values. Once the output potentials
are in `[-1,1]`, distinct outputs at the crossed seam would reverse the order. -/
private theorem Rounding.ends (h : Rounding m L R C) : |L 0| ≤ 1 ∧ L 0 = R 0 := by
  have hb := h.bounds (lo := min (L m) (R m)) (hi := max (L m) (R m))
    ⟨min_le_left .., le_max_left ..⟩ ⟨min_le_right .., le_max_right ..⟩ (Nat.zero_le m)
  have hL := h.seamL
  have hR := h.seamR
  have limits : (-1 ≤ L 0 ∧ L 0 ≤ 1) ∧ (-1 ≤ R 0 ∧ R 0 ≤ 1) := by
    rcases le_total (L m) (R m) with ho | ho
    · rw [min_eq_left ho, max_eq_right ho] at hb
      omega
    · rw [min_eq_right ho, max_eq_left ho] at hb
      omega
  refine ⟨abs_le.mpr limits.1, ?_⟩
  have ho := h.order (Nat.zero_le m)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := ho.2 (by omega)
    omega
  · have := ho.1 (by omega)
    omega

private theorem zero_of_ends {v : W m} (hr : Rows v L R C) (h : Rounding m L R C)
    (hzL : L 0 = 0) (hzR : R 0 = 0) : v = 0 := by
  have hL := h.seamL
  have hR := h.seamR
  have Lm : L m = 0 := by omega
  have Rm : R m = 0 := by omega
  have caps (i : ℕ) (hi : i ≤ m) : L i = 0 ∧ R i = 0 := by
    have := h.bounds (lo := 0) (hi := 0) (by simp [Lm]) (by simp [Rm]) hi
    omega
  funext k
  cases k with
  | inl k =>
    fin_cases k
    · change x v = 0
      rw [hr.seamL, Lm, hzR]; norm_num
    · change y v = 0
      rw [hr.seamR, Rm, hzL]; norm_num
  | inr jk =>
    obtain ⟨i, k⟩ := jk
    change v (.inr (i, k)) = 0
    rw [← row_fin v i k]
    have h1 := caps i i.isLt.le
    have h2 := caps (i+1 : ℕ) i.isLt
    have hc := (h.stage i i.isLt).1
    unfold Between at hc
    have hrows := hr.stage i i.isLt
    have hC : C i = 0 := by omega
    rw [hC, h1.1, h1.2, h2.1, h2.2] at hrows
    simp only [mul_zero, sub_zero] at hrows
    fin_cases k
    · exact hrows.1
    · exact hrows.2.1
    · exact hrows.2.2

theorem read_short (v : K m) (hs : Short (v : W m)) :
    |port m v| ≤ 1 ∧ height (v : W m) = 2 * port m v ∧ (port m v = 0 → (v : W m) = 0) := by
  have hr := rows_of_mem v.property
  have h := rounding_of_short hr hs
  obtain ⟨hb, heq⟩ := h.ends
  change |left (v : W m) 0| ≤ 1 ∧ height (v : W m) = 2 * left (v : W m) 0 ∧
    (left (v : W m) 0 = 0 → (v : W m) = 0)
  refine ⟨hb, ?_, fun hz => zero_of_ends hr h hz (heq.symm.trans hz)⟩
  have := height_from_cap v.property
  omega

/-- The ported block with `m` interior comparison stages. -/
def block (m : ℕ) : Block (Slot m) 2 where
  ker := K m
  index_ne := index_ne m
  port := port m
  onto := port_onto m
  read_short := read_short

theorem card_slot (m : ℕ) : Fintype.card (Slot m) = 2 + m * 3 := by simp [Slot]

theorem excess_le (m : ℕ) : (block m).excess ≤ 1 + (1/2 : ℝ) ^ (m+1) := by
  have hi : ((K m).index : ℝ) ≤ (den m : ℝ) * 4 ^ m := by exact_mod_cast index_le m
  change 2 * ((K m).index : ℝ) / 2 ^ Fintype.card (Slot m) ≤ _
  rw [card_slot]
  calc
    _ ≤ 2 * ((den m : ℝ) * 4 ^ m) / 2 ^ (2 + m * 3) := by gcongr
    _ = _ := by
      have h4 : (4 : ℝ)^m = 2^m * 2^m := by rw [← mul_pow]; norm_num
      rw [h4, pow_add, pow_mul]
      simp only [den, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, one_div, inv_pow,
        pow_succ]
      field_simp

end DSS.Twin

namespace DSS

/-- Twin blocks achieve normalized excess arbitrarily close to one at height two. -/
theorem near_two : Near 2 := by
  intro e he
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1/2 : ℝ)^m < 2 * (e-1) :=
    exists_pow_lt_of_lt_one (by linarith) (by norm_num)
  refine ⟨Twin.Slot m, inferInstance, Twin.block m, (Twin.excess_le m).trans ?_⟩
  rw [pow_succ]
  linarith

end DSS
