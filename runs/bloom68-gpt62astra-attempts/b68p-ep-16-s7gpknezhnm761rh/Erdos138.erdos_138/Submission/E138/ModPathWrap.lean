import Submission.E138.ModPathMotion

/-! # One signed wrap per coordinate

`WrapCode k` stores a first wrapped slot (or the sentinel `k`) and a sign.
Only the wrap *corrections* have polynomially many schedules: the initial
digits and signed unwrapped slopes are not charged in this count. -/

namespace E138.ModPath

/-- Threshold `k` denotes no wrap. `true` means a positive crossing. -/
abbrev WrapCode (k : ℕ) := Fin (k+1) × Bool

/-- The signed number of periods subtracted at slot `i`. -/
def wrapAt {k : ℕ} (c : WrapCode k) (i : Fin k) : ℤ :=
  if c.1.val ≤ i.val then (if c.2 then 1 else -1) else 0

private theorem exists_cut {k : ℕ} (P : Fin k → Prop) (hm : ∀ a b, a ≤ b → P a → P b) :
    ∃ t : Fin (k+1), ∀ i : Fin k, P i ↔ t.val ≤ i.val := by
  classical
  let s := Finset.univ.filter P
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    have ha : P a := (Finset.mem_filter.mp (s.min'_mem hs)).2
    exact ⟨a.castSucc, fun i => ⟨fun hi => s.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
      fun hi => hm a i hi ha⟩⟩
  · refine ⟨Fin.last k, fun i => ⟨fun hi => (hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).elim,
      fun hi => (Nat.not_le_of_gt i.isLt hi).elim⟩⟩

/-- Exact quotient sequence of a canonical initial digit under an integer
motion of either sign, including a zero increment and a hit exactly on a wall. -/
theorem exists_wrapCode {k : ℕ} {q z e : ℤ} (hz : 0 ≤ z) (hzq : z < q)
    (hsmall : (k:ℤ)*|e| < q) :
    ∃ c : WrapCode k, ∀ i : Fin k, (z + (i.val:ℤ)*e) / q = wrapAt c i := by
  have hq := hz.trans_lt hzq
  have hb (i : Fin k) : -q < z+(i.val:ℤ)*e ∧ z+(i.val:ℤ)*e < q+q := by
    have h : |(i.val:ℤ)*e| < q := calc
      _ = (i.val:ℤ)*|e| := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      _ ≤ (k:ℤ)*|e| := mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) (abs_nonneg _)
      _ < _ := hsmall
    obtain ⟨_, _⟩ := abs_lt.mp h
    omega
  by_cases he : 0 ≤ e
  · obtain ⟨t, ht⟩ := exists_cut (fun i : Fin k => q ≤ z+(i.val:ℤ)*e) (fun a b hab ha =>
      ha.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hab : (a.val:ℤ) ≤ b.val) he) z))
    refine ⟨(t,true), fun i => ?_⟩
    have h := hb i
    have hnonneg := mul_nonneg (Int.natCast_nonneg i.val) he
    by_cases hc : t.val ≤ i.val
    · have := (ht i).mpr hc
      simp only [wrapAt, if_pos hc, ite_true, Int.ediv_eq_iff_of_pos hq, one_mul]
      omega
    · have := mt (ht i).mp hc
      simp only [wrapAt, if_neg hc, Int.ediv_eq_iff_of_pos hq, zero_mul, zero_add]
      omega
  · obtain ⟨t, ht⟩ := exists_cut (fun i : Fin k => z+(i.val:ℤ)*e < 0) (fun a b hab ha =>
      (add_le_add_right (mul_le_mul_of_nonpos_right (by exact_mod_cast hab : (a.val:ℤ) ≤ b.val)
        (le_of_not_ge he)) z).trans_lt ha)
    refine ⟨(t,false), fun i => ?_⟩
    have h := hb i
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg i.val) (le_of_not_ge he)
    by_cases hc : t.val ≤ i.val
    · have := (ht i).mpr hc
      simp only [wrapAt, if_pos hc, Bool.false_eq_true, ↓reduceIte, Int.ediv_eq_iff_of_pos hq, neg_one_mul]
      omega
    · have := mt (ht i).mp hc
      simp only [wrapAt, if_neg hc, Int.ediv_eq_iff_of_pos hq, zero_mul, zero_add]
      omega

/-- A normalized speed bound implies the integer travel condition. -/
theorem short_travel {m k : ℕ} {q : Fin m → ℕ} {e : Fin m → ℤ} {δ : ℝ}
    (hq : ∀ j, 0 < q j) (hs : SpeedLE q e δ) (hk : (k:ℝ)*δ < 1) :
    ∀ j, (k:ℤ)*|e j| < (q j:ℤ) := by
  intro j
  have hq' : 0 < (q j:ℝ) := by exact_mod_cast hq j
  have h : (k:ℝ)*|(e j:ℝ)| < (q j:ℝ) := calc
    _ ≤ (k:ℝ)*(δ*(q j:ℝ)) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hq').mp (hs j)) (Nat.cast_nonneg _)
    _ = ((k:ℝ)*δ)*(q j:ℝ) := (mul_assoc ..).symm
    _ < _ := by simpa only [one_mul] using mul_lt_mul_of_pos_right hk hq'
  exact_mod_cast h

/-- *All* fine digit vectors are recovered from initial digits, signed
unit-time slopes and one finite wrap code per coordinate. -/
theorem exists_wrap_schedule {m k : ℕ} {q : Fin m → ℕ} {K x d : ℤ} {e : Fin m → ℤ}
    (hq : ∀ j, 0 < q j) (he : IsLift q (K*d) e) (hs : ∀ j, (k:ℤ)*|e j| < (q j:ℤ)) :
    ∃ c : Fin m → WrapCode k, ∀ (i : Fin k) j,
      site q K (x + (i.val:ℤ)*d) j = site q K x j + (i.val:ℤ)*e j - wrapAt (c j) i * (q j:ℤ) := by
  have h (j : Fin m) := exists_wrapCode (digit_mem (hq j) K x).1 (digit_mem (hq j) K x).2 (hs j)
  choose c hc using h
  refine ⟨c, fun i j => ?_⟩
  unfold site
  rw [digit_ap (he j) _, ← hc j i]
  linarith only [Int.emod_add_ediv_mul (digit (q j) K x + i.val * e j) (q j:ℤ)]

/-- An explicit universal finite family of wrap words, independent of the
periods, the multiplier, or the magnitude of the digits. -/
def wrapWords (m k : ℕ) : Finset (Fin k → Fin m → ℤ) :=
  Finset.univ.image (fun c : Fin m → WrapCode k => fun i j => wrapAt (c j) i)

theorem card_wrapWords (m k : ℕ) : (wrapWords m k).card ≤ ((k+1)*2)^m := by
  unfold wrapWords
  exact Finset.card_image_le.trans (by simp)

theorem exists_mem_wrapWords {m k : ℕ} {q : Fin m → ℕ} {K x d : ℤ} {e : Fin m → ℤ}
    (hq : ∀ j, 0 < q j) (he : IsLift q (K*d) e) (hs : ∀ j, (k:ℤ)*|e j| < (q j:ℤ)) :
    ∃ w ∈ wrapWords m k, ∀ (i : Fin k) j,
      site q K (x + (i.val:ℤ)*d) j = site q K x j + (i.val:ℤ)*e j - w i j * (q j:ℤ) := by
  obtain ⟨c, hc⟩ := exists_wrap_schedule (x := x) hq he hs
  exact ⟨_, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, hc⟩

end E138.ModPath
