import Submission.Chain.Contract

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # The ceiling chain on the half-open interval `[0,u)`

All counts below use `SC.cuts`, `SC.wholeEdges` and `SC.Within` themselves.
The last prefix has discrepancy *one*, not zero. Extending that prefix
constantly beyond `u` gives a total, finitely supported multiplicity function.
No coprimality hypothesis is needed for the interval calculation.
-/
namespace SC.Arithmetic
open Finset

/-- Mean number of long arms per site, before the one-unit end correction. -/
def rate (u v : ℕ) : ℚ := ((v-u : ℕ) : ℚ) / u

/-- `prefixCount i` is the total on the first `i` sites (clipped at `u`). -/
def prefixCount (u v i : ℕ) : ℕ :=
  if i < u then ⌈(i : ℚ) * rate u v⌉₊ else v-u+1

/-- Zero-based version: at site `i` put `M_{i+1} - M_i` long arms. -/
def multiplicity (u v i : ℕ) : ℕ := prefixCount u v (i+1) - prefixCount u v i

private lemma rate_nonneg (u v : ℕ) : 0 ≤ rate u v := div_nonneg (by positivity) (by positivity)

private lemma mul_rate {u : ℕ} (hu : 0 < u) (v : ℕ) :
    (u : ℚ) * rate u v = ((v-u : ℕ) : ℚ) := by
  unfold rate
  field_simp

@[simp] theorem prefix_zero {u : ℕ} (hu : 0 < u) (v : ℕ) : prefixCount u v 0 = 0 := by
  simp [prefixCount, hu]

@[simp] theorem prefix_last (u v : ℕ) : prefixCount u v u = v-u+1 := by
  simp [prefixCount]

theorem prefix_mono {u : ℕ} (hu : 0 < u) (v : ℕ) : Monotone (prefixCount u v) := by
  intro i j hij
  by_cases hj : j < u
  · rw [prefixCount, if_pos (hij.trans_lt hj), prefixCount, if_pos hj]
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (rate_nonneg u v))
  simp only [prefixCount, if_neg hj]
  split_ifs with hi
  · apply Nat.le_succ_of_le (Nat.ceil_le.mpr ?_)
    rw [← mul_rate hu v]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) (rate_nonneg u v)
  · exact le_rfl

/-- The discrepancy lies in `[0,1]`, including *both* endpoints of the prefix array. -/
theorem prefix_bounds {u i : ℕ} (hu : 0 < u) (v : ℕ) (hi : i ≤ u) :
    (i : ℚ) * rate u v ≤ prefixCount u v i ∧
      (prefixCount u v i : ℚ) ≤ (i : ℚ) * rate u v + 1 := by
  rcases lt_or_eq_of_le hi with hi | rfl
  · rw [prefixCount, if_pos hi]
    exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (mul_nonneg i.cast_nonneg (rate_nonneg u v))).le⟩
  · rw [prefix_last, mul_rate hu v, Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith, le_rfl⟩

/-- Telescoping on the actual translated `roleSites`, not just on initial intervals. -/
theorem sum_multiplicity {u : ℕ} (hu : 0 < u) (v l h : ℕ) :
    ∑ i ∈ roleSites l h, multiplicity u v i = prefixCount u v (l+h) - prefixCount u v l := by
  rw [roleSites, sum_image (fun _ _ _ _ e ↦ Nat.add_left_cancel e)]
  have hm : Monotone (fun i : ℕ ↦ prefixCount u v (l+i)) :=
    fun _ _ hle ↦ prefix_mono hu v (Nat.add_le_add_left hle l)
  simpa [multiplicity, Nat.add_assoc] using sum_range_tsub hm h

theorem interval_cuts {u : ℕ} (hu : 0 < u) (v l h : ℕ) :
    cuts (multiplicity u v) l h = h + (prefixCount u v (l+h) - prefixCount u v l) := by
  rw [cuts, sum_multiplicity hu]

theorem interval_edges {u : ℕ} (hu : 0 < u) (v k l h : ℕ) :
    wholeEdges k (multiplicity u v) l h =
      k * (h + (prefixCount u v (l+h) - prefixCount u v l) - 1) + h := by
  rw [wholeEdges, interval_cuts hu]

theorem total_cuts {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) :
    cuts (multiplicity u v) 0 u = v+1 := by
  rw [interval_cuts hu]; simp only [zero_add, prefix_last, prefix_zero hu, Nat.sub_zero]; omega

theorem total_edges {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) (k : ℕ) :
    wholeEdges k (multiplicity u v) 0 u = k*v+u := by
  rw [wholeEdges, total_cuts hu huv, Nat.add_sub_cancel]

/-- The key estimate `(r_I-1)u ≤ |I|v`, with natural subtraction. -/
theorem interval_units {u v l h : ℕ} (hu : 0 < u) (huv : u ≤ v) (w : Within 0 u l h) :
    (cuts (multiplicity u v) l h - 1) * u ≤ h*v := by
  have hend : l+h ≤ u := by simpa using w.2.2
  have hl : l ≤ l+h := Nat.le_add_right ..
  have lo := (prefix_bounds hu v (hl.trans hend)).1
  have hi := (prefix_bounds hu v hend).2
  rw [Nat.cast_add, add_mul] at hi
  have hd : ((prefixCount u v (l+h) - prefixCount u v l : ℕ) : ℚ) ≤ (h:ℚ)*rate u v + 1 := by
    rw [Nat.cast_sub (prefix_mono hu v hl)]; linarith
  have hu' : (0 : ℚ) < u := by exact_mod_cast hu
  have ratio : 1 + rate u v = (v:ℚ)/u := by
    rw [rate, Nat.cast_sub huv]; field_simp; ring
  have hc : 1 ≤ cuts (multiplicity u v) l h := w.2.1.trans_le (Nat.le_add_right h _)
  have hs : ((cuts (multiplicity u v) l h - 1 : ℕ) : ℚ) ≤ (h : ℚ) * ((v:ℚ)/u) := by
    rw [Nat.cast_sub hc, interval_cuts hu, Nat.cast_add, Nat.cast_one, ← ratio, mul_add, mul_one]
    linarith
  rw [← mul_div_assoc] at hs
  exact_mod_cast (le_div_iff₀ hu').mp hs

/-- Division-free interval comparison, in exactly the order needed to compare
an interval's slope with the whole chain's slope. -/
theorem interval_cross {u v l h : ℕ} (hu : 0 < u) (huv : u ≤ v) (k : ℕ) (w : Within 0 u l h) :
    (cuts (multiplicity u v) l h - 1) * wholeEdges k (multiplicity u v) 0 u ≤
      (cuts (multiplicity u v) 0 u - 1) * wholeEdges k (multiplicity u v) l h := by
  rw [total_edges hu huv, total_cuts hu huv, Nat.add_sub_cancel, wholeEdges]
  let p := cuts (multiplicity u v) l h - 1
  change p*(k*v+u) ≤ v*(k*p+h)
  calc p*(k*v+u) = v*(k*p) + p*u := by ring
       _ ≤ v*(k*p) + h*v := Nat.add_le_add_left (interval_units hu huv w) _
       _ = v*(k*p+h) := by ring

/-- Excess above the linear exponent for an interval, in rational arithmetic. -/
abbrev slope (k : ℕ) (m : ℕ → ℕ) (l h : ℕ) : ℚ :=
  ((cuts m l h - 1 : ℕ) : ℚ) / (wholeEdges k m l h : ℚ)

theorem slope_le_whole {u v l h : ℕ} (hu : 0 < u) (huv : u ≤ v) (k : ℕ) (w : Within 0 u l h) :
    slope k (multiplicity u v) l h ≤ slope k (multiplicity u v) 0 u := by
  have e₁ : 0 < wholeEdges k (multiplicity u v) l h := Nat.add_pos_right _ w.2.1
  have e₂ : 0 < wholeEdges k (multiplicity u v) 0 u := Nat.add_pos_right _ hu
  apply (div_le_div_iff₀ (by exact_mod_cast e₁) (by exact_mod_cast e₂)).mpr
  exact_mod_cast interval_cross hu huv k w

theorem slope_whole {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) (k : ℕ) :
    slope k (multiplicity u v) 0 u = (v:ℚ) / ((k:ℚ)*v+u) := by
  simp [slope, total_cuts hu huv, total_edges hu huv]

theorem slope_whole_recip {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) (k : ℕ) :
    slope k (multiplicity u v) 0 u = 1 / ((k:ℚ) + (u:ℚ)/v) := by
  have hv : (v:ℚ) ≠ 0 := by exact_mod_cast (hu.trans_le huv).ne'
  have e : (k:ℚ) + (u:ℚ)/v = ((k:ℚ)*v+u)/v := by field_simp
  rw [slope_whole hu huv, e, one_div_div]

/-- The ratio bound with the requested reciprocal excess explicitly on the right. -/
theorem interval_ratio {u v l h : ℕ} (hu : 0 < u) (huv : u ≤ v) (k : ℕ) (w : Within 0 u l h) :
    slope k (multiplicity u v) l h ≤ 1 / ((k:ℚ) + (u:ℚ)/v) :=
  (slope_le_whole hu huv k w).trans_eq (slope_whole_recip hu huv k)

end SC.Arithmetic
