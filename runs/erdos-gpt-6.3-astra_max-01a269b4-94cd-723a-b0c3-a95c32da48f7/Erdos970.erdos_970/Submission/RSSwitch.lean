import Submission.Base
import Submission.RSmallDef

/-!
# Switching the sifted column sum to signed cofactors

At an aligned prime `r`, each column entry gives `V*n - U = m*r`. Keep the
sign of `m` in the divisibility tests, but use `|m|` for the strip bounds.
The term `m = 0` costs at most one entry before weighting by `log r`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol
open Real Finset

/-- The indices for a fixed prime, with `f` putting the sign back on the index. -/
private def row (R l h : ℝ) (η : ℤ) (V z : ℕ) (f : ℕ → ℤ) (r : ℕ) : Finset ℕ :=
  (seg h).filter fun k ↦ r ∈ (strip R l h (f k).natAbs).filter (ok η (f k) V z)

private def signedSet (P N : Finset ℕ) : Finset ℤ :=
  {0} ∪ P.image (fun k : ℕ ↦ (k:ℤ)) ∪ N.image (fun k : ℕ ↦ -(k:ℤ))

/-- Alignment yields the cofactor. Since `m*r - η = V*(n-a)`, the new
sieve tests cancel `V` without any coprimality assumptions on the primes. -/
private lemma switch_entry {a U : ℤ} {V z r n : ℕ} (hV : 0 < V)
    (ha : (r:ℤ) ∣ (V:ℤ)*a - U) (hd : (r:ℤ) ∣ (n:ℤ) - a) (hc : clean a z n) :
    ∃ m : ℤ, (V:ℤ)*n - U = m*r ∧ ok ((V:ℤ)*a - U) m V z r := by
  have hd' : (r:ℤ) ∣ (V:ℤ)*n - U := by
    rw [show (V:ℤ)*n - U = (V:ℤ)*((n:ℤ)-a) + ((V:ℤ)*a-U) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hd _) ha
  obtain ⟨m, hm⟩ := hd'
  rw [mul_comm (r:ℤ)] at hm
  refine ⟨m, hm, ?_⟩
  have he : m*r - ((V:ℤ)*a - U) = (V:ℤ)*((n:ℤ)-a) := by rw [← hm]; ring
  rw [ok, he]
  refine ⟨dvd_mul_right _ _, fun q hq h ↦ hc q hq ?_⟩
  exact (Int.mul_dvd_mul_iff_left (Int.natCast_pos.mpr hV).ne').mp h

/-- Clip both endpoints at zero. The upper strip bound also gives `k ≤ h`
because `r` is in the block above `R`. -/
private lemma mem_row {R l h : ℝ} {η : ℤ} {V z r k : ℕ} {f : ℕ → ℤ}
    (hR : 0 < R) (hr : r ∈ block R) (hk : 0 < k) (hf : (f k).natAbs = k)
    (hok : ok η (f k) V z r) (hl : R*l ≤ (r:ℝ)*k) (hh : (r:ℝ)*k ≤ R*h) :
    k ∈ row R (max 0 l) (max 0 h) η V z f r := by
  have hkr : R*k ≤ (r:ℝ)*k :=
    mul_le_mul_of_nonneg_right (mem_pr.mp hr).2.1.le (Nat.cast_nonneg k)
  have hkh : (k:ℝ) ≤ h := le_of_mul_le_mul_left (hkr.trans hh) hR
  simp only [row, mem_filter, mem_seg, strip, hf]
  refine ⟨⟨hk, hkh.trans (le_max_right _ _)⟩, ⟨hr, ?_, ?_⟩, hok⟩
  · rw [mul_max_of_nonneg _ _ hR.le, mul_zero]
    exact max_le (by positivity) hl
  · exact hh.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le)

/-- For either sign, `0 ≤ V*n ≤ V*R*y` gives the corresponding strip. -/
private lemma cofactor_mem {R y : ℝ} {U η m : ℤ} {V z r n : ℕ}
    (hR : 0 < R) (hr : r ∈ block R) (hn : n ∈ seg (R*y))
    (he : (V:ℤ)*n - U = m*r) (hok : ok η m V z r) :
    m ∈ signedSet
      (row R (loP R U) (hiP R y U V) η V z (fun k ↦ (k:ℤ)) r)
      (row R (loN R y U V) (hiN R U) η V z (fun k ↦ -(k:ℤ)) r) := by
  unfold signedSet
  by_cases hm : m = 0
  · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr hm))
  have hk := Int.natAbs_pos.mpr hm
  have he' : (V:ℝ)*n - U = (m:ℝ)*r := by exact_mod_cast he
  have hvn := mul_nonneg (Nat.cast_nonneg (α := ℝ) V) (Nat.cast_nonneg n)
  have hvy := mul_le_mul_of_nonneg_left (mem_seg.mp hn).2 (Nat.cast_nonneg V)
  rcases Int.natAbs_eq m with hp | hn'
  · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨m.natAbs, ?_, hp.symm⟩))
    rw [hp] at hok he'
    rw [Int.cast_natCast] at he'
    refine mem_row hR hr hk (Int.natAbs_natCast _) hok ?_ ?_
    · rw [mul_div_cancel₀ _ hR.ne']
      linarith only [he', hvn]
    · rw [mul_sub, mul_div_cancel₀ _ hR.ne']
      linarith only [he', hvy]
  · refine mem_union_right _ (mem_image.mpr ⟨m.natAbs, ?_, hn'.symm⟩)
    rw [hn'] at hok he'
    rw [Int.cast_neg, Int.cast_natCast] at he'
    refine mem_row hR hr hk (by rw [Int.natAbs_neg, Int.natAbs_natCast]) hok ?_ ?_
    · rw [mul_sub, mul_div_cancel₀ _ hR.ne']
      linarith only [he', hvy]
    · rw [mul_div_cancel₀ _ hR.ne']
      linarith only [he', hvn]

private lemma card_signedSet (P N : Finset ℕ) :
    (signedSet P N).card ≤ 1 + P.card + N.card := by
  unfold signedSet
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
  exact (card_union_le _ _).trans (Nat.add_le_add (card_singleton _).le card_image_le)

/-- Count by the injective map `n ↦ V*n - U`. Its image is contained in
`r` times the signed set, so no division or choice of inverse is needed. -/
private lemma column_bound {R y : ℝ} {a U : ℤ} {V z r : ℕ}
    (hR : 0 < R) (hr : r ∈ block R) (hV : 0 < V) (ha : (r:ℤ) ∣ (V:ℤ)*a - U) :
    let η := (V:ℤ)*a - U
    col (R*y) a r z ≤ 1 +
      ((row R (loP R U) (hiP R y U V) η V z (fun k ↦ (k:ℤ)) r).card:ℝ) +
      ((row R (loN R y U V) (hiN R U) η V z (fun k ↦ -(k:ℤ)) r).card:ℝ) := by
  intro η
  let P := row R (loP R U) (hiP R y U V) η V z (fun k ↦ (k:ℤ)) r
  let N := row R (loN R y U V) (hiN R U) η V z (fun k ↦ -(k:ℤ)) r
  unfold col
  norm_cast
  refine le_trans ?_ (card_signedSet P N)
  refine le_trans ?_ (card_image_le (s := signedSet P N) (f := fun m : ℤ ↦ m*r))
  refine card_le_card_of_injOn (fun n : ℕ ↦ (V:ℤ)*n - U) ?_ ?_
  · intro n hn
    obtain ⟨hx, hd, hc⟩ := mem_filter.mp hn
    obtain ⟨m, he, hok⟩ := switch_entry hV ha hd hc
    exact mem_image.mpr ⟨m, cofactor_mem hR hr hx he hok, he.symm⟩
  · intro i _ j _ he
    exact Int.ofNat_inj.mp (mul_left_cancel₀ (Int.natCast_pos.mpr hV).ne' (sub_left_inj.mp he))

/-- Transpose the finite incidence sum: for fixed `k` the contributing
primes are exactly those defining `inner`, already a subset of the block. -/
private lemma sum_row (R l h : ℝ) (η : ℤ) (V z : ℕ) (f : ℕ → ℤ) :
    ∑ r ∈ block R, log r * ((row R l h η V z f r).card:ℝ) =
      ∑ k ∈ seg h, inner R l h η (f k) V z := by
  let T (k : ℕ) := (strip R l h (f k).natAbs).filter (ok η (f k) V z)
  have hT (k : ℕ) : T k ⊆ block R := (filter_subset _ _).trans (filter_subset _ _)
  have hw (r : ℕ) : log r * ((row R l h η V z f r).card:ℝ) =
      ∑ k ∈ seg h, if r ∈ T k then log r else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  simp_rw [hw]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hT k)]
  rfl

/-- Switch the exceptional columns to the two signed cofactor sums, with
one extra copy of the prime weight for the possible zero cofactor. -/
theorem switching : Switching := by
  intro R y hR _ a U V z hV η
  let P := row R (loP R U) (hiP R y U V) η V z (fun k ↦ (k:ℤ))
  let N := row R (loN R y U V) (hiN R U) η V z (fun k ↦ -(k:ℤ))
  have hlog (r : ℕ) (hr : r ∈ block R) : 0 ≤ log r :=
    log_nonneg (hR.trans (mem_pr.mp hr).2.1).le
  calc
    _ ≤ ∑ r ∈ (block R).filter (exceptional R y z a U V),
        log r * (1 + ((P r).card:ℝ) + (N r).card) := by
      refine sum_le_sum fun r hr ↦ ?_
      obtain ⟨hb, hx⟩ := mem_filter.mp hr
      exact mul_le_mul_of_nonneg_left
        (column_bound (zero_lt_one.trans hR) hb hV hx.1) (hlog r hb)
    _ ≤ ∑ r ∈ block R, log r * (1 + ((P r).card:ℝ) + (N r).card) := by
      -- After the pointwise majorization we can drop the exceptional restriction.
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r hr _ ↦ ?_
      exact mul_nonneg (hlog r hr) (by positivity)
    _ = _ := by simp only [P, N, mul_add, mul_one, sum_add_distrib, sum_row]

end E970.RatCol
