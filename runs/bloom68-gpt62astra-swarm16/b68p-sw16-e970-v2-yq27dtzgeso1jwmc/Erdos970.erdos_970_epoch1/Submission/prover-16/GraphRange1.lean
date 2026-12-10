import Mathlib

/-!
# Ranges in the small rational graph

A geometric interface only: bound the signed integer support; convert the area of each
oriented product slice into a whole, endpoint-safe prime interval; bound the moduli at
which cylinder estimates are needed. No estimate for primes or for cofactor abundance
is assumed or asserted here.

* `finite_envelope` (natural `J`) and `finite_envelope_rpow` (real `j`) use a real witness
  in `[R,2R]`. The sharper inequality is `2 |m| ≤ K₀ Q`; the ceiling only enters the
  cardinality. The envelope includes zero, which must not be used as a divisor in slicing.
* `terminal_windows` gives exact lengths and full legal bags for every member of any
  finite family of **nonzero** signed cofactors. A zero-area closed singleton may still
  contain a prime. For strictly `(u,v]` consumers, `exists_prime_subslice` works for
  every `ε>0`; it loses at most `ε/|m|` in length and no strictly interior prime.
* `eventually_cylinder_height_on_powers`: fix `η>0, A≥0, J,D:ℕ` before the height
  cutoff. Quantify *all* `R≥H^η`, `2≤Q≤(log H)^A`, graphs of height `≤Q^J`, and
  `h≤⌊Q^(2/5)⌋₊^D` after it. `D` is the fixed sieve exponent, not the graph exponent.
-/

namespace Erdos970.GraphRange1

open Set MeasureTheory Filter

/-! ## The integer support -/

/-- Endpoints of the source window on the signed product, not on its absolute value. -/
noncomputable def zLo (a : ℤ) (b : ℕ) (R Q : ℝ) : ℝ := b * R * Q / 4 - a

noncomputable def zHi (a : ℤ) (b : ℕ) (R Q : ℝ) : ℝ := b * R * Q / 2 - a

/-- A real slope suffices. No primality, invertibility, or sign of `m` is required. -/
def Intersects (a : ℤ) (b : ℕ) (R Q : ℝ) (m : ℤ) : Prop :=
  ∃ y ∈ Icc R (2 * R), (m : ℝ) * y ∈ Ioc (zLo a b R Q) (zHi a b R Q)

/-- Symmetric integer envelope; the ceiling is in `ℤ`, the radius is real. -/
noncomputable def envelope (T : ℝ) : Finset ℤ := Finset.Icc (-⌈T⌉) ⌈T⌉

variable {a m : ℤ} {b : ℕ} {Q R T : ℝ} {J : ℕ}

/-- The factor `1/2` in the physical upper endpoint survives the support bound. -/
theorem two_mul_abs_le (hR : 0 < R) (hQ : 2 ≤ Q) (hm : Intersects a b R Q m) :
    2 * |(m : ℝ)| ≤ ((b : ℝ) + |(a : ℝ)| / R) * Q := by
  obtain ⟨y, hy, hl, hu⟩ := hm
  change (b : ℝ) * R * Q / 4 - a < (m : ℝ) * y at hl
  change (m : ℝ) * y ≤ (b : ℝ) * R * Q / 2 - a at hu
  have hQ₀ : 0 ≤ Q := by linarith
  have hpos : 0 ≤ (m : ℝ) * y + a := by
    linarith only [hl, show 0 ≤ (b : ℝ) * R * Q / 4 by positivity]
  have hmR : |(m : ℝ)| * R ≤ (b : ℝ) * R * Q / 2 + |(a : ℝ)| := calc
    _ ≤ |(m : ℝ)| * y := mul_le_mul_of_nonneg_left hy.1 (abs_nonneg _)
    _ = |(m : ℝ) * y| := by rw [abs_mul, abs_of_nonneg (hR.le.trans hy.1)]
    _ = |((m : ℝ) * y + a) - a| := by rw [add_sub_cancel_right]
    _ ≤ |(m : ℝ) * y + a| + |(a : ℝ)| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg hpos]; linarith only [hu]
  have hdiv := (le_div_iff₀ hR).2 hmR
  rw [add_div, show (b : ℝ) * R * Q / 2 / R = b * Q / 2 by field_simp] at hdiv
  linarith only [hdiv, mul_le_mul_of_nonneg_left hQ (div_nonneg (abs_nonneg (a : ℝ)) hR.le)]

/-- Any real bound on the graph height may be used, not just a power with integer exponent. -/
theorem abs_le_half_of_intersects (hR : 0 < R) (hQ : 2 ≤ Q)
    (hK : (b : ℝ) + |(a : ℝ)| / R ≤ T) (hm : Intersects a b R Q m) :
    |(m : ℝ)| ≤ T * Q / 2 := by
  linarith only [two_mul_abs_le hR hQ hm, mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ Q)]

theorem mem_envelope_of_abs_le {x : ℤ} (hx : |(x : ℝ)| ≤ T) : x ∈ envelope T := by
  obtain ⟨hl, hu⟩ := abs_le.mp (hx.trans (Int.le_ceil T))
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem envelope_card (hT : 0 ≤ T) : ((envelope T).card : ℝ) = 2 * (⌈T⌉ : ℝ) + 1 := by
  have h := Int.ceil_nonneg hT
  have he := Int.card_Icc_of_le (-⌈T⌉) ⌈T⌉ (by omega)
  unfold envelope
  have h' : ((Finset.Icc (-⌈T⌉) ⌈T⌉).card : ℤ) = 2 * ⌈T⌉ + 1 := by omega
  exact_mod_cast h'

theorem envelope_card_lt (hT : 0 ≤ T) : ((envelope T).card : ℝ) < 2 * T + 3 := by
  rw [envelope_card hT]
  linarith only [Int.ceil_lt_add_one T]

/-- A bound on the unexponentiated height `T` works equally well for natural or real
exponents. No ceilings are taken on either `Q` or `T` separately. -/
theorem finite_envelope_mul (hR : 0 < R) (hQ : 2 ≤ Q) (hT : 1 ≤ T)
    (hK : (b : ℝ) + |(a : ℝ)| / R ≤ T) :
    (∀ m : ℤ, Intersects a b R Q m → |(m : ℝ)| ≤ T * Q ∧ m ∈ envelope (T * Q)) ∧
      ((envelope (T * Q)).card : ℝ) ≤ 4 * (T * Q) := by
  have hx : 2 ≤ T * Q := hQ.trans (le_mul_of_one_le_left (by linarith) hT)
  constructor
  · intro n hn
    have h : |(n : ℝ)| ≤ T * Q := by linarith only [abs_le_half_of_intersects hR hQ hK hn, hx]
    exact ⟨h, mem_envelope_of_abs_le h⟩
  · linarith only [hx, envelope_card_lt (show 0 ≤ T * Q by linarith only [hx])]

/-- Height, membership in the literal ceiling interval, and its cardinal, in the natural
exponent convention of the sieve. -/
theorem finite_envelope (hR : 1 ≤ R) (hQ : 2 ≤ Q)
    (hK : (b : ℝ) + |(a : ℝ)| / R ≤ Q ^ J) :
    (∀ m : ℤ, Intersects a b R Q m → |(m : ℝ)| ≤ Q ^ (J + 1) ∧
      m ∈ envelope (Q ^ (J + 1))) ∧
      ((envelope (Q ^ (J + 1))).card : ℝ) ≤ 4 * Q ^ (J + 1) + 1 := by
  have h := finite_envelope_mul (zero_lt_one.trans_le hR) hQ (one_le_pow₀ (by linarith)) hK
  rw [← pow_succ] at h
  exact ⟨h.1, by linarith only [h.2]⟩

/-- Real exponent variant. Positivity of the natural denominator implies `1 ≤ Q^j`;
`j` itself needs no sign assumption. -/
theorem finite_envelope_rpow {j : ℝ} (hb : 0 < b) (hR : 1 ≤ R) (hQ : 2 ≤ Q)
    (hK : (b : ℝ) + |(a : ℝ)| / R ≤ Q ^ j) :
    (∀ m : ℤ, Intersects a b R Q m → |(m : ℝ)| ≤ Q ^ (j + 1) ∧
      m ∈ envelope (Q ^ (j + 1))) ∧
      ((envelope (Q ^ (j + 1))).card : ℝ) ≤ 4 * Q ^ (j + 1) + 1 := by
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h₁ : 1 ≤ Q ^ j := hb₁.trans ((le_add_of_nonneg_right (div_nonneg (abs_nonneg _)
    (zero_le_one.trans hR))).trans hK)
  have h := finite_envelope_mul (zero_lt_one.trans_le hR) hQ h₁ hK
  rw [← Real.rpow_add_one (by linarith : Q ≠ 0)] at h
  exact ⟨h.1, by linarith only [h.2]⟩

/-- Feed a cofactor filter to a cardinality budget `CM * Q^(J+1)` with `CM = 4`. -/
theorem card_le_of_intersects (hR : 1 ≤ R) (hQ : 2 ≤ Q)
    (hK : (b : ℝ) + |(a : ℝ)| / R ≤ Q ^ J) (M : Finset ℤ)
    (hM : ∀ m ∈ M, Intersects a b R Q m) : (M.card : ℝ) ≤ 4 * Q ^ (J + 1) := by
  have h := finite_envelope_mul (zero_lt_one.trans_le hR) hQ (one_le_pow₀ (by linarith)) hK
  rw [← pow_succ] at h
  exact (Nat.cast_le.mpr (Finset.card_le_card (s := M) (t := envelope (Q ^ (J + 1)))
    (fun _ hm ↦ (h.1 _ (hM _ hm)).2))).trans h.2

/-- Exact type for the small-prime-divisor deletion: `m` is signed, `b*m.natAbs` natural. -/
theorem bm_height (hR : 1 ≤ R) (hQ : 2 ≤ Q) (hK : (b : ℝ) + |(a : ℝ)| / R ≤ Q ^ J)
    (hm : Intersects a b R Q m) : ((b * m.natAbs : ℕ) : ℝ) ≤ Q ^ (2 * J + 1) := by
  have hb : (b : ℝ) ≤ Q ^ J := (le_add_of_nonneg_right (div_nonneg (abs_nonneg _)
    (zero_le_one.trans hR))).trans hK
  have hn : (m.natAbs : ℝ) = |(m : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [Nat.cast_mul, hn, two_mul, add_assoc, pow_add]
  exact mul_le_mul hb (((finite_envelope hR hQ hK).1 _ hm).1) (abs_nonneg _) (by positivity)

/-! ## Signed slicing and whole prime intervals -/

/-- The exact slope slice of `(s,t]` on a closed terminal interval `[l,r]`. -/
def slice (l r s t : ℝ) (m : ℤ) : Set ℝ :=
  Icc l r ∩ (fun y : ℝ ↦ (m : ℝ) * y) ⁻¹' Ioc s t

variable {l r s t u v : ℝ}

/-- Two legal witnesses certify *all* intervening slopes. This form needs no
interiority or sign hypothesis and works for narrower brackets supplied by a caller. -/
theorem between_subset_slice (hu : u ∈ slice l r s t m) (hv : v ∈ slice l r s t m) :
    Icc u v ⊆ slice l r s t m := by
  apply OrdConnected.out _ hu hv
  apply ordConnected_Icc.inter
  rcases le_total 0 (m : ℝ) with hm | hm
  · exact ordConnected_Ioc.preimage_mono fun _ _ h ↦ mul_le_mul_of_nonneg_left h hm
  · exact ordConnected_Ioc.preimage_anti fun _ _ h ↦ mul_le_mul_of_nonpos_left h hm

theorem slice_pos (hm : 0 < m) :
    slice l r s t m = Icc l r ∩ Ioc (s / m) (t / m) := by
  have h : 0 < (m : ℝ) := Int.cast_pos.mpr hm
  ext y
  simp only [slice, mem_inter_iff, mem_preimage, mem_Ioc, div_lt_iff₀' h, le_div_iff₀' h]

/-- In the negative case the lower endpoint is CLOSED and the upper endpoint OPEN
before clipping to the terminal interval. -/
theorem slice_neg (hm : m < 0) :
    slice l r s t m = Icc l r ∩ Ico (t / m) (s / m) := by
  have h : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
  ext y
  simp only [slice, mem_inter_iff, mem_preimage, mem_Ioc, mem_Ico, div_le_iff_of_neg' h,
    lt_div_iff_of_neg' h]
  exact and_congr_right fun _ ↦ and_comm

/-- The ends of the *clipped* slice, interpreted for nonzero `m`. They need not be
ordered: a negative difference means zero length. -/
noncomputable def leftEnd (l s t : ℝ) (m : ℤ) : ℝ := max l (if 0 < m then s / m else t / m)

noncomputable def rightEnd (r s t : ℝ) (m : ℤ) : ℝ := min r (if 0 < m then t / m else s / m)

/-- Endpoint-independent description, also valid when the slice is empty or a singleton. -/
theorem slice_sandwich (hm : m ≠ 0) :
    Ioo (leftEnd l s t m) (rightEnd r s t m) ⊆ slice l r s t m ∧
      slice l r s t m ⊆ Icc (leftEnd l s t m) (rightEnd r s t m) := by
  rcases lt_or_gt_of_ne hm with hn | hp
  · rw [slice_neg hn]
    simp only [leftEnd, rightEnd, if_neg hn.not_gt]
    constructor
    · rintro y ⟨hl, hr⟩
      obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hl
      obtain ⟨h₃, h₄⟩ := lt_min_iff.mp hr
      exact ⟨⟨h₁.le, h₃.le⟩, h₂.le, h₄⟩
    · rintro y ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      exact ⟨max_le h₁ h₃, le_min h₂ h₄.le⟩
  · rw [slice_pos hp]
    simp only [leftEnd, rightEnd, if_pos hp]
    constructor
    · rintro y ⟨hl, hr⟩
      obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hl
      obtain ⟨h₃, h₄⟩ := lt_min_iff.mp hr
      exact ⟨⟨h₁.le, h₃.le⟩, h₂, h₄.le⟩
    · rintro y ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      exact ⟨max_le h₁ h₃.le, le_min h₂ h₄⟩

/-- True Lebesgue length, independent of which endpoint(s) belong. -/
theorem length_slice (hm : m ≠ 0) :
    volume.real (slice l r s t m) = max (rightEnd r s t m - leftEnd l s t m) 0 := by
  obtain ⟨hi, ho⟩ := slice_sandwich (l := l) (r := r) (s := s) (t := t) hm
  have he := le_antisymm (measure_mono (μ := volume) ho |>.trans_eq Real.volume_Icc)
    (Real.volume_Ioo.symm.trans_le (measure_mono hi))
  rw [measureReal_def, he, ENNReal.toReal_ofReal']

/-- A per-cofactor bracket given only by its two valid endpoints supplies its full
width to the exact slice area. No uniform lower bound on the widths is needed. -/
theorem width_le_length_of_endpoints (hm : m ≠ 0)
    (hu : u ∈ slice l r s t m) (hv : v ∈ slice l r s t m) :
    v - u ≤ volume.real (slice l r s t m) := by
  rw [length_slice hm]
  have ho := (slice_sandwich (l := l) (r := r) (s := s) (t := t) hm).2
  exact (sub_le_sub (ho hv).2 (ho hu).1).trans (le_max_left ..)

/-- The actual full prime bag on `(u,v]`, with the natural floors used in the SW input. -/
noncomputable def primeIoc (u v : ℝ) : Finset ℕ := (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime

@[simp] theorem mem_primeIoc {P : ℕ} : P ∈ primeIoc u v ↔ P.Prime ∧ (P : ℝ) ∈ Ioc u v := by
  rw [primeIoc, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun ⟨⟨hl, ht⟩, hp⟩ ↦ ⟨hp, (Nat.floor_lt' hp.ne_zero).1 hl,
    (Nat.le_floor_iff' hp.ne_zero).1 ht⟩,
    fun ⟨hp, hl, ht⟩ ↦ ⟨⟨(Nat.floor_lt' hp.ne_zero).2 hl, (Nat.le_floor_iff' hp.ne_zero).2 ht⟩, hp⟩⟩

/-- Move an open right endpoint strictly inward, by at most `δ` and at most half
the width. Choosing it also above `ceil(v)-1` retains *every* integer strictly below
`v` that was above `u`, even for extremely short slices. -/
private theorem trim_right (huv : u < v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ℝ, w < v ∧ v - w ≤ δ ∧ (v - u) / 2 ≤ w - u ∧
      ∀ P : ℕ, (P : ℝ) < v → (P : ℝ) ≤ w := by
  let d := min δ ((v - u) / 2)
  let w := max (v - d) ((⌈v⌉ : ℝ) - 1)
  have hd : 0 < d := lt_min hδ (by linarith only [huv])
  have hw : v - d ≤ w := le_max_left ..
  refine ⟨w, max_lt (by linarith only [hd]) (by linarith only [Int.ceil_lt_add_one v]),
    by linarith only [hw, show d ≤ δ from min_le_left ..],
    by linarith only [hw, show d ≤ (v - u) / 2 from min_le_right ..], ?_⟩
  intro P hP
  have hh : (P : ℤ) < ⌈v⌉ := Int.lt_ceil.mpr (by simpa only [Int.cast_natCast] using hP)
  have hc : (P : ℝ) ≤ (⌈v⌉ : ℝ) - 1 := by exact_mod_cast (show (P : ℤ) ≤ ⌈v⌉ - 1 by omega)
  exact hc.trans (le_max_right ..)

/-- Ordered SW endpoints in `[l,r]` for *every* nonzero signed cofactor. The length
lost is at most `ε/|m|`, and at most half the true length. No interior prime is lost.
For a zero-length slice use the empty interval `(l,l]` (no positive-length hypothesis
on an entire family is needed). -/
theorem exists_prime_subslice (hlr : l ≤ r) (hm : m ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : ℝ, l ≤ u ∧ u ≤ v ∧ v ≤ r ∧ Ioc u v ⊆ slice l r s t m ∧
      volume.real (slice l r s t m) - (v - u) ≤ ε / |(m : ℝ)| ∧
      volume.real (slice l r s t m) / 2 ≤ v - u ∧
      ∀ P : ℕ, P ∈ primeIoc u v ↔ P.Prime ∧
        (P : ℝ) ∈ Ioo (leftEnd l s t m) (rightEnd r s t m) := by
  let L := leftEnd l s t m
  let V := rightEnd r s t m
  have hlen : volume.real (slice l r s t m) = max (V - L) 0 := length_slice hm
  have hd : 0 < ε / |(m : ℝ)| := div_pos hε (abs_pos.mpr (Int.cast_ne_zero.mpr hm))
  by_cases h : L < V
  · rw [max_eq_left (sub_nonneg.mpr h.le)] at hlen
    obtain ⟨v, hv, hδ, hhalf, hn⟩ := trim_right h hd
    have hsub : Ioc L v ⊆ Ioo L V := fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hv⟩
    refine ⟨L, v, le_max_left .., by linarith only [h, hhalf], hv.le.trans (min_le_left ..),
      hsub.trans (slice_sandwich hm).1, by rw [hlen]; linarith only [hδ], hlen ▸ hhalf, ?_⟩
    intro P
    rw [mem_primeIoc]
    exact and_congr_right fun _ ↦ ⟨fun hP ↦ hsub hP, fun hP ↦ ⟨hP.1, hn P hP.2⟩⟩
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))] at hlen
    refine ⟨l, l, le_rfl, le_rfl, hlr, by simp, by simpa only [hlen, sub_self, sub_zero] using hd.le,
      by simp [hlen], ?_⟩
    intro P
    rw [mem_primeIoc, Ioc_self, Ioo_eq_empty h]

/-- All legal primes, including exactly the legal endpoint primes. -/
noncomputable def slicePrimes (l r s t : ℝ) (m : ℤ) : Finset ℕ := by
  classical exact (Nat.primesLE ⌊r⌋₊).filter fun P ↦ (P : ℝ) ∈ slice l r s t m

@[simp] theorem mem_slicePrimes {P : ℕ} :
    P ∈ slicePrimes l r s t m ↔ P.Prime ∧ (P : ℝ) ∈ slice l r s t m := by
  classical
  simp only [slicePrimes, Finset.mem_filter, Nat.mem_primesLE]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun ⟨hp, hs⟩ ↦ ⟨⟨Nat.le_floor hs.1.2, hp⟩, hs⟩⟩

/-- Endpoint-flexible SW input: every interior prime, only primes in the closure. -/
structure PrimeRange (S : Finset ℕ) (u v : ℝ) : Prop where
  interior : ∀ P : ℕ, P.Prime → (P : ℝ) ∈ Ioo u v → P ∈ S
  closed : ∀ P ∈ S, P.Prime ∧ (P : ℝ) ∈ Icc u v

/-- With endpoint-flexible SW the *entire* legal bag is a prime window of exactly the
Lebesgue length; there is no trimming, rounding, or per-cofactor error. -/
theorem full_prime_window (hlr : l ≤ r) (hm : m ≠ 0) :
    ∃ u v : ℝ, l ≤ u ∧ u ≤ v ∧ v ≤ r ∧ v - u = volume.real (slice l r s t m) ∧
      PrimeRange (slicePrimes l r s t m) u v := by
  let L := leftEnd l s t m
  let V := rightEnd r s t m
  have ⟨hi, ho⟩ := slice_sandwich (l := l) (r := r) (s := s) (t := t) hm
  rw [length_slice hm]
  by_cases h : L ≤ V
  · refine ⟨L, V, le_max_left .., h, min_le_left .., (max_eq_left (sub_nonneg.mpr h)).symm,
      fun _ hp hx ↦ mem_slicePrimes.2 ⟨hp, hi hx⟩, ?_⟩
    intro P hP
    exact ⟨(mem_slicePrimes.1 hP).1, ho (mem_slicePrimes.1 hP).2⟩
  · have he : slice l r s t m = ∅ := subset_empty_iff.mp (Icc_eq_empty h ▸ ho)
    refine ⟨l, l, le_rfl, le_rfl, hlr, by rw [sub_self, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))],
      fun _ _ hx ↦ False.elim (hx.1.not_ge hx.2.le), ?_⟩
    intro P hP
    exact (he ▸ (mem_slicePrimes.1 hP).2 : (P : ℝ) ∈ (∅ : Set ℝ)).elim

/-- The slope slice on the literal closed terminal `[1.1 R, 1.8 R]`. -/
noncomputable abbrev terminalSlice (a : ℤ) (b : ℕ) (R Q : ℝ) (m : ℤ) : Set ℝ :=
  slice ((11/10 : ℝ) * R) ((9/5 : ℝ) * R) (zLo a b R Q) (zHi a b R Q) m

noncomputable abbrev terminalBag (a : ℤ) (b : ℕ) (R Q : ℝ) (m : ℤ) : Finset ℕ :=
  slicePrimes ((11/10 : ℝ) * R) ((9/5 : ℝ) * R) (zLo a b R Q) (zHi a b R Q) m

theorem intersects_of_terminal_nonempty (hR : 0 ≤ R) (hs : (terminalSlice a b R Q m).Nonempty) :
    Intersects a b R Q m := by
  obtain ⟨y, ⟨hy₁, hy₂⟩, hy⟩ := hs
  exact ⟨y, ⟨by linarith only [hy₁, hR], by linarith only [hy₂, hR]⟩, hy⟩

/-- Intersecting any candidate cofactor family with the explicit finite envelope
preserves its entire terminal area, including at closed endpoints. -/
theorem sum_length_inter_envelope (hR : 1 ≤ R) (hQ : 2 ≤ Q)
    (hK : (b : ℝ) + |(a : ℝ)| / R ≤ Q ^ J) (M : Finset ℤ) :
    (∑ m ∈ M ∩ envelope (Q ^ (J + 1)), volume.real (terminalSlice a b R Q m)) =
      ∑ m ∈ M, volume.real (terminalSlice a b R Q m) := by
  apply Finset.sum_subset Finset.inter_subset_left
  intro m hm hn
  have he : terminalSlice a b R Q m = ∅ := not_nonempty_iff_eq_empty.mp fun hs ↦
    hn (Finset.mem_inter.mpr ⟨hm, ((finite_envelope hR hQ hK).1 m
      (intersects_of_terminal_nonempty (zero_le_one.trans hR) hs)).2⟩)
  simp [he]

/-- The conclusions are definitionally the `Slope` and `InWindow` of GraphPair1. -/
theorem terminalBag_spec {P : ℕ} (hbR : (b : ℝ) < R)
    (hP : P ∈ terminalBag a b R Q m) :
    (P.Prime ∧ b < P ∧ R ≤ (P : ℝ) ∧ (P : ℝ) ≤ 2 * R) ∧
      (m : ℝ) * P ∈ Ioc (zLo a b R Q) (zHi a b R Q) := by
  have hR := (Nat.cast_nonneg b).trans hbR.le
  obtain ⟨hp, ⟨hl, hu⟩, hw⟩ := mem_slicePrimes.mp hP
  have hRP : R ≤ (P : ℝ) := by linarith only [hl, hR]
  exact ⟨⟨hp, Nat.cast_lt.mp (hbR.trans_le hRP), hRP, by linarith only [hu, hR]⟩, hw⟩

/-- A raw length on the dyad converts to the actual SW integral, even at zero width. -/
theorem liIntegral_ge (hR : 2 ≤ R) (hRu : R ≤ u) (huv : u ≤ v) (hvR : v ≤ 2 * R) :
    (v - u) / (2 * Real.log R) ≤ ∫ y in u..v, 1 / Real.log y := by
  have hlog (x : ℝ) (hx : x ∈ Icc u v) : 1 < x := by linarith only [hR, hRu, hx.1]
  have hi : IntervalIntegrable (fun y ↦ 1 / Real.log y) volume u v := by
    apply ContinuousOn.intervalIntegrable_of_Icc huv
    apply continuousOn_const.div
    · exact Real.continuousOn_log.mono fun y hy ↦ (zero_lt_one.trans (hlog y hy)).ne'
    · exact fun y hy ↦ (Real.log_pos (hlog y hy)).ne'
  have h := intervalIntegral.integral_mono_on (f := fun _ ↦ 1 / (2 * Real.log R)) huv
    intervalIntegrable_const hi (by
      intro x hx
      apply one_div_le_one_div_of_le (Real.log_pos (hlog x hx))
      calc
        _ ≤ Real.log (2 * R) := Real.log_le_log (zero_lt_one.trans (hlog x hx)) (hx.2.trans hvR)
        _ ≤ _ := by rw [Real.log_mul (by norm_num) (by linarith : R ≠ 0)]
                    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hR])
  simpa only [intervalIntegral.integral_const, smul_eq_mul, ← mul_div_assoc, mul_one] using h

/-- Simultaneous ordered endpoints for an arbitrary finite family of nonzero signed
cofactors. The row-width sum is exactly the area sum (by the pointwise equality);
the `1/log` main totals at least that area divided by `2 log R`. -/
theorem terminal_windows (a : ℤ) (b : ℕ) (Q : ℝ) (hR : 2 ≤ R) (M : Finset ℤ)
    (hM : ∀ m ∈ M, m ≠ 0) : ∃ u v : ℤ → ℝ,
    (∀ m ∈ M, (11/10 : ℝ) * R ≤ u m ∧ u m ≤ v m ∧ v m ≤ (9/5 : ℝ) * R ∧
      v m - u m = volume.real (terminalSlice a b R Q m) ∧
      PrimeRange (terminalBag a b R Q m) (u m) (v m)) ∧
    (∑ m ∈ M, volume.real (terminalSlice a b R Q m)) / (2 * Real.log R) ≤
      ∑ m ∈ M, ∫ y in u m..v m, 1 / Real.log y := by
  classical
  have row (m : ℤ) : ∃ u v : ℝ, m ∈ M →
      (11/10 : ℝ) * R ≤ u ∧ u ≤ v ∧ v ≤ (9/5 : ℝ) * R ∧
      v - u = volume.real (terminalSlice a b R Q m) ∧ PrimeRange (terminalBag a b R Q m) u v := by
    by_cases hm : m ∈ M
    · obtain ⟨u, v, hw⟩ := full_prime_window (s := zLo a b R Q) (t := zHi a b R Q)
        (show (11/10 : ℝ) * R ≤ (9/5 : ℝ) * R by linarith) (hM m hm)
      exact ⟨u, v, fun _ ↦ hw⟩
    · exact ⟨0, 0, fun h ↦ (hm h).elim⟩
  choose u v hw using row
  refine ⟨u, v, hw, ?_⟩
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro m hm
  obtain ⟨hl, huv, hr, he, _⟩ := hw m hm
  rw [← he]
  exact liIntegral_ge hR (by linarith only [hR, hl]) huv (by linarith only [hR, hr])

/-! ## SW modulus heights -/

/-- Height of the *product* modulus, with no coprimality assumption. -/
theorem modulus_le_rpow {K : ℝ} {h : ℕ} (hR : 0 ≤ R) (hQ : 0 < Q)
    (hg : (b : ℝ) + |(a : ℝ)| / R ≤ Q ^ J) (hh : (h : ℝ) ≤ Q ^ K) :
    ((b * h : ℕ) : ℝ) ≤ Q ^ ((J : ℝ) + K) := by
  have hb : (b : ℝ) ≤ Q ^ J := (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hR)).trans hg
  rw [Nat.cast_mul, Real.rpow_add hQ, Real.rpow_natCast]
  exact mul_le_mul hb hh (Nat.cast_nonneg _) (pow_nonneg hQ.le _)

/-- Generic relative level: `J` is the graph exponent, `K` the additional modulus
exponent. This is pointwise, with no floor loss, for `R ≥ 1`. -/
theorem modulus_le_logPow {A K : ℝ} {h : ℕ} (hK : 0 ≤ K) (hR : 1 ≤ R) (hQ : 0 < Q)
    (hQA : Q ≤ (Real.log R) ^ A) (hg : (b : ℝ) + |(a : ℝ)| / R ≤ Q ^ J)
    (hh : (h : ℝ) ≤ Q ^ K) : ((b * h : ℕ) : ℝ) ≤ (Real.log R) ^ (A * (J + K)) := by
  rw [Real.rpow_mul (Real.log_nonneg hR)]
  exact (modulus_le_rpow (zero_le_one.trans hR) hQ hg hh).trans
    (Real.rpow_le_rpow hQ.le hQA (add_nonneg (Nat.cast_nonneg _) hK))

/-- The exact mixed-sieve level is a *natural* power of a *natural* floor. -/
theorem level_le_rpow {D h : ℕ} (hQ : 0 ≤ Q) (hh : h ≤ ⌊Q ^ (2/5 : ℝ)⌋₊ ^ D) :
    (h : ℝ) ≤ Q ^ ((2/5 : ℝ) * D) := by
  rw [Real.rpow_mul_natCast hQ]
  have hd := (Nat.cast_le (α := ℝ)).2 hh
  rw [Nat.cast_pow] at hd
  exact hd.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hQ _)) _)

/-- First fix `A`, the graph exponent `J` and the sieve exponent `D`. A single
radius cutoff then works for every `Q,a,b,h`, including `b=1` and fixed `Q=2`.
The displayed SW exponent is positive for `0≤A`, even if either level is trivial. -/
theorem eventually_cylinder_height (A : ℝ) (hA : 0 ≤ A) (J D : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ {Q : ℝ} {a : ℤ} {b : ℕ},
      2 ≤ Q → Q ≤ (Real.log R) ^ A → (b : ℝ) + |(a : ℝ)| / R ≤ Q ^ J →
      (b : ℝ) < R ∧ 0 < 1 + A * (J + (2/5 : ℝ) * D) ∧
      ∀ h : ℕ, h ≤ ⌊Q ^ (2/5 : ℝ)⌋₊ ^ D →
        ((b * h : ℕ) : ℝ) ≤ (Real.log R) ^ (1 + A * (J + (2/5 : ℝ) * D)) := by
  have hbnd := (isLittleO_log_rpow_rpow_atTop (A * J) (s := 1) one_pos).bound
    (show (0 : ℝ) < 1/2 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, hbnd] with R hR hL hsmall Q a b hQ hQA hg
  have hQ₀ : 0 < Q := by linarith
  have hs : (Real.log R) ^ (A * J) < R := by
    simp only [Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hR) _),
      abs_of_nonneg (zero_le_one.trans hR)] at hsmall
    linarith only [hsmall, hR]
  constructor
  · have h := modulus_le_logPow (h := 1) (K := 0) le_rfl hR hQ₀ hQA hg (by simp)
    exact (by simpa only [Nat.mul_one, add_zero] using h : (b : ℝ) ≤ _).trans_lt hs
  · refine ⟨by positivity, ?_⟩
    intro h hh
    exact (modulus_le_logPow (by positivity) hR hQ₀ hQA hg (level_le_rpow hQ₀.le hh)).trans
      (Real.rpow_le_rpow_of_exponent_le hL (by linarith))

/-- Original height scale: if `Q ≤ (log H)^A` and `H^η ≤ R`, the *same*
positive exponent `1+A*(J+2D/5)` works. The extra log absorbs `η^(-A*(J+2D/5))`;
only the threshold, not the exponent, depends on `η>0`. For the upper dyad
`(log H)^(2A)` use `2A` in place of `A`. -/
theorem eventually_cylinder_height_on_powers {η A : ℝ} (hη : 0 < η) (hA : 0 ≤ A) (J D : ℕ) :
    ∀ᶠ H : ℝ in atTop, ∀ R : ℝ, H ^ η ≤ R → ∀ {Q : ℝ} {a : ℤ} {b h : ℕ},
      2 ≤ Q → Q ≤ (Real.log H) ^ A → (b : ℝ) + |(a : ℝ)| / R ≤ Q ^ J →
      h ≤ ⌊Q ^ (2/5 : ℝ)⌋₊ ^ D → ((b * h : ℕ) : ℝ) ≤
        (Real.log R) ^ (1 + A * (J + (2/5 : ℝ) * D)) := by
  let d : ℝ := J + (2/5 : ℝ) * D
  let B := A * d
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hB : 0 ≤ B := mul_nonneg hA hd
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (η⁻¹ ^ B) / η)] with H hH hL R hHR
  intro Q a b h hQ hQA hg hh
  have hQ₀ : 0 < Q := by linarith only [hQ]
  have hH₀ := zero_lt_one.trans_le hH
  have hR₀ := (Real.rpow_pos_of_pos hH₀ η).trans_le hHR
  have hl : Real.log H * η ≤ Real.log R := by
    simpa only [Real.log_rpow hH₀, mul_comm η] using
      Real.log_le_log (Real.rpow_pos_of_pos hH₀ η) hHR
  have hL' := ((div_le_iff₀ hη).1 hL).trans hl
  have hRlog : 0 < Real.log R := zero_lt_one.trans_le ((le_max_left ..).trans hL')
  have hs : Real.log H ≤ η⁻¹ * Real.log R := by
    simpa only [div_eq_inv_mul] using (le_div_iff₀ hη).2 hl
  have hmod := modulus_le_rpow hR₀.le hQ₀ hg (level_le_rpow hQ₀.le hh)
  calc
    _ ≤ Q ^ d := hmod
    _ ≤ ((Real.log H) ^ A) ^ d := Real.rpow_le_rpow hQ₀.le hQA hd
    _ = (Real.log H) ^ B := (Real.rpow_mul (Real.log_nonneg hH) ..).symm
    _ ≤ (η⁻¹ * Real.log R) ^ B := Real.rpow_le_rpow (Real.log_nonneg hH) hs hB
    _ = η⁻¹ ^ B * (Real.log R) ^ B := Real.mul_rpow (inv_nonneg.mpr hη.le) hRlog.le
    _ ≤ Real.log R * (Real.log R) ^ B := mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans hL') (Real.rpow_nonneg hRlog.le B)
    _ = _ := by rw [Real.rpow_add hRlog, Real.rpow_one]

end Erdos970.GraphRange1
