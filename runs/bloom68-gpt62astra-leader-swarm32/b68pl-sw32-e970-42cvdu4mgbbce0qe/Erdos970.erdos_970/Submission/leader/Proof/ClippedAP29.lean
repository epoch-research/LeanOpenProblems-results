import Mathlib
import Submission.Proof.CellSheet4

/-! Exact arithmetic consumer of signed unit-AP estimates for a clipped rational host. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.ClippedAP29
open Finset

/-- Sums on all clipped subintervals of `[lo,hi]`, with a length coefficient `d` and
an absolute boundary error `e`. `d` typically already includes `1/P`. -/
def APControl (a : ℤ → ℝ) (lo hi P : ℤ) (d e : ℝ) : Prop :=
  ∀ i j b : ℤ, lo ≤ i → i ≤ j → j ≤ hi → IsCoprime b P →
    |∑ m ∈ (Icc i j).filter (fun m ↦ m ≡ b [ZMOD P]), a m| ≤ d * ((j - i : ℤ) : ℝ) + e

/-- The allowed m's for one fixed cofactor and a nonzero signed multiplier. -/
noncomputable def slice (lo hi P A b span C : ℤ) : Finset ℤ :=
  (Icc lo hi).filter (fun m ↦ C * m ≡ b [ZMOD P] ∧ 0 < A + C * m ∧ A + C * m ≤ span)

private lemma slice_mem {m lo hi P A b span C : ℤ} :
    m ∈ slice lo hi P A b span C ↔
    (lo ≤ m ∧ m ≤ hi) ∧ C * m ≡ b [ZMOD P] ∧ 0 < A + C * m ∧ A + C * m ≤ span := by
  simp only [slice, mem_filter, mem_Icc]

private lemma coprime_congr {x b P : ℤ} (hm : x ≡ b [ZMOD P]) (hb : IsCoprime b P) :
    IsCoprime x P := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp hm
  subst b
  exact hb.of_add_mul_left_left

/-- A nonempty slice is exactly its extreme-point interval in a single *unit* class.
Its diameter times `|C|` is bounded independently of `A`. -/
theorem slice_shape {lo hi P A b span C : ℤ} (hb : IsCoprime b P)
    (hne : (slice lo hi P A b span C).Nonempty) :
    ∃ i j : ℤ, lo ≤ i ∧ i ≤ j ∧ j ≤ hi ∧ IsCoprime i P ∧ |C| * (j-i) ≤ span ∧
      slice lo hi P A b span C = (Icc i j).filter (fun m ↦ m ≡ i [ZMOD P]) := by
  let t := slice lo hi P A b span C
  let i := t.min' hne
  let j := t.max' hne
  have him : i ∈ t := t.min'_mem _
  have hjm : j ∈ t := t.max'_mem _
  obtain ⟨hiB, hiM, hiA, hiZ⟩ := slice_mem.mp him
  obtain ⟨hjB, _, hjA, hjZ⟩ := slice_mem.mp hjm
  have hij : i ≤ j := t.le_max' _ him
  have hunit := coprime_congr hiM hb
  refine ⟨i, j, hiB.1, hij, hjB.2, hunit.of_mul_left_right, ?_, ?_⟩
  · rcases le_or_gt 0 C with hC | hC
    · rw [abs_of_nonneg hC, mul_sub]; omega
    · rw [abs_of_neg hC, neg_mul, mul_sub]; omega
  ext m
  simp only [mem_filter, mem_Icc]
  constructor
  · intro hm
    have hM := (slice_mem.mp hm).2.1.trans hiM.symm
    refine ⟨⟨t.min'_le m hm, t.le_max' m hm⟩, ?_⟩
    apply Int.modEq_iff_dvd.mpr
    exact hunit.of_mul_left_left.symm.dvd_of_dvd_mul_left (by simpa [mul_sub] using hM.dvd)
  · rintro ⟨⟨hi, hj⟩, hM⟩
    refine slice_mem.mpr ⟨⟨hiB.1.trans hi, hj.trans hjB.2⟩, (hM.mul_left C).trans hiM, ?_, ?_⟩
    · rcases le_or_gt 0 C with hc | hc
      · exact hiA.trans_le <| add_le_add_right (mul_le_mul_of_nonneg_left hi hc) _
      · exact hjA.trans_le <| add_le_add_right (mul_le_mul_of_nonpos_left hj hc.le) _
    · rcases le_or_gt 0 C with hc | hc
      · exact (add_le_add_right (mul_le_mul_of_nonneg_left hj hc) _).trans hjZ
      · exact (add_le_add_right (mul_le_mul_of_nonpos_left hi hc.le) _).trans hiZ

/-- Cancellation of one slice from signed AP control, paying *span* and not the host height. -/
theorem slice_bound {lo hi P A b span C : ℤ} {a : ℤ → ℝ} {d e : ℝ}
    (hAP : APControl a lo hi P d e) (hb : IsCoprime b P)
    (hs : 0 ≤ span) (hC : C ≠ 0) (hd : 0 ≤ d) (he : 0 ≤ e) :
    |∑ m ∈ slice lo hi P A b span C, a m| ≤ d * (span / |(C : ℝ)|) + e := by
  by_cases hne : (slice lo hi P A b span C).Nonempty
  · obtain ⟨i, j, hi₁, hij, hj₁, hiu, hdiam, hsl⟩ := slice_shape hb hne
    rw [hsl]
    apply (hAP i j i hi₁ hij hj₁ hiu).trans
    gcongr
    apply (le_div_iff₀ <| abs_pos.mpr <| Int.cast_ne_zero.mpr hC).mpr
    rw [mul_comm]
    exact_mod_cast hdiam
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [sum_empty, abs_zero]
    positivity

/-- Actual residue rows with the rational anchor deleted, and their signed multiplier set. -/
noncomputable def sites (Y v A D w c : ℤ) :=
  (Icc 1 Y).filter (fun t ↦ t ≡ c [ZMOD w] ∧ D ∣ v*t-A ∧ v*t ≠ A)

noncomputable def mults (Y v A D w c K : ℤ) :=
  ((Icc (-K) K).erase 0).filter (fun k ↦ D*k ≡ v*c-A [ZMOD v*w] ∧
    0 < A + D*k ∧ A + D*k ≤ v*Y)

private lemma sites_mem {Y v A D w c t : ℤ} : t ∈ sites Y v A D w c ↔
    (1 ≤ t ∧ t ≤ Y) ∧ t ≡ c [ZMOD w] ∧ D ∣ v*t-A ∧ v*t ≠ A := by
  simp only [sites, mem_filter, mem_Icc]

private lemma mults_mem {Y v A D w c K k : ℤ} : k ∈ mults Y v A D w c K ↔
    (k ≠ 0 ∧ (-K ≤ k ∧ k ≤ K)) ∧ D*k ≡ v*c-A [ZMOD v*w] ∧
    0 < A+D*k ∧ A+D*k ≤ v*Y := by simp only [mults, mem_filter, mem_erase, mem_Icc, ne_eq]

/-- Exact clipped representation, including both ramified denominator congruences and both
signs of the Archimedean multiplier. No coprimality assumption is needed for the bijection. -/
theorem sites_card {Y v A D w c K : ℤ} (hv : 0 < v) (hD : 0 < D)
    (hsize : v*Y + |A| ≤ D*K) :
    (sites Y v A D w c).card = (mults Y v A D w c K).card := by
  let κ (t : ℤ) := (v*t-A)/D
  let τ (k : ℤ) := (A+D*k)/v
  have fwd {t : ℤ} (ht : t ∈ sites Y v A D w c) :
      κ t ∈ mults Y v A D w c K ∧ A+D*κ t=v*t := by
    obtain ⟨⟨ht1, htY⟩, hm, hdiv, hneq⟩ := sites_mem.mp ht
    have ht0 : 0 < t := by omega
    have hx : D*κ t=v*t-A := Int.mul_ediv_cancel' hdiv
    have hY : v*t ≤ v*Y := mul_le_mul_of_nonneg_left htY hv.le
    have h0 : 0 < v*t := mul_pos hv ht0
    have hsub : D*κ t ≤ D*K := by linarith [neg_le_abs A]
    have hadd : D*(-K) ≤ D*κ t := by rw [mul_neg]; linarith [le_abs_self A]
    refine ⟨mults_mem.mpr ⟨⟨?_, le_of_mul_le_mul_left hadd hD, le_of_mul_le_mul_left hsub hD⟩, ?_, ?_, ?_⟩,
      by omega⟩
    · intro hk; simp [hk] at hx; omega
    · rw [hx]; exact hm.mul_left'.sub_right A
    · omega
    · omega
  have back {k : ℤ} (hk : k ∈ mults Y v A D w c K) :
      τ k ∈ sites Y v A D w c ∧ v*τ k=A+D*k := by
    obtain ⟨⟨hk0, _⟩, hm, h0, hY⟩ := mults_mem.mp hk
    have hm' : A+D*k ≡ v*c [ZMOD v*w] := by simpa using hm.add_left A
    obtain ⟨u, hu⟩ := Int.modEq_iff_add_fac.mp hm'
    have hdv : v ∣ A+D*k := ⟨c-w*u, by linear_combination -hu⟩
    have hx : v*τ k=A+D*k := Int.mul_ediv_cancel' hdv
    have hp : 0 < τ k := pos_of_mul_pos_right (hx.symm ▸ h0) hv.le
    refine ⟨sites_mem.mpr ⟨⟨by omega, le_of_mul_le_mul_left (hx.symm ▸ hY) hv⟩,
      Int.ModEq.mul_left_cancel' hv.ne' (hx.symm ▸ hm'), ⟨k, by omega⟩, ?_⟩, hx⟩
    intro heq
    exact (mul_ne_zero hD.ne' hk0) (by omega)
  apply Finset.card_bij' (fun t _ ↦ κ t) (fun k _ ↦ τ k) (fun _ h ↦ (fwd h).1) (fun _ h ↦ (back h).1)
  · intro t ht
    dsimp only [τ]
    rw [(fwd ht).2, Int.mul_ediv_cancel_left _ hv.ne']
  · intro k hk
    dsimp only [κ]
    rw [(back hk).2, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hD.ne']

/-- Both signs, with 0 explicitly removed even when the modulus is 1. -/
noncomputable def ks (K : ℕ) : Finset ℤ := (Icc (-(K:ℤ)) K).erase 0

private lemma ks_split (K : ℕ) : ks K =
    (Icc 1 K).image (fun n : ℕ ↦ (n : ℤ)) ∪ (Icc 1 K).image (fun n : ℕ ↦ -(n : ℤ)) := by
  ext k
  simp only [ks, mem_erase, mem_Icc, mem_union, mem_image]
  constructor
  · rintro ⟨hk0, hl, hr⟩
    rcases lt_or_gt_of_ne hk0 with h | h
    · right; exact ⟨(-k).toNat, ⟨by omega, by omega⟩, by omega⟩
    · left; exact ⟨k.toNat, ⟨by omega, by omega⟩, by omega⟩
  · rintro (⟨b, ⟨hb, hb'⟩, rfl⟩ | ⟨b, ⟨hb, hb'⟩, rfl⟩) <;> omega

private lemma ks_disj (K : ℕ) : Disjoint ((Icc 1 K).image (fun n : ℕ ↦ (n : ℤ)))
    ((Icc 1 K).image (fun n : ℕ ↦ -(n : ℤ))) := by
  refine disjoint_left.mpr ?_
  intro k hk hk'
  obtain ⟨a, ha, hk⟩ := mem_image.mp hk
  obtain ⟨b, hb, hk'⟩ := mem_image.mp hk'
  have := (mem_Icc.mp ha).1; omega

private lemma ks_card (K : ℕ) : (ks K).card = 2*K := by
  rw [ks_split, card_union_of_disjoint (ks_disj _), card_image_of_injective, card_image_of_injective]
  · simp [Nat.card_Icc, two_mul]
  · intro i j; simp
  · exact Nat.cast_injective

/-- Exact two-sided sum, used instead of counting each multiplier with the same width. -/
theorem ks_harmonic (K : ℕ) : ∑ k ∈ ks K, |(k:ℝ)|⁻¹ = 2*(harmonic K : ℝ) := by
  rw [ks_split, sum_union (ks_disj _), sum_image (fun i _ j _ h ↦ by exact_mod_cast h),
    sum_image (fun i _ j _ h ↦ by omega)]
  simp [harmonic_eq_sum_Icc, two_mul]

/-- Signed multiplier summation on one fixed second arm (`D = s*n`). The main error
contains `1+log(K)`, not `K`, and is independent of the numerator except for that logarithm. -/
theorem row_bound {lo hi v D A w c Y : ℤ} (K : ℕ) {a : ℤ → ℝ} {d e : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hlo : 0 < lo) (hY : 0 ≤ Y)
    (hsize : v*Y+|A| ≤ D*lo*(K:ℤ)) (hb : IsCoprime (v*c-A) (v*w))
    (hd : 0 ≤ d) (he : 0 ≤ e) (hAP : APControl a lo hi (v*w) d e) :
    |∑ m ∈ Icc lo hi, a m * ((sites Y v A (D*m) w c).card : ℝ)| ≤
      2 * (d * ((v:ℝ)*Y/D) * (1 + Real.log K) + (K:ℝ)*e) := by
  let test := fun m k : ℤ ↦ (D*k*m ≡ v*c-A [ZMOD v*w]) ∧ 0<A+D*k*m ∧ A+D*k*m ≤ v*Y
  have hc (m) (hm : m ∈ Icc lo hi) : (sites Y v A (D*m) w c).card = ((ks K).filter (test m)).card := by
    have hm' := (mem_Icc.mp hm).1
    have hz : D*lo ≤ D*m := mul_le_mul_of_nonneg_left hm' hD.le
    rw [sites_card hv (mul_pos hD (hlo.trans_le hm')) (hsize.trans (mul_le_mul_of_nonneg_right hz (Int.natCast_nonneg _)))]
    simp only [mults, ks, test, mul_right_comm D m]
  have hx : (∑ m ∈ Icc lo hi, a m * ((sites Y v A (D*m) w c).card : ℝ)) =
      ∑ k ∈ ks K, ∑ m ∈ slice lo hi (v*w) A (v*c-A) (v*Y) (D*k), a m := by
    calc _ = ∑ m ∈ Icc lo hi, ∑ k ∈ ks K, if test m k then a m else 0 := by
            refine sum_congr rfl fun m hm ↦ ?_
            rw [hc m hm, ← sum_filter]
            simp [mul_comm]
         _ = _ := by rw [sum_comm]; simp only [slice, sum_filter, test]
  rw [hx]
  have vY0 : 0 ≤ v*Y := mul_nonneg hv.le hY
  have h1 (k) (hk : k ∈ ks K) : |∑ m ∈ slice lo hi (v*w) A (v*c-A) (v*Y) (D*k), a m| ≤
        d*((v:ℝ)*Y/D)*|(k:ℝ)|⁻¹+e := by
    have hk0 := (mem_erase.mp hk).1
    apply (slice_bound hAP hb vY0 (mul_ne_zero hD.ne' hk0) hd he).trans_eq
    simp only [Int.cast_mul, abs_mul, abs_of_pos (show 0 < (D:ℝ) by exact_mod_cast hD),
      div_eq_mul_inv, mul_inv_rev]; ring
  calc _ ≤ ∑ k ∈ ks K, |∑ m ∈ slice lo hi (v*w) A (v*c-A) (v*Y) (D*k), a m| := abs_sum_le_sum_abs ..
       _ ≤ _ := sum_le_sum h1
       _ = 2 * (d * ((v:ℝ)*Y/D) * (harmonic K:ℝ) + (K:ℝ)*e) := by
          rw [sum_add_distrib, ← mul_sum, ks_harmonic, sum_const, nsmul_eq_mul, ks_card]; push_cast; ring
       _ ≤ _ := by gcongr; exact harmonic_le_one_add_log K

/-- Actual bilinear clipped sum in a frozen box. Setting `d=δ/(v*w)` makes the main
prefactor exactly `2δY/(w*s)`; only `e` pays for the number rather than harmonic mass of k's. -/
theorem box_bound (J : Finset ℤ) {lo hi v s A w c Y : ℤ} (K : ℕ) (b : ℤ → ℝ)
    {a : ℤ → ℝ} {d e : ℝ} (hv : 0 < v) (hs : 0 < s) (hlo : 0 < lo) (hY : 0 ≤ Y)
    (hn : ∀ n ∈ J, 0 < n) (hsize : ∀ n ∈ J, v*Y+|A| ≤ s*n*lo*(K:ℤ))
    (hb : IsCoprime (v*c-A) (v*w)) (hd : 0 ≤ d) (he : 0 ≤ e) (hAP : APControl a lo hi (v*w) d e) :
    |∑ n ∈ J, b n * ∑ m ∈ Icc lo hi, a m * ((sites Y v A (s*n*m) w c).card : ℝ)| ≤
      2*d*((v:ℝ)*Y/s)*(1+Real.log K)*(∑ n ∈ J, |b n|/(n:ℝ)) + 2*(K:ℝ)*e*∑ n ∈ J, |b n| := by
  let R := fun n ↦ ∑ m ∈ Icc lo hi, a m * ((sites Y v A (s*n*m) w c).card : ℝ)
  change |∑ n ∈ J, b n * R n| ≤ _
  calc _ ≤ ∑ n ∈ J, |b n * R n| := abs_sum_le_sum_abs ..
       _ ≤ ∑ n ∈ J, |b n| * (2 * (d*((v:ℝ)*Y/(s*n))*(1+Real.log K)+(K:ℝ)*e)) := by
         refine sum_le_sum fun n h ↦ ?_
         rw [abs_mul]
         gcongr
         simpa only [Int.cast_mul] using row_bound K hv (mul_pos hs (hn n h)) hlo hY (hsize n h) hb hd he hAP
       _ = _ := by
         rw [mul_sum, mul_sum, ← sum_add_distrib]
         apply sum_congr rfl; intro n hn'; simp only [div_eq_mul_inv, mul_inv_rev]; ring

end Erdos970.ClippedAP29
