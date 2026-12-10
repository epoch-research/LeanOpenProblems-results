import Submission.BandBound
import Submission.Normalization
import Submission.Extremal

/-!
# A polynomial bound for pairwise-sum prime support

The gap lemma bounds the number of elements below the power threshold of the
maximum. The remaining logarithms are partitioned into `8 * |S|^3 + 1` equal
width bins. Each bin satisfies the narrow-band estimate.
-/

namespace SumSupport

private lemma band_of_bucket_eq {s L x y : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hy : 0 ≤ y) (hheight : L ≤ s * x)
    (heq : ⌊(8 * s ^ 3) * x / L⌋₊ = ⌊(8 * s ^ 3) * y / L⌋₊) :
    (1 - 1 / (8 * s ^ 2)) * x ≤ y := by
  have hx := Nat.lt_floor_add_one ((8 * s ^ 3) * x / L)
  have hyf := Nat.floor_le (show 0 ≤ (8 * s ^ 3) * y / L by positivity)
  rw [heq] at hx
  have hrat : (8 * s ^ 3) * x / L < (8 * s ^ 3) * y / L + 1 :=
    hx.trans_le (by linarith only [hyf])
  have hm := (div_lt_iff₀ hL).mp hrat
  have hcancel : ((8 * s ^ 3) * y / L) * L = (8 * s ^ 3) * y :=
    div_mul_cancel₀ _ hL.ne'
  have hgap : 8 * s ^ 2 * (x - y) ≤ x := by
    apply (mul_le_mul_iff_right₀ hs).mp
    nlinarith only [hm, hcancel, hheight]
  have hd : 0 < 8 * s ^ 2 := by positivity
  have hdiv : x - y ≤ x / (8 * s ^ 2) :=
    (le_div_iff₀ hd).mpr (by nlinarith only [hgap])
  have hid : (1 - 1 / (8 * s ^ 2)) * x = x - x / (8 * s ^ 2) := by ring
  rw [hid]
  linarith

/-- At most `|S|` elements lie below the power threshold of the maximum. -/
private lemma low_card_le (A S : Finset ℕ) (H : ℕ)
    (hpos : Positive A) (hS : PrimeSet S) (hsup : SumSupported A S)
    (hH : H ∈ A) (hs : 1 ≤ S.card) :
    (A.filter (fun a => a ^ S.card < H)).card ≤ S.card := by
  classical
  let B := A.filter (fun a => a ^ S.card < H)
  by_contra h
  have hcard : S.card < B.card := Nat.lt_of_not_ge h
  have hB : B.Nonempty := Finset.card_pos.mp (by omega)
  let X := B.max' hB
  have hXA : X ∈ A := (Finset.mem_filter.mp (B.max'_mem hB)).1
  have hXpow : X ^ S.card < H := (Finset.mem_filter.mp (B.max'_mem hB)).2
  have hnot : H ∉ B := by
    intro hb
    have := (Finset.mem_filter.mp hb).2
    have hpow : H ≤ H ^ S.card := Nat.le_pow (by omega)
    omega
  obtain ⟨a, ha, hbound⟩ := exists_sum_le_gcd_mul_pow B S 1 X H hS
    (hpos.mono (Finset.filter_subset _ _)) hcard (by decide)
    (fun _ _ => one_dvd _) (fun a ha => B.le_max' a ha) (hpos H hH) (by
      intro a ha
      exact hsup H hH a (Finset.mem_filter.mp ha).1 (by
        intro heq
        exact hnot (heq ▸ ha)))
  simp only [Nat.gcd_one_right, Nat.div_one, one_mul] at hbound
  omega

/-- A polynomial estimate for positive primitive sets, before simplifying its
numerical expression. -/
theorem primitive_card_bound (A S : Finset ℕ)
    (hpos : Positive A) (hS : PrimeSet S) (hsup : SumSupported A S)
    (hprim : Primitive A) (hs : 2 ≤ S.card) :
    A.card ≤ S.card + 128 * S.card ^ 5 * (8 * S.card ^ 3 + 1) := by
  classical
  by_cases hA : A.Nonempty
  · let H := A.max' hA
    have hHA : H ∈ A := A.max'_mem hA
    have hHpos : 0 < H := hpos H hHA
    have hmax : ∀ a ∈ A, a ≤ H := fun a ha => A.le_max' a ha
    by_cases hHone : H ≤ 1
    · have hcard : A.card ≤ 1 := Finset.card_le_one.mpr (by
        intro a ha b hb
        have := hpos a ha
        have := hpos b hb
        have := hmax a ha
        have := hmax b hb
        omega)
      omega
    have hHgt : 1 < H := by omega
    let L := Real.log (H : ℝ)
    have hL : 0 < L := Real.log_pos (by exact_mod_cast hHgt)
    let D := A.filter (fun a => H ≤ a ^ S.card)
    have hDA : D ⊆ A := Finset.filter_subset _ _
    have hheight : ∀ a ∈ D, L ≤ (S.card : ℝ) * Real.log (a : ℝ) := by
      intro a ha
      have hh : (H : ℝ) ≤ (a : ℝ) ^ S.card := by
        exact_mod_cast (Finset.mem_filter.mp ha).2
      have ht := Real.log_le_log (by exact_mod_cast hHpos) hh
      simpa only [Real.log_pow] using ht
    let N : ℕ := 8 * S.card ^ 3
    let bucket : ℕ → ℕ := fun a => ⌊(N : ℝ) * Real.log (a : ℝ) / L⌋₊
    have hspos : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    have hmaps : ∀ a ∈ D, bucket a ∈ Finset.range (N + 1) := by
      intro a ha
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.floor_le_of_le
      apply (div_le_iff₀ hL).mpr
      have hl : Real.log (a : ℝ) ≤ L :=
        Real.log_le_log (by exact_mod_cast hpos a (hDA ha)) (by exact_mod_cast hmax a (hDA ha))
      exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N)
    have hfiber : ∀ j ∈ Finset.range (N + 1),
        (D.filter (fun a => bucket a = j)).card ≤ 128 * S.card ^ 5 := by
      intro j _hj
      let C := D.filter (fun a => bucket a = j)
      by_cases hC : C.Nonempty
      · let X := C.max' hC
        have hXC : X ∈ C := C.max'_mem hC
        have hCD : C ⊆ D := Finset.filter_subset _ _
        have hCA : C ⊆ A := hCD.trans hDA
        apply card_band_le A C S X hpos hS hsup hprim hCA hs
          (fun a ha => C.le_max' a ha)
        intro a ha
        have heq : bucket X = bucket a := by
          rw [(Finset.mem_filter.mp hXC).2, (Finset.mem_filter.mp ha).2]
        have hf : ⌊(8 * (S.card : ℝ) ^ 3) * Real.log (X : ℝ) / L⌋₊ =
            ⌊(8 * (S.card : ℝ) ^ 3) * Real.log (a : ℝ) / L⌋₊ := by
          simpa only [bucket, N, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using heq
        exact band_of_bucket_eq hspos hL (Real.log_natCast_nonneg a)
          (hheight X (hCD hXC)) hf
      · have hCE : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
        change C.card ≤ _
        simp only [hCE, Finset.card_empty, Nat.zero_le]
    have hhigh : D.card ≤ 128 * S.card ^ 5 * (N + 1) := by
      simpa only [Finset.card_range] using
        Finset.card_le_mul_card_image_of_maps_to hmaps (128 * S.card ^ 5) hfiber
    have hlow := low_card_le A S H hpos hS hsup hHA (by omega)
    have hpart : (A.filter (fun a => a ^ S.card < H)).card + D.card = A.card := by
      simpa only [D, not_lt] using
        A.card_filter_add_card_filter_not (fun a => a ^ S.card < H)
    dsimp [N] at hhigh
    omega
  · have : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    simp only [this, Finset.card_empty, Nat.zero_le]

private lemma primitive_bound_simplify (s : ℕ) (hs : 1 ≤ s) :
    s + 128 * s ^ 5 * (8 * s ^ 3 + 1) ≤ 2048 * s ^ 8 := by
  have h18 : s ≤ s ^ 8 := by
    simpa only [pow_one] using pow_le_pow_right' hs (by decide : 1 ≤ 8)
  have h58 : s ^ 5 ≤ s ^ 8 := pow_le_pow_right' hs (by decide : 5 ≤ 8)
  have heq : s + 128 * s ^ 5 * (8 * s ^ 3 + 1) = s + 1024 * s ^ 8 + 128 * s ^ 5 := by
    ring
  rw [heq]
  omega

/-- A uniform polynomial bound for every positive supported-sum set. -/
theorem card_positive_le (A S : Finset ℕ)
    (hpos : Positive A) (hS : PrimeSet S) (hsup : SumSupported A S) :
    A.card ≤ 2048 * (S.card + 1) ^ 8 := by
  by_cases hs : 2 ≤ S.card
  · by_cases hA : A.Nonempty
    · obtain ⟨B, hBpos, hBprim, hBsup, hBcard⟩ :=
        exists_primitive_normalization A S hpos hsup hA
      calc
        A.card = B.card := hBcard.symm
        _ ≤ S.card + 128 * S.card ^ 5 * (8 * S.card ^ 3 + 1) :=
          primitive_card_bound B S hBpos hS hBsup hBprim hs
        _ ≤ 2048 * S.card ^ 8 := primitive_bound_simplify S.card (by omega)
        _ ≤ 2048 * (S.card + 1) ^ 8 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
    · have : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      simp only [this, Finset.card_empty, Nat.zero_le]
  · have hbinary : A.card ≤ 2 ^ S.card :=
      PrimeSignBound.card_le_two_pow_card A S hpos hsup
    have hsmall : S.card ≤ 1 := by omega
    have hp : 2 ^ S.card ≤ 2 := by
      simpa only [pow_one] using pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) hsmall
    have hbase : 1 ≤ (S.card + 1) ^ 8 := Nat.one_le_pow 8 _ (by omega)
    omega

/-- The polynomial bound for arbitrary natural-number sets, including zero,
with the exact prime support used in the conjecture. -/
theorem card_le_polynomial_value (A : Finset ℕ) :
    A.card ≤ 4096 * (Erdos126Support.value A + 1) ^ 8 := by
  let S := (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors
  have hS : PrimeSet S := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hpos : Positive (A.erase 0) := by
    intro a ha
    exact Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
  have hsup : SumSupported (A.erase 0) S := by
    intro a ha b hb hab p hp hdiv
    exact (Erdos126Support.mem_sumProd_primeFactors A p).mpr
      ⟨hp, a, (Finset.mem_erase.mp ha).2, b, (Finset.mem_erase.mp hb).2, hab, hdiv⟩
  have hbound : (A.erase 0).card ≤ 2048 * (Erdos126Support.value A + 1) ^ 8 :=
    card_positive_le (A.erase 0) S hpos hS hsup
  have hcard := Finset.pred_card_le_card_erase (s := A) (a := 0)
  have hbase : 1 ≤ (Erdos126Support.value A + 1) ^ 8 := Nat.one_le_pow 8 _ (by omega)
  omega

end SumSupport
