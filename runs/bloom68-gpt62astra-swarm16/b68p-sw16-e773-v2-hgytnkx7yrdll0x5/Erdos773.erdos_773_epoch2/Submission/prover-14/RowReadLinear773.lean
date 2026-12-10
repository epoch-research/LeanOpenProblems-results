import Submission.RowReadBase773
import Submission.WeylSmall

/-! # Dense affine and mixed small-fractional-parts estimates on natural dyads -/

namespace Erdos773.RowRead

open Finset

/-- Apply the affine inverse with `δ = 1/B` and diameter `H = M`. The cast
from the natural hit set is injective, hence does not change its mass. -/
private theorem inverse_dyad {M : ℕ} {F : Finset ℕ} {B α β e : ℝ}
    (hB : 1 ≤ B) (hsize : 8 * B ≤ (M : ℝ)) (he : 0 ≤ e) (hw : 100 * B^2 * e ≤ 1)
    (hb : F ⊆ dyad M) (hc : (M : ℝ) ≤ B * F.card)
    (ha : ∀ m ∈ F, Close ((m : ℝ) * α - β) e) :
    Approx (4 * B) α (64 * B^2 * e / M) := by
  let s := F.image ((↑) : ℕ → ℤ)
  have hs : s.card = F.card := card_image_of_injective F Int.ofNat_injective
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hM0 : 0 < (M : ℝ) := (mul_pos (by norm_num : (0 : ℝ) < 8) hB0).trans_le hsize
  have hinside (x : ℤ) (hx : x ∈ s) : (M : ℝ) ≤ x ∧ (x : ℝ) ≤ 2 * M := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    exact_mod_cast mem_Icc.mp (hb hn)
  have hdiam (x : ℤ) (hx : x ∈ s) (y : ℤ) (hy : y ∈ s) : |(x : ℝ) - y| ≤ M := by
    have h := abs_sub_le_of_le_of_le (hinside x hx).1 (hinside x hx).2
      (hinside y hy).1 (hinside y hy).2
    linarith only [h]
  have hgood (x : ℤ) (hx : x ∈ s) : ∃ z : ℤ, |(x : ℝ) * α - β - z| ≤ e := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    simpa only [Int.cast_natCast, Close] using ha n hn
  have hwidth : e ≤ (1 / B)^2 / 100 := by
    rw [div_pow, one_pow, div_div, le_div_iff₀ (by positivity)]
    linarith only [hw]
  have hδM : 1 / B * (M : ℝ) = (M : ℝ) / B := by ring
  have hmass : 8 ≤ 1 / B * (M : ℝ) := by
    rw [hδM, le_div_iff₀ hB0]
    exact hsize
  have hdens : 1 / B * (M : ℝ) ≤ (s.card : ℝ) := by
    rw [hδM, hs, div_le_iff₀ hB0]
    simpa only [mul_comm] using hc
  obtain ⟨d, hd, hq, z, hz⟩ := Weyl.smallFractionalPartsInverse_finset s
    (one_div_pos.mpr hB0) ((div_le_one hB0).mpr hB) he hwidth hmass hdiam hdens hgood
  refine ⟨d, hd, ?_, z, ?_⟩
  · simpa only [div_div_eq_mul_div, div_one] using hq
  · calc
      _ ≤ 64 * e / ((1 / B)^2 * M) := hz
      _ = 64 * B^2 * e / M := by field_simp

/-- All polynomial losses below have degree at most eight in `K ≥ 1`. -/
private theorem budget {K j : ℕ} {c : ℝ} (hK : 0 < K) (hj : j ≤ 8)
    (hc : c ≤ (1024 : ℝ)^8) : c * (K : ℝ)^j ≤ cost K := by
  rw [cost, mul_pow]
  exact mul_le_mul hc (pow_le_pow_right₀ (Nat.one_le_cast.mpr hK) hj) (by positivity) (by norm_num)

/-- First inverse: keep the `16K` cap since these denominators will serve as colors. -/
private theorem affine_sharp {M K : ℕ} {F : Finset ℕ} {α β e : ℝ}
    (hK : 0 < K) (hM : cost K ≤ (M : ℝ)) (he : 0 ≤ e) (hw : cost K * e ≤ 1)
    (hb : F ⊆ dyad M) (hc : (M : ℝ) ≤ 4 * (K : ℝ) * F.card)
    (ha : ∀ m ∈ F, Close ((m : ℝ) * α - β) e) :
    Approx (16 * (K : ℝ)) α (1024 * (K : ℝ)^2 * e / M) := by
  have hk : 1 ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hsize : 8 * (4 * (K : ℝ)) ≤ M := calc
    _ = 32 * (K : ℝ)^1 := by ring
    _ ≤ cost K := budget hK (by decide) (by norm_num)
    _ ≤ _ := hM
  have hwidth : 100 * (4 * (K : ℝ))^2 * e ≤ 1 := calc
    _ = (1600 * (K : ℝ)^2) * e := by ring
    _ ≤ cost K * e := mul_le_mul_of_nonneg_right (budget hK (by decide) (by norm_num)) he
    _ ≤ _ := hw
  convert inverse_dyad (by linarith only [hk] : 1 ≤ 4 * (K : ℝ)) hsize he hwidth hb hc ha
    using 1 <;> ring

/-- An arbitrary intercept on one dense short-coordinate slice costs only one factor of `1/M`. -/
theorem affine_on_slice {M K : ℕ} {F : Finset ℕ} {α β e : ℝ}
    (hK : 0 < K) (hM : cost K ≤ (M : ℝ)) (he : 0 ≤ e) (hw : cost K * e ≤ 1)
    (hb : F ⊆ dyad M) (hc : (M : ℝ) ≤ 4 * (K : ℝ) * F.card)
    (ha : ∀ m ∈ F, Close ((m : ℝ) * α - β) e) :
    Approx (cost K) α (cost K * e / M) := by
  apply (affine_sharp hK hM he hw hb hc ha).mono
  · simpa only [pow_one] using budget (c := 16) (j := 1) hK (by decide) (by norm_num)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (budget hK (by decide) (by norm_num)) he) (Nat.cast_nonneg M)

/-- A positive integer color bounded by `D` has a fiber of size at least `#A / D`.
Use the real version of the finite pigeonhole principle: there is no rounding loss. -/
private theorem pick_color {A : Finset ℕ} {D : ℕ} (hD : 0 < D) (d : ℕ → ℕ)
    (hmap : ∀ m ∈ A, 0 < d m ∧ d m ≤ D) :
    ∃ q : ℕ, 0 < q ∧ q ≤ D ∧ (A.card : ℝ) ≤ (D : ℝ) * (A.filter fun m ↦ d m = q).card := by
  let colors := Icc 1 D
  have hcard : colors.card = D := by simp [colors, Nat.card_Icc]
  have maps (m : ℕ) (hm : m ∈ A) : d m ∈ colors := mem_Icc.mpr (hmap m hm)
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have load : colors.card • ((A.card : ℝ) / D) ≤ (A.card : ℝ) := by
    rw [hcard, nsmul_eq_mul, mul_div_cancel₀ _ hD'.ne']
  obtain ⟨q, hq, hf⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to maps
    (nonempty_Icc.mpr hD) load
  refine ⟨q, (mem_Icc.mp hq).1, (mem_Icc.mp hq).2, ?_⟩
  simpa only [mul_comm] using (div_le_iff₀ hD').mp hf

/-- Second inverse, on the fiber of one denominator color. The input radius
has already gained a factor of `1/M`; the output gains a second one. -/
private theorem inverse_color {M K : ℕ} {G : Finset ℕ} {α e : ℝ}
    (hK : 0 < K) (hM : cost K ≤ (M : ℝ)) (he : 0 ≤ e) (hw : cost K * e ≤ 1)
    (hb : G ⊆ dyad M) (hc : (M : ℝ) ≤ 64 * (K : ℝ)^2 * G.card)
    (ha : ∀ m ∈ G, Close ((m : ℝ) * α) (1024 * (K : ℝ)^2 * e / M)) :
    Approx (256 * (K : ℝ)^2) α (2^28 * (K : ℝ)^6 * e / (M : ℝ)^2) := by
  have hK2 : 1 ≤ (K : ℝ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr hK)
  have hB : 1 ≤ 64 * (K : ℝ)^2 := by linarith only [hK2]
  have hsize : 8 * (64 * (K : ℝ)^2) ≤ (M : ℝ) := calc
    _ = 512 * (K : ℝ)^2 := by ring
    _ ≤ cost K := budget hK (by decide) (by norm_num)
    _ ≤ _ := hM
  have hM1 : 1 ≤ (M : ℝ) := by linarith only [hsize, hB]
  have hwidth : 100 * (64 * (K : ℝ)^2)^2 * (1024 * (K : ℝ)^2 * e / M) ≤ 1 := calc
    _ ≤ 100 * (64 * (K : ℝ)^2)^2 * (1024 * (K : ℝ)^2 * e) :=
      mul_le_mul_of_nonneg_left (div_le_self (by positivity) hM1) (by positivity)
    _ = (419430400 * (K : ℝ)^6) * e := by ring
    _ ≤ cost K * e := mul_le_mul_of_nonneg_right (budget hK (by decide) (by norm_num)) he
    _ ≤ _ := hw
  convert inverse_dyad (α := α) (β := 0) hB hsize (by positivity) hwidth hb hc
    (by simpa only [sub_zero] using ha) using 1 <;> ring

/-- Dense fibers of mixed hits give a single approximant to the physical coefficient `θ`.
The two affine inverses are separated by a pigeonhole on the first denominators. -/
theorem mixed_on_slices {M K : ℕ} {A : Finset ℕ} {F : ℕ → Finset ℕ} {θ e : ℝ}
    (hK : 0 < K) (hM : cost K ≤ (M : ℝ)) (he : 0 ≤ e) (hw : cost K * e ≤ 1)
    (hA : A ⊆ dyad M) (ha : (M : ℝ) ≤ 4 * (K : ℝ) * A.card)
    (hF : ∀ m ∈ A, F m ⊆ dyad M) (hc : ∀ m ∈ A, (M : ℝ) ≤ 4 * (K : ℝ) * (F m).card)
    (hit : ∀ m ∈ A, ∀ n ∈ F m, Close (θ * (m : ℝ) * n) e) :
    Approx (cost K) θ (cost K * e / (M : ℝ)^2) := by
  classical
  have row (m : ℕ) (hm : m ∈ A) : Approx (16 * (K : ℝ)) (θ * m) (1024 * (K : ℝ)^2 * e / M) := by
    apply affine_sharp (β := 0) hK hM he hw (hF m hm) (hc m hm)
    intro n hn
    simpa only [sub_zero, mul_comm] using hit m hm n hn
  unfold Approx at row
  choose! d hpos hcap hclose using row
  have hmap (m : ℕ) (hm : m ∈ A) : 0 < d m ∧ d m ≤ 16 * K :=
    ⟨hpos m hm, by exact_mod_cast hcap m hm⟩
  obtain ⟨q, hq0, hqle, hfib⟩ := pick_color (by positivity) d hmap
  let G := A.filter fun m ↦ d m = q
  have hsub : G ⊆ dyad M := fun _ hm ↦ hA (mem_filter.mp hm).1
  have hcount : (A.card : ℝ) ≤ 16 * (K : ℝ) * G.card := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, G] using hfib
  have hmass : (M : ℝ) ≤ 64 * (K : ℝ)^2 * G.card := calc
    _ ≤ 4 * (K : ℝ) * A.card := ha
    _ ≤ 4 * (K : ℝ) * (16 * (K : ℝ) * G.card) := mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by ring
  have hgood (m : ℕ) (hm : m ∈ G) : Close ((m : ℝ) * ((q : ℝ) * θ)) (1024 * (K : ℝ)^2 * e / M) := by
    obtain ⟨hmA, hmQ⟩ := mem_filter.mp hm
    have hh := hclose m hmA
    rw [hmQ] at hh
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hh
  have hsecond := inverse_color hK hM he hw hsub hmass hgood
  apply (Approx.of_mul hq0 hsecond).mono
  · have hqr : (q : ℝ) ≤ 16 * (K : ℝ) := by exact_mod_cast hqle
    calc
      _ ≤ (16 * (K : ℝ)) * (256 * (K : ℝ)^2) := mul_le_mul_of_nonneg_right hqr (by positivity)
      _ = 4096 * (K : ℝ)^3 := by ring
      _ ≤ cost K := budget hK (by decide) (by norm_num)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (budget hK (by decide) (by norm_num)) he) (sq_nonneg _)

end Erdos773.RowRead
