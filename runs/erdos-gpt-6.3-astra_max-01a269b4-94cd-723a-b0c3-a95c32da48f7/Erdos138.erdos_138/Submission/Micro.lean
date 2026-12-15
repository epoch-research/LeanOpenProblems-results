import Submission.Labels
import Submission.Approx

/-!
# A small cover of the paths with a short near period

Winding by `B!` removes the rational part of each step. The remaining motion is
slow enough that a single polynomial for each output coordinate suffices along
the whole path. We pair rounded polynomial coefficients with an exact grid path.
-/

namespace E138
open Finset Filter

namespace Micro
noncomputable section

variable {D M L k q b r : ℕ}

def time (M L s : ℕ) : ℝ := phase L * s / M

lemma time_bounds (hM : 0 < M) (hL : 0 < L) (h : phase L * k ≤ M) (s : Fin k) :
    |time M L s.val| ≤ 1 ∧ (M : ℝ) * |time M L s.val| ≤ phase L * k := by
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hpos : 0 < phase L := zero_lt_one.trans_le (phase_one hL)
  have hs : phase L * s.val ≤ phase L * k :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast s.isLt.le) hpos.le
  unfold time
  rw [abs_of_nonneg (by positivity), mul_div_cancel₀ _ hM'.ne']
  exact ⟨(div_le_one hM').mpr (hs.trans h), hs⟩

/-- Subtract `z i / q` from each step and scale the remaining velocity by `M`.
Since `q ∣ L`, the subtracted motion contributes only full turns at integer times. -/
lemma periodic_line (hM : 0 < M) (hq : 0 < q) (hdiv : q ∣ L) {y : Fin D → ℝ}
    (hy : nearPeriod M q y) (d x : Fin D → ℝ) :
    ∃ v : Fin D → ℝ, (∀ i, |v i| ≤ 1) ∧ ∀ s : ℕ,
      torusMap d (fun i => phase L * (x i + s * y i)) =
        torusMap d (fun i => phase L * x i + time M L s * v i) := by
  choose z hz using hy
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  refine ⟨fun i => ((q : ℝ) * y i - z i) * M / q, ?_, ?_⟩
  · intro i
    rw [abs_div, abs_of_pos hq', abs_mul, abs_of_pos hM', div_le_one hq']
    exact (hz i).trans (by exact_mod_cast Nat.succ_le_of_lt hq)
  intro s
  obtain ⟨m, rfl⟩ := hdiv
  apply torusMap_periodic
  intro i
  refine ⟨(m : ℤ) * s * z i, ?_⟩
  unfold time phase
  push_cast
  field_simp
  ring

/-- At scale `b^4` each coefficient needs only an integer in this interval. -/
abbrev Digit (b : ℕ) := ↥(Icc (-((b^5 : ℕ) : ℤ)) ((b^5 : ℕ) : ℤ))

abbrev Code (b r : ℕ) := Fin 3 → Fin r → Digit b

lemma card_digit (hb : 3 ≤ b) : Fintype.card (Digit b) ≤ b^6 := by
  unfold Digit
  rw [Fintype.card_coe, Int.card_Icc]
  have h : 0 < b^5 := by positivity
  calc
    _ = 2 * b^5 + 1 := by omega
    _ ≤ b^5 * 3 := by omega
    _ ≤ b^6 := by rw [pow_succ b 5]; exact Nat.mul_le_mul_left _ hb

lemma card_code (hb : 3 ≤ b) (r : ℕ) : Fintype.card (Code b r) ≤ b^(6*r*3) := by
  unfold Code
  rw [Fintype.card_pi_const, Fintype.card_pi_const, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (card_digit hb) r) 3

lemma exists_digit {a : ℝ} (ha : |a| ≤ b) :
    ∃ z : Digit b, |(b : ℝ)^4 * a - z.val| ≤ 1 := by
  have h : |(b : ℝ)^4 * a| ≤ (((b^5 : ℕ) : ℤ) : ℝ) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (b : ℝ)^4 by positivity)]
    push_cast
    rw [pow_succ (b : ℝ) 4]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have hmem : ⌊(b : ℝ)^4 * a⌋ ∈ Icc (-((b^5 : ℕ) : ℤ)) ((b^5 : ℕ) : ℤ) := by
    refine mem_Icc.mpr ⟨Int.le_floor.mpr ?_, (Int.floor_mono hhi).trans_eq (Int.floor_intCast _)⟩
    rwa [Int.cast_neg]
  refine ⟨⟨_, hmem⟩, ?_⟩
  rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

/-- Integer coefficients are at scale `b^4`; the labels are at scale `b^3`. -/
def decode (z : Fin r → Digit b) (t : ℝ) : ℤ :=
  ⌊(∑ i, ((z i).val : ℝ) * t ^ i.val) / b⌋

lemma floor_close {u v : ℝ} (h : |u - v| ≤ 1) : |⌊u⌋ - ⌊v⌋| ≤ (2 : ℤ) := by
  rw [abs_le] at h ⊢
  have h₁ := Int.floor_mono (show u ≤ v + 1 by linarith)
  have h₂ := Int.floor_mono (show v ≤ u + 1 by linarith)
  rw [Int.floor_add_one] at h₁ h₂
  omega

/-- On `|t| ≤ 1`, rounding each of the `r` coefficients costs at most `r`
in total, in the units of the rounded polynomial. -/
lemma rounding_error {t : ℝ} (ht : |t| ≤ 1) {a : Fin r → ℝ} {z : Fin r → Digit b}
    (hz : ∀ i, |(b : ℝ)^4 * a i - (z i).val| ≤ 1) :
    |(b : ℝ)^4 * (∑ i, a i * t ^ i.val) - ∑ i, ((z i).val : ℝ) * t ^ i.val| ≤ r := by
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i : Fin r, (1 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_assoc, ← sub_mul, abs_mul, abs_pow]
      exact mul_le_one₀ (hz i) (by positivity) (pow_le_one₀ (abs_nonneg _) ht)
    _ = (r : ℝ) := by simp

/-- Combine the scaled remainder and the rounding error before taking floors. -/
lemma decode_close {u t A C : ℝ} {a : Fin r → ℝ} {z : Fin r → Digit b}
    (hb : 0 < b) (hpow : (b : ℝ)^4 = (M : ℝ)^r) (hC : 0 ≤ C)
    (ht : |t| ≤ 1) (ht' : (M : ℝ) * |t| ≤ A) (he : C * A^r + r ≤ b)
    (ha : |u - ∑ i, a i * t ^ i.val| ≤ C * |t|^r)
    (hz : ∀ i, |(b : ℝ)^4 * a i - (z i).val| ≤ 1) :
    |⌊(b : ℝ)^3 * u⌋ - decode z t| ≤ 2 := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  let v := ∑ i, ((z i).val : ℝ) * t ^ i.val
  change |⌊(b : ℝ)^3 * u⌋ - ⌊v / b⌋| ≤ 2
  apply floor_close
  rw [show (b : ℝ)^3 * u - v / b = ((b : ℝ)^4 * u - v) / b by field_simp,
    abs_div, abs_of_pos hb', div_le_one hb']
  refine (abs_sub_le _ ((b : ℝ)^4 * ∑ i, a i * t ^ i.val) v).trans ?_
  refine (add_le_add ?_ (rounding_error ht hz)).trans he
  rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ (b : ℝ)^4 by positivity)]
  calc
    _ ≤ (b : ℝ)^4 * (C * |t|^r) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = C * ((M : ℝ) * |t|)^r := by rw [hpow, mul_pow, mul_left_comm]
    _ ≤ C * A^r := by gcongr

/-- A fixed power of the path length, with arbitrary fixed constants, is
absorbed by `2^n`. This applies both to the error and to the grid path count. -/
lemma eventually_bound (K r : ℕ) (a c : ℝ) :
    ∀ᶠ n : ℕ in atTop, a * ((K*n : ℕ) : ℝ)^r + c ≤ ((2^n : ℕ) : ℝ) := by
  have h (s : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt s (show (1 : ℝ) < 2 by norm_num)
  have ht := ((h r).const_mul (a * (K : ℝ)^r)).add ((h 0).const_mul c)
  simp only [mul_zero, add_zero, pow_zero, ← mul_div_assoc, mul_one, ← add_div] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
  push_cast
  rw [mul_pow, ← mul_assoc]
  exact ((div_lt_one (by positivity)).mp hn).le

lemma eventually_grid (K r : ℕ) : ∀ᶠ n : ℕ in atTop, (K*n+1)^r ≤ 2^n := by
  filter_upwards [eventually_bound (K+1) r 1 0, eventually_ge_atTop 1] with n h hn
  rw [one_mul, add_zero] at h
  have hkn : K*n+1 ≤ (K+1)*n := by rw [add_mul, one_mul]; omega
  refine (Nat.pow_le_pow_left hkn r).trans ?_
  exact_mod_cast h

lemma card_total {p : ℕ} (hM : 0 < M) (hb : 3 ≤ M^p) (hg : (k+1)^(80*(D+1)) ≤ M)
    {A : Finset (Fin k → Fin D → ℤ)} (hA : #A ≤ (k+1)^(80*(D+1)) * M^(2*D)) :
    #A * Fintype.card (Code (M^p) (4*p)) ≤ M^(3*(D+1)+100*p^2) := by
  calc
    _ ≤ M * M^(2*D) * (M^p)^(6*(4*p)*3) :=
      Nat.mul_le_mul (hA.trans (Nat.mul_le_mul_right _ hg)) (card_code hb _)
    _ = M^(2*D+1+72*p^2) := by
      rw [mul_comm M, ← pow_succ, ← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_right hM (by omega)

end
end Micro

open Micro

/-- For all sufficiently large grid scales, one finite family covers every
path whose step has a near period of length at most `B`. -/
theorem micro_cover {D K p B : ℕ} (hK : 0 < K) (hp : 0 < p) (hB : 0 < B)
    (d : Fin D → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ codes : Finset (Fin (K*n) → Label D),
      #codes ≤ 2^(n*(3*(D+1)+100*p^2)) ∧ ∀ x y : Fin D → ℝ,
      (∃ q : ℕ, 0 < q ∧ q ≤ B ∧ nearPeriod (2^n) q y) →
      ∃ u ∈ codes, ∀ i,
        Close 2 (labels (2^n) ((2^n)^p) B.factorial (K*n) d x y i) (u i) := by
  classical
  let L := B.factorial
  let r := 4*p
  have hL : 0 < L := hB.trans_le (Nat.self_le_factorial B)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨C, hC, happrox⟩ := torusMap_approx d r hr
  filter_upwards [eventually_grid K (80*(D+1)), eventually_bound K 0 C 0,
    eventually_bound K 1 (phase L) 0, eventually_bound K r (C * phase L ^ r) r,
    eventually_ge_atTop 2] with n hg hc ht he hn
  let M : ℕ := 2^n
  let b := M^p
  let k := K*n
  have hM : 0 < M := by unfold M; positivity
  have hk : 0 < k := Nat.mul_pos hK (by omega)
  have hMb : M ≤ b := Nat.le_self_pow hp.ne' M
  have hb : 3 ≤ b := calc
    3 ≤ (2 : ℕ)^2 := by norm_num
    _ ≤ M := Nat.pow_le_pow_right (by norm_num) hn
    _ ≤ b := hMb
  have hMb' : (M : ℝ) ≤ b := by exact_mod_cast hMb
  have hcoeff : C ≤ b := by
    rw [pow_zero, mul_one, add_zero] at hc
    exact hc.trans hMb'
  have htime : phase L * k ≤ M := by simpa only [pow_one, add_zero] using ht
  have herr : C * (phase L * k)^r + r ≤ b := by
    rw [mul_pow, ← mul_assoc]
    exact he.trans hMb'
  have hpow : (b : ℝ)^4 = (M : ℝ)^r := by
    unfold b r
    rw [Nat.cast_pow, ← pow_mul, Nat.mul_comm p 4]
  obtain ⟨A, hA, hcover⟩ := gridPath_bound D M k hM hk
  let unpack (c : (Fin k → Fin D → ℤ) × Code b r) (s : Fin k) : Label D :=
    (c.1 s, fun j => decode (c.2 j) (time M L s.val))
  refine ⟨(A ×ˢ univ).image unpack, ?_, ?_⟩
  · apply card_image_le.trans
    rw [card_product, card_univ, pow_mul 2 n]
    exact card_total hM hb hg hA
  rintro x y ⟨q, hq, hqB, hy⟩
  obtain ⟨v, hv, hline⟩ := periodic_line hM hq (Nat.dvd_factorial hq hqB) hy d x
  obtain ⟨a, ha, ha'⟩ := happrox (fun i => phase L * x i) v hv
  choose z hz using fun j i => exists_digit ((ha j i).trans hcoeff)
  refine ⟨unpack (gridPath M k x y, z), mem_image.mpr ⟨(gridPath M k x y, z),
    mem_product.mpr ⟨hcover x y, mem_univ _⟩, rfl⟩, fun s => ⟨rfl, fun j => ?_⟩⟩
  change |⌊(b : ℝ)^3 * torusMap d (fun i => phase L * (x i + s.val * y i)) j⌋ -
    decode (z j) (time M L s.val)| ≤ 2
  rw [hline]
  obtain ⟨ht₁, ht₂⟩ := time_bounds hM hL htime s
  exact decode_close (by omega : 0 < b) hpow (zero_le_one.trans hC) ht₁ ht₂ herr
    (ha' _ ht₁ j) (hz j)

end E138
