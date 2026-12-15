import Submission.Base
import Submission.HighWMass

/-!
# Support and divisor bounds for the high sieve

A divisor `m` of the lcm of two indices can only be large if each index
is in the restricted part of the family. Moreover the quotient `i*j/m` is
too small to absorb even one of the required large prime factors.
-/

set_option autoImplicit false
noncomputable section
namespace E970.HighW
open Real Finset Filter

def indices (T y : ℝ) (a k : ℕ) : Finset ℕ :=
  family (√y*T^a) (√y/T^(a+4)) (T^(3*a+5)) k

variable {T y : ℝ} {a k : ℕ}

lemma one_mem (ht : 1 < T) (hx : 1 < √y/T^(a+4)) : 1 ∈ indices T y a k := by
  have hd : 1 ≤ √y * T^a := hx.le.trans <|
    (div_le_self (sqrt_nonneg y) (one_le_pow₀ ht.le)).trans
      (le_mul_of_one_le_right (sqrt_nonneg y) (one_le_pow₀ ht.le))
  exact mem_filter.mpr ⟨mem_seg.mpr ⟨one_pos, by simpa using hd⟩,
    squarefree_one, .inl (by simpa using hx)⟩

lemma prime_below {p : ℕ} (ht : 1 < T) (hy : 0 < y) (hp : √y*T^(a+1) ≤ p) :
    ∀ i ∈ indices T y a k, ∀ q ∈ i.primeFactors, q < p := by
  intro i hi q hq
  have ht0 : 0 < T := zero_lt_one.trans ht
  have hle : (q:ℝ) ≤ i := by exact_mod_cast Nat.le_of_mem_primeFactors hq
  apply Nat.cast_lt (α := ℝ) |>.mp
  calc
    _ ≤ √y * T^a := hle.trans (mem_seg.mp (mem_filter.mp hi).1).2
    _ < √y * T^a * T := lt_mul_of_one_lt_right (by positivity) ht
    _ = √y * T^(a+1) := by rw [pow_succ, mul_assoc]
    _ ≤ _ := hp

private lemma lcm_sf {i j : ℕ} (hi : Squarefree i) (hj : Squarefree j) :
    Squarefree (i.lcm j) := by
  have hne := Nat.lcm_ne_zero hi.ne_zero hj.ne_zero
  have h {d : ℕ} (hsf : Squarefree d) (hd : d ∣ i.lcm j) : d ∣ rad (i.lcm j) := by
    have hprod := prod_dvd_prod_of_subset _ _ (fun p ↦ p) (Nat.primeFactors_mono hd hne)
    rwa [Nat.prod_primeFactors_of_squarefree hsf] at hprod
  exact (rad_sf _).squarefree_of_dvd
    (Nat.lcm_dvd (h hi (Nat.dvd_lcm_left _ _)) (h hj (Nat.dvd_lcm_right _ _)))

/-- Dividing by a number at most `L` cannot lose a prime above `L`. -/
private lemma keep_factors {i j m d : ℕ} {L : ℝ} (he : i*j = m*d)
    (hm : 0 < m) (hd : 0 < d) (hdL : (d:ℝ) ≤ L) :
    i.primeFactors.filter (fun q : ℕ ↦ L < (q:ℝ)) ⊆
      m.primeFactors.filter (fun q : ℕ ↦ L < (q:ℝ)) := by
  intro q hq
  obtain ⟨hq, hL⟩ := mem_filter.mp hq
  obtain ⟨hprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hq
  refine mem_filter.mpr ⟨hprime.mem_primeFactors ?_ hm.ne', hL⟩
  have hmuld : q ∣ m*d := he ▸ dvd_mul_of_dvd_left hdvd j
  exact (hprime.dvd_mul.mp hmuld).resolve_right fun hqd ↦
    hL.not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd hd hqd)).trans hdL)

/-- The support information provided by `sieveCoeffs` suffices even though
it only places `m` among *divisors* of the lcm, not necessarily the lcm. -/
lemma support {m : ℕ} (ht : 1 < T) (hy : 0 < y)
    (hs : ∃ i ∈ indices T y a k, ∃ j ∈ indices T y a k, m ∣ i.lcm j) :
    m ∈ seg (y*T^(2*a)) ∧ (y ≤ (m:ℝ)*T^4 → m ∈ high T y a k) := by
  obtain ⟨i, hi, j, hj, hlcm⟩ := hs
  obtain ⟨hi, hsi, hgood⟩ := mem_filter.mp hi
  obtain ⟨hj, hsj, -⟩ := mem_filter.mp hj
  obtain ⟨hi0, hid⟩ := mem_seg.mp hi
  obtain ⟨hj0, hjd⟩ := mem_seg.mp hj
  have ht0 := zero_lt_one.trans ht
  have hmij := hlcm.trans (Nat.lcm_dvd_mul i j)
  have hij := Nat.mul_pos hi0 hj0
  have hm := Nat.pos_of_dvd_of_pos hmij hij
  have hle : (m:ℝ) ≤ (i:ℝ)*j := by exact_mod_cast Nat.le_of_dvd hij hmij
  have hprod : (i:ℝ)*j ≤ y*T^(2*a) := by
    calc
      _ ≤ (√y*T^a)*(√y*T^a) := mul_le_mul hid hjd (by positivity) (by positivity)
      _ = _ := by rw [← sq, mul_pow, sq_sqrt hy.le, ← pow_mul, Nat.mul_comm a 2]
  have hseg := mem_seg.mpr ⟨hm, hle.trans hprod⟩
  refine ⟨hseg, fun hlarge ↦ mem_filter.mpr ⟨hseg, (lcm_sf hsi hsj).squarefree_of_dvd hlcm,
    hlarge, ?_⟩⟩
  -- The endpoint case forces the prime condition just as in the interior.
  have hiX : √y / T^(a+4) ≤ (i:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ (sqrt_pos.mpr hy)
    calc
      _ = y := mul_self_sqrt hy.le
      _ ≤ (m:ℝ)*T^4 := hlarge
      _ ≤ (i:ℝ)*j*T^4 := mul_le_mul_of_nonneg_right hle (by positivity)
      _ ≤ (i:ℝ)*(√y*T^a)*T^4 := by gcongr
      _ = _ := by rw [pow_add]; ring
  obtain ⟨d, he⟩ := hmij
  have hd : 0 < d := (Nat.mul_pos_iff_of_pos_left hm).mp (he ▸ hij)
  have hdL : (d:ℝ) ≤ T^(3*a+5) := by
    refine le_trans ?_ (pow_le_pow_right₀ ht.le (show 2*a+4 ≤ 3*a+5 by omega))
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))
    calc
      (m:ℝ)*d = (i:ℝ)*j := by exact_mod_cast he.symm
      _ ≤ y*T^(2*a) := hprod
      _ ≤ (m:ℝ)*T^4*T^(2*a) := mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ = _ := by rw [pow_add]; ring
  exact (hgood.resolve_left hiX.not_gt).trans (card_le_card (keep_factors he hm hd hdL))

/-- Use `log_divs` on a fixed power of `T`, simultaneously for all `y`. -/
lemma divs_sq (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ T : ℝ in atTop, ∀ y : ℝ, y ≤ T^c →
    ∀ m ∈ seg (y*T^(2*a)), (m.divisors.card:ℝ)^2 ≤ T := by
  let r := c + 2*a
  have hr : r ≠ 0 := by dsimp [r]; omega
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  let ε := 1 / (2*(r:ℝ))
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_pow_atTop hr).eventually (log_divs ε (by dsimp [ε]; positivity))]
    with T ht hdiv y hy m hm
  have hmr : m ∈ seg (T^r) := by
    obtain ⟨h0, hm⟩ := mem_seg.mp hm
    refine mem_seg.mpr ⟨h0, hm.trans ?_⟩
    rw [show r = c + 2*a from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right hy (by positivity)
  calc
    _ ≤ ((T^r)^ε)^2 := pow_le_pow_left₀ (by positivity) (hdiv m hmr) _
    _ = T := by
      rw [← rpow_natCast_mul ht.le, ← rpow_mul_natCast ht.le, Nat.cast_ofNat,
        show (r:ℝ)*ε*2 = 1 by dsimp [ε]; field_simp, rpow_one]

end E970.HighW
