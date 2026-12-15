import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Field.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous divisor counts for Beatty pairs

On the scale `N = q²` of a rational approximation `a/q`, we estimate the
number of `n < N` with `d ∣ n` and `e ∣ ⌊αn⌋`. We do not require either
of the divisors to be coprime to the numerator or denominator, or to each
other. The basic observation is that the *centred sum of floors* over a
full rational block has a period at most `de/q` by Bézout's identity.
-/

noncomputable section
namespace Erdos972
open Finset

/-- The real-valued indicator of divisibility. -/
def hit (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

lemma hit_nonneg (d n : ℕ) : 0 ≤ hit d n := by
  unfold hit
  split <;> norm_num

private lemma hit_floor {e : ℕ} (he : 0 < e) {x : ℝ} (hx : 0 ≤ x) :
    hit e ⌊x⌋₊ = (⌊x / e⌋ : ℝ) - ⌊(x - 1) / e⌋ := by
  rw [Int.floor_div_natCast, Int.floor_div_natCast, Int.floor_sub_one,
    ← Int.natCast_floor_eq_floor hx]
  suffices ∀ n : ℕ, hit e n = ((n : ℤ) / (e : ℤ) : ℤ) -
      ((((n : ℤ) - 1) / e : ℤ) : ℝ) from this _
  intro n
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  have hs : (n : ℤ) - 1 = (↑(n % e) - 1 : ℤ) + ↑(n / e) * ↑e := by
    have : (↑(n % e) : ℤ) + ↑(n / e) * ↑e = n := by exact_mod_cast Nat.mod_add_div' n e
    linarith
  rw [hs, Int.add_mul_ediv_right _ _ he'.ne', ← Int.natCast_ediv]
  unfold hit
  split
  next hd =>
    rw [Nat.mod_eq_zero_of_dvd hd]
    simp [Int.neg_one_ediv, Int.sign_eq_one_of_pos he']
  next hd =>
    have hp := Nat.mod_lt n he
    have hn := mt Nat.dvd_of_mod_eq_zero hd
    rw [Int.ediv_eq_zero_of_lt (show (0 : ℤ) ≤ ↑(n % e) - 1 by omega) (by omega)]
    simp

private def stairs (β : ℝ) (d e q : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (e * q), (⌊(x + β * d * k) / e⌋ : ℝ)

private lemma stairs_mono (β : ℝ) (d e q : ℕ) : Monotone (stairs β d e q) := by
  intro x y hxy
  exact sum_le_sum fun k _ => Int.cast_le.mpr <| Int.floor_mono <|
    div_le_div_of_nonneg_right (by gcongr) (by positivity)

private lemma stairs_period {a : ℤ} {d e q : ℕ} (he : 0 < e) (hq : 0 < q)
    (ha : IsCoprime a (q : ℤ)) :
    Function.Periodic (fun x => stairs (a / (q : ℝ)) d e q x - q * x)
      ((d : ℝ) * e / q) := by
  have hq' : (0 : ℝ) < q := by positivity
  have he' : (0 : ℝ) < e := by positivity
  let β := (a : ℝ) / q
  let F := fun x => stairs β d e q x - q * x
  have heP : Function.Periodic F (e : ℝ) := by
    intro x
    suffices stairs β d e q (x + e) = stairs β d e q x + ↑(e * q) by
      simp only [F]
      rw [this]
      push_cast
      ring
    simp only [stairs]
    rw [show (↑(e*q) : ℝ) = ∑ _k ∈ range (e*q), (1 : ℝ) by simp]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [show (x + e + β * d * k) / e = (x + β * d * k) / e + 1 by field_simp; ring,
      Int.floor_add_one]
    push_cast
    rfl
  have hbP : Function.Periodic F (β * d) := by
    intro x
    let f := fun k : ℕ => (⌊(x + β * d * k) / e⌋ : ℝ)
    have h : stairs β d e q (x + β * d) - stairs β d e q x = f (e*q) - f 0 := by
      rw [← sum_range_sub]
      simp only [stairs, f, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [show x + β * d + β * d * k = x + β * d * (↑(k + 1 : ℕ)) by push_cast; ring]
    have h' : f (e*q) - f 0 = q * (β * d) := by
      simp only [f, Nat.cast_zero, mul_zero, add_zero]
      rw [show (x + β * d * ↑(e*q)) / e = x / e + ↑(a * d : ℤ) by
        dsimp [β]; push_cast; field_simp, Int.floor_add_intCast]
      dsimp [β]
      push_cast
      field_simp
      ring
    simp only [F]
    linarith only [h.trans h']
  obtain ⟨u,v,hu⟩ := ha
  have hui : (u : ℝ) * a + (v : ℝ) * q = 1 := by exact_mod_cast hu
  have hp := (hbP.int_mul (u * e)).add_period (heP.int_mul (v * d))
  have hid : (d : ℝ) * e / q = (↑(u * e : ℤ) : ℝ) * (β * d) + ↑(v * d : ℤ) * e := by
    dsimp [β]
    push_cast
    rw [show (d : ℝ) * e / q = (u * (a : ℝ) + v * q) * (d * e / q) by rw [hui, one_mul]]
    field_simp
  rwa [hid]

private lemma centred_stairs {a : ℤ} {d e q : ℕ} (hd : 0 < d) (he : 0 < e)
    (hq : 0 < q) (ha : IsCoprime a (q : ℤ)) (x y : ℝ) :
    |(stairs (a / (q : ℝ)) d e q x - q * x) -
      (stairs (a / (q : ℝ)) d e q y - q * y)| ≤ d * (e : ℝ) := by
  let h := (d : ℝ) * e / q
  have hh : 0 < h := by dsimp [h]; positivity
  have hqh : q * h = d * (e : ℝ) := by dsimp [h]; field_simp
  have hp := stairs_period (d := d) he hq ha
  obtain ⟨t, ⟨ht₁, ht₂⟩, ht⟩ := hp.exists_mem_Ico hh x y
  rw [ht, abs_sub_le_iff]
  have hm := stairs_mono (a / (q : ℝ)) d e q
  have hu := hp y
  have hqy := mul_le_mul_of_nonneg_left ht₁ (Nat.cast_nonneg (α := ℝ) q)
  have hqt := mul_le_mul_of_nonneg_left ht₂.le (Nat.cast_nonneg (α := ℝ) q)
  dsimp only [h] at *
  constructor <;> linarith only [hm ht₁, hm ht₂.le, hu, hqy, hqt, hqh]

private lemma stairs_close {a : ℤ} {d e q : ℕ} (he : 0 < e)
    (hq : 0 < q) (ha : IsCoprime a (q : ℤ)) {α : ℝ}
    (hα : |α - a / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) (x : ℝ) :
    |stairs α d e q x - stairs (a / (q : ℝ)) d e q x| ≤ d * (e : ℝ) := by
  let β := (a : ℝ) / q
  let h := (d : ℝ) * e / q
  have hqh : q * h = d * (e : ℝ) := by dsimp [h]; field_simp
  have hp := stairs_period (d := d) he hq ha
  have hc : ∀ k ∈ range (e*q),
      x - h + β * d * ↑k ≤ x + α * d * k ∧ x + α * d * k ≤ x + h + β * d * k := by
    intro k hk
    have hk' : (k : ℝ) ≤ e * (q : ℝ) := by exact_mod_cast (mem_range.mp hk).le
    have hu : |(α - β) * ↑d * ↑k| ≤ h := by
      rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      calc
        _ ≤ 1 / (q : ℝ) ^ 2 * d * (e * (q : ℝ)) := by
          dsimp [β]
          gcongr
        _ = h := by dsimp [h]; field_simp
    rw [abs_le] at hu
    constructor <;> linarith only [hu.1, hu.2]
  have hlo : stairs β d e q (x - h) ≤ stairs α d e q x :=
    sum_le_sum fun k hk => Int.cast_le.mpr <| Int.floor_mono <|
      div_le_div_of_nonneg_right (hc k hk).1 (by positivity)
  have hhi : stairs α d e q x ≤ stairs β d e q (x + h) :=
    sum_le_sum fun k hk => Int.cast_le.mpr <| Int.floor_mono <|
      div_le_div_of_nonneg_right (hc k hk).2 (by positivity)
  change |stairs α d e q x - stairs β d e q x| ≤ d * (e : ℝ)
  have hp' : Function.Periodic (fun z => stairs β d e q z - q * z) h := hp
  rw [abs_sub_le_iff]
  constructor <;> linarith only [hlo, hhi, hp' x, hp'.sub_eq x, hqh]

private lemma multiples_block {a : ℤ} {d e q : ℕ} (hd : 0 < d) (he : 0 < e)
    (hq : 0 < q) (ha : IsCoprime a (q : ℤ)) {α : ℝ} (h0 : 0 ≤ α)
    (hα : |α - a / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) {x : ℝ} (hx : 0 ≤ x) :
    |(∑ k ∈ range (e * q), hit e ⌊x + α * d * k⌋₊) - q| ≤ 3 * (d : ℝ) * e := by
  have hs : (∑ k ∈ range (e * q), hit e ⌊x + α * d * k⌋₊) =
      stairs α d e q x - stairs α d e q (x - 1) := by
    rw [stairs, stairs, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [hit_floor he (by positivity), show x + α * d * k - 1 = x - 1 + α * d * k by ring]
  rw [hs]
  have h₁ := abs_le.mp (centred_stairs hd he hq ha x (x - 1))
  have h₂ := abs_le.mp (stairs_close (d := d) he hq ha hα x)
  have h₃ := abs_le.mp (stairs_close (d := d) he hq ha hα (x - 1))
  rw [abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

/-- Joint divisibility count on the first `N` Beatty pairs. -/
def pairSum (α : ℝ) (d e N : ℕ) : ℝ :=
  ∑ n ∈ range N, hit d n * hit e ⌊α * n⌋₊

private lemma pairSum_mono (α : ℝ) (d e : ℕ) : Monotone (pairSum α d e) := by
  intro n m h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun _ _ _ => mul_nonneg (hit_nonneg ..) (hit_nonneg ..))

private lemma pairSum_add (α : ℝ) {d : ℕ} (hd : 0 < d) (e l : ℕ) {n : ℕ} (hn : d ∣ n) :
    pairSum α d e (n + d*l) = pairSum α d e n +
      ∑ k ∈ range l, hit e ⌊α * n + α * d * k⌋₊ := by
  simp only [pairSum, sum_range_add, add_right_inj]
  symm
  refine sum_bij_ne_zero (fun k _ _ => d * k) ?_ ?_ ?_ ?_
  · intro k hk _
    exact mem_range.mpr <| Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hd
  · intro i _ _ j _ _ hij
    exact Nat.eq_of_mul_eq_mul_left hd hij
  · intro b hb hv
    have hb' : d ∣ n + b := by
      by_contra hh
      simp [hit, hh] at hv
    obtain ⟨k, rfl⟩ := (Nat.dvd_add_iff_right hn).mpr hb'
    refine ⟨k, mem_range.mpr (lt_of_mul_lt_mul_left (mem_range.mp hb) (by omega)), ?_, rfl⟩
    push_cast at hv
    rw [mul_add, ← mul_assoc] at hv
    exact right_ne_zero_of_mul hv
  · intro k _ _
    have hh := dvd_add hn (dvd_mul_right d k)
    rw [show hit d (n + d * k) = 1 from if_pos hh, one_mul]
    push_cast
    rw [mul_add, ← mul_assoc]

private lemma full_blocks {a : ℤ} {d e q : ℕ} (hd : 0 < d) (he : 0 < e)
    (hq : 0 < q) (ha : IsCoprime a (q : ℤ)) {α : ℝ} (h0 : 0 ≤ α)
    (hα : |α - a / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) (k : ℕ) :
    |pairSum α d e (k * (d * (e * q))) - (k : ℝ) * q| ≤ (k : ℝ) * (3 * d * e) := by
  induction k with
  | zero => simp [pairSum]
  | succ k ih =>
    have hdv : d ∣ k * (d * (e*q)) := dvd_mul_of_dvd_right (dvd_mul_right ..) _
    rw [Nat.succ_mul, pairSum_add α hd e (e*q) hdv]
    let x := α * ↑(k * (d * (e*q)))
    have hh := abs_le.mp (multiples_block hd he hq ha h0 hα (x := x) (by dsimp [x]; positivity))
    rw [abs_le] at ih ⊢
    rw [Nat.cast_succ]
    dsimp [x] at hh
    constructor <;> linarith only [ih.1, ih.2, hh.1, hh.2]

/-- A uniform estimate with no restrictions on the moduli. In particular
it gives an error `O(q)` for `d * e ≤ q`, on intervals of length `q²`. -/
theorem pairSum_bound {a : ℤ} {d e q : ℕ} (hd : 0 < d) (he : 0 < e)
    (hq : 0 < q) (ha : IsCoprime a (q : ℤ)) {α : ℝ} (h0 : 0 ≤ α)
    (hα : |α - a / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    |pairSum α d e (q^2) - (q : ℝ)^2 / (d * (e : ℝ))| ≤ 4 * (q : ℝ) + 3 * d * e := by
  let k := q / (d * e)
  have h₁ : k * (d * e) ≤ q := Nat.div_mul_le_self ..
  have h₂ : q ≤ (k+1) * (d * e) := by
    rw [Nat.mul_comm]
    exact (Nat.lt_mul_div_succ _ (by positivity : 0 < d * e)).le
  have h₃ : k * (d * (e * q)) ≤ q^2 := by
    simpa [Nat.mul_assoc, sq] using Nat.mul_le_mul_right q h₁
  have h₄ : q^2 ≤ (k+1) * (d * (e * q)) := by
    simpa [Nat.mul_assoc, sq] using Nat.mul_le_mul_right q h₂
  have hd' : (0 : ℝ) < d * (e : ℝ) := by positivity
  have h₅ : (k : ℝ) * q ≤ (q : ℝ)^2 / (d * (e : ℝ)) := by
    rw [le_div_iff₀ hd', mul_right_comm]
    rw [← Nat.mul_assoc d e q, ← Nat.mul_assoc k (d*e) q] at h₃
    exact_mod_cast h₃
  have h₆ : (q : ℝ)^2 / (d * (e : ℝ)) ≤ (↑(k+1) : ℝ) * q := by
    rw [div_le_iff₀ hd', mul_right_comm]
    rw [← Nat.mul_assoc d e q, ← Nat.mul_assoc _ (d*e) q] at h₄
    exact_mod_cast h₄
  have h₇ : (k : ℝ) * (d * (e : ℝ)) ≤ q := by exact_mod_cast h₁
  have h₈ := (abs_le.mp (full_blocks hd he hq ha h0 hα k)).1
  have h₉ := (abs_le.mp (full_blocks hd he hq ha h0 hα (k+1))).2
  rw [Nat.cast_add, Nat.cast_one] at h₆ h₉
  rw [abs_sub_le_iff]
  constructor
  · linarith only [pairSum_mono α d e h₄, h₅, h₉, h₇]
  · linarith only [pairSum_mono α d e h₃, h₆, h₈, h₇, hd']

/-- Good approximations to a positive irrational with unbounded denominators. -/
theorem exists_approx_above {α : ℝ} (hα : 1 < α) (hirr : Irrational α) (b : ℕ) :
    ∃ q : ℕ, b < q ∧ ∃ a : ℤ, IsCoprime a (q : ℤ) ∧
      |α - a / (q : ℝ)| ≤ 1 / (q : ℝ)^2 := by
  let S := Set.Iic b ×ˢ Set.Icc (0 : ℤ) ⌊(α + 1) * b⌋
  have hS : S.Finite := (Set.finite_Iic b).prod (Set.finite_Icc ..)
  let f := fun x : ℕ × ℤ => (x.2 : ℚ) / x.1
  obtain ⟨r, h, ho⟩ := (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hirr
    ).exists_notMem_finite (hS.image f)
  change |α - (r : ℝ)| < 1 / (r.den : ℝ)^2 at h
  rw [Rat.cast_def] at h
  refine ⟨r.den, ?_, r.num, r.isCoprime_num_den, h.le⟩
  by_contra! hb
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  have hd1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have h' : |α - r.num / (r.den : ℝ)| < 1 :=
    h.trans_le <| (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  obtain ⟨hl,hu⟩ := abs_lt.mp h'
  have hn : (0 : ℝ) ≤ r.num / (r.den : ℝ) := by linarith
  have hx : (r.num : ℝ) / r.den ≤ α + 1 := by linarith
  refine ho ⟨(r.den, r.num), ⟨hb, ?_, ?_⟩, Rat.num_div_den _⟩
  · have hr := (le_div_iff₀ hd).mp hn
    simpa using hr
  · rw [Int.le_floor]
    exact ((div_le_iff₀ hd).mp hx).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (by linarith))

/-- Arbitrarily large scales with joint distribution for all divisor tests. -/
theorem exists_distributed {α : ℝ} (hα : 1 < α) (hirr : Irrational α) (b : ℕ) :
    ∃ q : ℕ, b < q ∧ ∀ d e : ℕ, 0 < d → 0 < e →
      |pairSum α d e (q^2) - (q : ℝ)^2 / (d * (e : ℝ))| ≤ 4 * (q : ℝ) + 3 * d * e := by
  obtain ⟨q, hq, a, ha, he⟩ := exists_approx_above hα hirr b
  exact ⟨q, hq, fun _ _ hd he' => pairSum_bound hd he' (by omega) ha (by linarith) he⟩

end Erdos972
