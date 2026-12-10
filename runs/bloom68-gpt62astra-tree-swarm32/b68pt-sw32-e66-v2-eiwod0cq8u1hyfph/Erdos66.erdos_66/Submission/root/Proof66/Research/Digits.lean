import FormalConjecturesUtil
/-! # Finite integer digit packing and exact promotion of small relations -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
namespace Erdos66.Digits

/-- Encode `D` signed integer coefficients using powers of a base `M`. -/
def pack (M : ℤ) (D : ℕ) (x : ℕ → ℤ) : ℤ := ∑ h ∈ range D, x h * M^h

theorem pack_succ (M : ℤ) (D : ℕ) (x : ℕ → ℤ) :
    pack M (D+1) x = x 0 + pack M D (fun h => x (h+1)) * M := by
  simp only [pack, sum_range_succ', pow_zero, mul_one, pow_succ, ← mul_assoc, ← sum_mul, add_comm]

theorem pack_zero_iff (M : ℤ) (D : ℕ) (x : ℕ → ℤ) (hM : 0 < M)
    (hb : ∀ h < D, |x h| < M) : pack M D x = 0 ↔ ∀ h < D, x h = 0 := by
  constructor
  · intro hz
    induction D generalizing x with
    | zero => simp
    | succ D ih =>
      rw [pack_succ] at hz
      have hd : M ∣ x 0 := ⟨-pack M D (fun h => x (h+1)), by linarith⟩
      have h0 : x 0 = 0 := abs_eq_zero.mp <|
        Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) (hb 0 (by omega)) ((dvd_abs _ _).mpr hd)
      have ht : pack M D (fun h => x (h+1)) = 0 := by
        rw [h0, zero_add, mul_eq_zero] at hz; exact hz.resolve_right hM.ne'
      intro h hh
      cases h with
      | zero => exact h0
      | succ h => exact ih (fun h => x (h+1)) (fun j hj => hb (j+1) (by omega)) ht h (by omega)
  · intro hz
    apply sum_eq_zero
    intro i hi
    rw [hz i (mem_range.mp hi), zero_mul]

theorem pack_sub (M : ℤ) (D : ℕ) (x y : ℕ → ℤ) :
    pack M D (fun h => x h - y h) = pack M D x - pack M D y := by
  simp [pack, sub_mul, sum_sub_distrib]

theorem pack_mul (M : ℤ) (D : ℕ) (c : ℤ) (x : ℕ → ℤ) :
    pack M D (fun h => c * x h) = c * pack M D x := by
  simp [pack, mul_assoc, Finset.mul_sum]

theorem pack_eq_iff (M : ℤ) (D : ℕ) (x y : ℕ → ℤ) (hM : 0 < M)
    (hb : ∀ h < D, |x h - y h| < M) : pack M D x = pack M D y ↔ ∀ h < D, x h = y h := by
  simpa only [pack_sub, sub_eq_zero] using pack_zero_iff M D (fun h => x h - y h) hM hb

/-- A scalar cross-multiplication equality between packed numbers promotes to each digit. -/
theorem pack_cross (M : ℤ) (D : ℕ) (a b : ℤ) (x y : ℕ → ℤ) (hM : 0 < M)
    (hb : ∀ h < D, |a*x h - b*y h| < M) (he : a*pack M D x = b*pack M D y) :
    ∀ h < D, a*x h = b*y h := by
  apply (pack_eq_iff M D _ _ hM hb).mp
  simpa only [pack_mul] using he

/-- Coordinatewise packing of a sequence of vectors. -/
def vpack {ι : Type*} (M : ℤ) (D : ℕ) (x : ℕ → ι → ℤ) : ι → ℤ := fun i => pack M D (fun h => x h i)

theorem mulVec_vpack {ι κ : Type*} [Fintype ι] (M : ℤ) (D : ℕ) (A : Matrix κ ι ℤ) (x : ℕ → ι → ℤ) :
    A.mulVec (vpack M D x) = vpack M D (fun h => A.mulVec (x h)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vpack, pack, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- A matrix relation between packed vectors holds digitwise when its coordinate defects are small. -/
theorem vpack_cross {ι κ : Type*} [Fintype ι] (M : ℤ) (D : ℕ) (A B : Matrix κ ι ℤ)
    (x y : ℕ → ι → ℤ) (hM : 0 < M) (hb : ∀ h < D, ∀ i, |A.mulVec (x h) i - B.mulVec (y h) i| < M)
    (he : A.mulVec (vpack M D x) = B.mulVec (vpack M D y)) : ∀ h < D, A.mulVec (x h) = B.mulVec (y h) := by
  rw [mulVec_vpack, mulVec_vpack] at he
  intro h hh
  ext i
  exact (pack_eq_iff M D _ _ hM (fun h hh => hb h hh i)).mp (congrFun he i) h hh

/-- If two coordinates are in the same bucket `[j*L,(j+1)*L)` and have equal parity,
their integer midpoint lies in that bucket and is within less than `L/2` of either endpoint. -/
theorem bucket_midpoint (a b L : ℤ) (hL : 0 < L) (hbucket : a/L = b/L) (hp : a%2=b%2) :
    2*((a+b)/2) = a+b ∧ (a+b)/2/L = a/L ∧ 2*|a-(a+b)/2| < L := by
  have he : 2*((a+b)/2) = a+b := by omega
  have lowA := Int.emod_nonneg a hL.ne'
  have lowB := Int.emod_nonneg b hL.ne'
  have upA := Int.emod_lt_of_pos a hL
  have upB := Int.emod_lt_of_pos b hL
  have ha := Int.emod_add_mul_ediv a L
  have hbb := Int.emod_add_mul_ediv b L
  rw [← hbucket] at hbb
  refine ⟨he, ?_, ?_⟩
  · apply le_antisymm
    · apply Int.le_of_lt_add_one
      apply Int.ediv_lt_of_lt_mul hL
      nlinarith
    · apply (Int.le_ediv_iff_mul_le hL).mpr
      nlinarith
  · rcases le_total (a - (a+b)/2) 0 with hh | hh
    · rw [abs_of_nonpos hh]; linarith
    · rw [abs_of_nonneg hh]; linarith

-- `radius k D` is the largest positive integer expressible in D balanced base-(2k+1) digits.
private def radius (k : ℤ) : ℕ → ℤ
  | 0 => 0
  | D+1 => (2*k+1)*radius k D + k

private theorem two_radius (k : ℤ) (D : ℕ) : 2*radius k D+1 = (2*k+1)^D := by
  induction D with
  | zero => simp [radius]
  | succ D ih => rw [pow_succ, ← ih, radius]; ring

private theorem exists_pack_of_radius (k : ℤ) (hk : 0 ≤ k) (D : ℕ) (x : ℤ) (hx : |x| ≤ radius k D) :
    ∃ d : ℕ → ℤ, pack (2*k+1) D d = x ∧ ∀ h < D, |d h| ≤ k := by
  induction D generalizing x with
  | zero =>
    have hz0 : x = 0 := by simpa [radius] using hx
    exact ⟨fun _ => 0, by simp [pack,hz0], by simp⟩
  | succ D ih =>
    let M := 2*k+1
    have hM : 0 < M := by dsimp [M]; omega
    let q := (x+k)/M
    let r := (x+k)%M - k
    have hr0 : 0 ≤ (x+k)%M := Int.emod_nonneg _ hM.ne'
    have hr1 : (x+k)%M < M := Int.emod_lt_of_pos _ hM
    have hr : |r| ≤ k := by dsimp [r]; rw [abs_le]; change (x+k)%M < 2*k+1 at hr1; omega
    have hq : |q| ≤ radius k D := by
      rw [abs_le] at hx ⊢
      change -(M * radius k D + k) ≤ x ∧ x ≤ M * radius k D + k at hx
      constructor
      · apply (Int.le_ediv_iff_mul_le hM).mpr
        linarith
      · apply Int.le_of_lt_add_one
        apply Int.ediv_lt_of_lt_mul hM
        dsimp [M] at *; nlinarith
    obtain ⟨ds, hs, hds⟩ := ih q hq
    let d : ℕ → ℤ | 0 => r | h+1 => ds h
    refine ⟨d, ?_, ?_⟩
    · change pack M (D+1) d = x
      rw [pack_succ]
      change r + pack (2*k+1) D ds * M = x
      rw [hs]
      have := Int.emod_add_mul_ediv (x+k) M
      dsimp [r,q]
      linarith
    · intro h hh
      cases h with
      | zero => exact hr
      | succ h => exact hds h (by omega)

/-- Every integer of size strictly less than half a base power has a balanced digit lift.
The base is any positive odd integer, and the bound includes the two endpoints `±(M^D−1)/2`. -/
theorem exists_balanced_pack {M : ℤ} (hM : 0 < M) (oddM : Odd M) (D : ℕ) (x : ℤ)
    (hx : 2 * |x| < M^D) : ∃ d : ℕ → ℤ, pack M D d = x ∧ ∀ h < D, 2 * |d h| < M := by
  obtain ⟨k,hkM⟩ := oddM
  have hMk : M = 2*k+1 := by omega
  have hk : 0 ≤ k := by omega
  subst M
  rw [← two_radius] at hx
  obtain ⟨d,hd,hsmall⟩ := exists_pack_of_radius k hk D x (by omega)
  refine ⟨d,hd,fun h hh => ?_⟩
  have := hsmall h hh
  omega

/-- Uniqueness of two half-base bounded expansions of the same integer. -/
theorem balanced_pack_unique {M : ℤ} (hM : 0 < M) {D : ℕ} {d e : ℕ → ℤ}
    (hd : ∀ h < D, 2*|d h|<M) (he : ∀ h < D, 2*|e h|<M) (hsame : pack M D d = pack M D e) :
    ∀ h < D, d h = e h := by
  apply (pack_eq_iff _ _ _ _ hM ?_).mp hsame
  intro h hh
  have h1 := hd h hh
  have h2 := he h hh
  linarith [abs_sub (d h) (e h)]

end Erdos66.Digits
