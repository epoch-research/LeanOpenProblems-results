import Submission.HashRadial

/-! # Compressed linear hash of radix digits

On each ordinary progression, the hash is an affine function plus a dissociated weighted sum of
the small carries. If two index pairs collide then all their individual carry increments have the
same ratios to the respective index gaps. -/

namespace Erdos138.GridHash
open Finset Radial

/-- Positional hash of the first `D` digits of `x` in radix `p`, with weight radix `k³`. -/
noncomputable def label (p D k x : ℕ) : ZMod p :=
  ∑ i : Fin D, ((k^3 : ℕ) : ZMod p)^i.val * (dig p i.val x : ZMod p)

/-- Compressed word of a specific progression. -/
noncomputable def word (p D k a d : ℕ) : Fin k → ZMod p :=
  fun t => label p D k (a+t.val*d)

/-- Fraction of a radix block occupied by the lower digits of `x`. -/
noncomputable def frac (p i x : ℕ) : ℝ := ((x % p^i : ℕ) : ℝ) / (p^i : ℕ)

theorem frac_mem {p : ℕ} (hp : 0 < p) (i x : ℕ) : 0 ≤ frac p i x ∧ frac p i x < 1 := by
  have hq : 0 < (p^i : ℕ) := pow_pos hp _
  constructor
  · exact div_nonneg (by positivity) (by positivity)
  · unfold frac; exact (div_lt_one (by exact_mod_cast hq)).mpr (by exact_mod_cast Nat.mod_lt _ hq)

theorem carry_eq_floor (p a d i t : ℕ) :
    (carry p a d i t : ℤ) = ⌊frac p i a + (t:ℝ) * frac p i d⌋ := by
  unfold carry frac
  rw [mul_div_assoc', ← add_div]
  have hx : (↑(a % p ^ i) + (t:ℝ)*↑(d % p^i) : ℝ) = ↑(a%p^i + t*(d%p^i)) := by push_cast; rfl
  rw [hx, Int.floor_div_natCast, Int.floor_natCast]
  norm_cast

/-- Real affine-plus-rounded representation, used to count the possible whole hash words. -/
theorem word_eq (p D k a d : ℕ) (hp : 0 < p) (t : Fin k) :
    word p D k a d t = label p D k a + (t.val : ZMod p)*label p D k d +
      ∑ i : Fin D, ((k^3 : ℕ) : ZMod p)^i.val *
        (⌊frac p i.val a + (t.val:ℝ)*frac p i.val d⌋ : ℤ) := by
  simp only [← carry_eq_floor, word, label, Int.cast_natCast, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hx := congrArg (fun z : ℤ => (z : ZMod p)) (dig_progression hp a d i.val t.val)
  push_cast at hx
  rw [hx]
  simp; ring

private theorem dissoc_int (D B : ℕ) (w : Fin D → ℤ) (hB : 0 < B)
    (hw : ∀ i, |w i| < (B:ℤ)) (eqz : ∑ i : Fin D, (B:ℤ)^i.val * w i = 0) : ∀ i,w i=0 := by
  induction D with
  | zero => exact fun i => Fin.elim0 i
  | succ D ih =>
    rw [Fin.sum_univ_succ] at eqz
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc, ←mul_sum] at eqz
    have h0 : w 0=0 := Int.eq_zero_of_abs_lt_dvd (by
      use -(∑ i : Fin D, (B:ℤ)^i.val * w i.succ)
      linarith only [eqz]) (hw 0)
    rw [h0, zero_add, mul_eq_zero] at eqz
    have htail := ih (fun i => w i.succ) (fun i => hw i.succ) (eqz.resolve_left (by exact_mod_cast hB.ne'))
    exact Fin.cases h0 htail

/-- A small signed vector cannot cancel in the compressed hash. -/
theorem dissoc {D k p : ℕ} (hk : 3 ≤ k) (hp : 10 * D * k^2 * (k^3)^D < p)
    (w : Fin D → ℤ) (hw : ∀ i, |w i| ≤ 2 * (k:ℤ)^2)
    (h0 : ∑ i : Fin D, ((k^3 : ℕ) : ZMod p)^i.val * (w i : ZMod p) = 0) : ∀ i, w i=0 := by
  let B := k^3
  have hBpos : 0 < B := pow_pos (by omega) 3
  have hBbig : 2*(k:ℤ)^2 < (B:ℤ) := by
    dsimp [B]; nlinarith [sq_pos_of_pos (show (0:ℤ)<k by omega)]
  apply dissoc_int D B w hBpos (fun i => (hw i).trans_lt hBbig)
  apply Int.eq_zero_of_abs_lt_dvd (m := (p:ℤ))
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, B] using h0
  · have hb (i : Fin D) : |(B:ℤ)^i.val * w i| ≤ (B:ℤ)^D * (2*(k:ℤ)^2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ)≤(B:ℤ)^i.val)]
      exact mul_le_mul (pow_le_pow_right₀ (by omega : (1:ℤ)≤B) i.isLt.le) (hw i)
        (abs_nonneg _) (by positivity)
    calc
      _ ≤ ∑ i : Fin D, |(B:ℤ)^i.val * w i| := abs_sum_le_sum_abs _ _
      _ ≤ (D:ℤ) * ((B:ℤ)^D * (2*(k:ℤ)^2)) := by
        simpa using Finset.sum_le_sum (s := univ) (fun i _ => hb i)
      _ < p := by
        have hs : D*(B^D*(2*k^2)) ≤ 10*D*k^2*(k^3)^D := calc
          _ = 2*(D * k^2 * (k^3)^D) := by dsimp [B]; ring
          _ ≤ 10*(D * k^2 * (k^3)^D) := Nat.mul_le_mul_right _ (by decide)
          _ = _ := by ring
        exact_mod_cast hs.trans_lt hp

/-- Integral carry for one coordinate. -/
def C (p a d : ℕ) (i t : ℕ) : ℤ := carry p a d i t

private theorem carry_le (p a d i t : ℕ) (hp : 0 < p) : carry p a d i t ≤ t := by
  apply Nat.lt_succ_iff.mp
  unfold carry
  apply (Nat.div_lt_iff_lt_mul (pow_pos hp i)).mpr
  have ha := Nat.mod_lt a (pow_pos hp i)
  have hd := Nat.mod_lt d (pow_pos hp i)
  simpa [Nat.add_mul, Nat.mul_add, add_comm, Nat.mul_comm] using
    (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left t hd.le) ha)

theorem collision_iff {p D k a d : ℕ} [Fact p.Prime] (hk : 3 ≤ k) (hkp : k < p)
    (hp : 10 * D * k^2 * (k^3)^D < p) (s₀ t₀ : Fin k) (hst : s₀ < t₀)
    (hcol : word p D k a d t₀ = word p D k a d s₀) (s t : Fin k) :
    word p D k a d t = word p D k a d s ↔ ∀ i : Fin D,
      ((t₀.val:ℤ)-s₀.val) * (C p a d i.val t.val - C p a d i.val s.val) =
      ((t.val:ℤ)-s.val) * (C p a d i.val t₀.val - C p a d i.val s₀.val) := by
  let dt (s t : Fin k) := ((t.val : ℤ)-s.val)
  let dc (s t : Fin k) (i : Fin D) := C p a d i.val t.val - C p a d i.val s.val
  let W (i : Fin D) : ZMod p := ((k^3:ℕ):ZMod p)^i.val
  let code (f : Fin D → ℤ) : ZMod p := ∑ i, W i * (f i:ZMod p)
  have ppos := Fact.out (p := p.Prime) |>.pos
  have hdiff (s t : Fin k) : word p D k a d t - word p D k a d s =
      (dt s t : ZMod p) * label p D k d + code (dc s t) := by
    rw [word_eq _ _ _ _ _ ppos, word_eq _ _ _ _ _ ppos]
    dsimp only [code,dc,dt,W,C]
    simp only [Int.cast_sub, Int.cast_natCast, mul_sub, sub_mul, sum_sub_distrib, ← carry_eq_floor]
    ring
  let cross (i:Fin D) := dt s₀ t₀ * dc s t i - dt s t * dc s₀ t₀ i
  have he : code cross = (dt s₀ t₀ : ZMod p) * (word p D k a d t-word p D k a d s) := by
    calc
      _ = (dt s₀ t₀ : ZMod p) * code (dc s t) - (dt s t : ZMod p) * code (dc s₀ t₀) := by
        simp only [code,cross,Int.cast_sub,Int.cast_mul,Finset.mul_sum,←sum_sub_distrib]
        exact sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [eq_sub_of_add_eq' (hdiff s t).symm,
                         eq_sub_of_add_eq' (hdiff s₀ t₀).symm, hcol]; ring
  have dtle (s t : Fin k) : |dt s t| ≤ (k : ℤ) := by
    have := s.isLt; have := t.isLt; dsimp [dt]; rw [abs_le]; omega
  have dcle (s t : Fin k) (i : Fin D) : |dc s t i| ≤ (k : ℤ) := by
    have hh (r: Fin k) := (carry_le p a d i.val r.val ppos).trans r.isLt.le
    dsimp [dc,C]; rw [abs_le]; have := hh s; have := hh t; omega
  have crossle (i : Fin D) : |cross i| ≤ 2*(k:ℤ)^2 := calc
    _ ≤ |dt s₀ t₀ * dc s t i|+|dt s t * dc s₀ t₀ i| := abs_sub _ _
    _ ≤ (k:ℤ)*k+k*k := by
      simp only [abs_mul]; exact add_le_add
        (mul_le_mul (dtle _ _) (dcle _ _ _) (abs_nonneg _) (Nat.cast_nonneg k))
        (mul_le_mul (dtle _ _) (dcle _ _ _) (abs_nonneg _) (Nat.cast_nonneg k))
    _ = _ := by ring
  have ht0 : (dt s₀ t₀ : ZMod p) ≠ 0 := by
    intro h0
    have hdv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have hzz := Int.eq_zero_of_abs_lt_dvd hdv ((dtle _ _).trans_lt (by exact_mod_cast hkp))
    dsimp [dt] at hzz; have := (show s₀.val<t₀.val from hst); omega
  constructor
  · intro ht
    have hz : code cross = 0 := by rw [he, ht, sub_self, mul_zero]
    have hz' := dissoc hk hp cross crossle hz
    exact fun i => sub_eq_zero.mp (hz' i)
  · intro hf
    have hc0 : code cross = 0 := sum_eq_zero (fun i _ => by
      have hg : cross i=0 := sub_eq_zero.mpr (hf i)
      simp [hg])
    rw [he] at hc0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_left ht0)

end Erdos138.GridHash
