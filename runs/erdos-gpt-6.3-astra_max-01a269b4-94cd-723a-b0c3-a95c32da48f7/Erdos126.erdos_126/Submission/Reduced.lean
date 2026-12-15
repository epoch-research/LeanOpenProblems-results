import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduced sums and differences

For positive `x` and `y`, cancel the common divisor of `x+y` and `|x-y|`.
In the reduced numerator a prime power measures *excess* divisibility of the
sum over that of `2*x`. This choice of normalization works also at 2.
-/

namespace Erdos126

/-- The factor cancelled in the ratio of the sum to the absolute difference. -/
def common (x y : ℕ) := Nat.gcd (x + y) (Nat.dist x y)

def num (x y : ℕ) := (x + y) / common x y

def den (x y : ℕ) := Nat.dist x y / common x y

variable {x y z u v p k : ℕ}

lemma common_pos (hx : 0 < x) (y : ℕ) : 0 < common x y :=
  Nat.gcd_pos_of_pos_left _ (by omega)

lemma common_eq (x y : ℕ) : common x y = Nat.gcd (x + y) (2*x) := by
  unfold common
  rcases le_total x y with h | h
  · rw [show Nat.dist x y = (x+y) - 2*x by unfold Nat.dist; omega,
      Nat.gcd_self_sub_right (by omega)]
  · rw [show Nat.dist x y = 2*x - (x+y) by unfold Nat.dist; omega,
      Nat.gcd_sub_self_right (by omega)]

lemma common_dvd_sum (x y : ℕ) : common x y ∣ x + y := Nat.gcd_dvd_left _ _

lemma common_dvd_twice (x y : ℕ) : common x y ∣ 2*x := by
  rw [common_eq]
  exact Nat.gcd_dvd_right _ _

lemma common_comm (x y : ℕ) : common x y = common y x := by
  rw [common, common, add_comm, Nat.dist_comm]

lemma num_mul_common (x y : ℕ) : num x y * common x y = x + y :=
  Nat.div_mul_cancel (common_dvd_sum x y)

lemma den_mul_common (x y : ℕ) : den x y * common x y = Nat.dist x y :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

lemma num_comm (x y : ℕ) : num x y = num y x := by
  rw [num, num, add_comm, common_comm]

lemma num_self (hx : 0 < x) : num x x = 1 := by
  simp only [num, common, Nat.dist_self, Nat.gcd_zero_right]
  exact Nat.div_self (by omega)

lemma num_dvd_sum (x y : ℕ) : num x y ∣ x + y :=
  Nat.div_dvd_of_dvd (common_dvd_sum x y)

lemma den_pos (hxy : x ≠ y) : 0 < den x y := by
  apply Nat.lt_of_mul_lt_mul_right (a := common x y)
  rw [zero_mul, den_mul_common]
  exact Nat.dist_pos_of_ne hxy

lemma den_lt_num (hx : 0 < x) (hy : 0 < y) : den x y < num x y := by
  apply Nat.lt_of_mul_lt_mul_right (a := common x y)
  rw [den_mul_common, num_mul_common]
  unfold Nat.dist
  omega

lemma num_pos (hx : 0 < x) (y : ℕ) : 0 < num x y := by
  apply Nat.lt_of_mul_lt_mul_right (a := common x y)
  rw [zero_mul, num_mul_common]
  omega

lemma one_lt_num (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) : 1 < num x y :=
  lt_of_le_of_lt (den_pos hxy) (den_lt_num hx hy)

lemma coprime_num_den (hx : 0 < x) (y : ℕ) : Nat.Coprime (num x y) (den x y) :=
  Nat.coprime_div_gcd_div_gcd (common_pos hx y)

/-! ## Congruence classes at one prime-power level -/

lemma pow_dvd_num_iff (hp : p.Prime) (hk : 0 < k) (hx : 0 < x) :
    p ^ k ∣ num x y ↔ p ^ ((2*x).factorization p + k) ∣ x+y := by
  have h : x+y ≠ 0 := by omega
  rw [hp.pow_dvd_iff_le_factorization (num_pos hx y).ne', hp.pow_dvd_iff_le_factorization h,
    num, common_eq, Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd h (by omega), Finsupp.tsub_apply, Finsupp.inf_apply]
  omega

private lemma valuation_le (hp : p.Prime) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (h : p ^ k ∣ num x y) : (2*y).factorization p ≤ (2*x).factorization p := by
  by_contra! hlt
  have h₁ : p ^ ((2*x).factorization p + 1) ∣ x+y :=
    (Nat.pow_dvd_pow _ (Nat.add_le_add_left hk _)).trans ((pow_dvd_num_iff hp hk hx).mp h)
  have h₂ : p ^ ((2*x).factorization p + 1) ∣ 2*y :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr hlt
  apply Nat.pow_succ_factorization_not_dvd (show 2*x ≠ 0 by omega) hp
  simpa only [show 2*(x+y)-2*y = 2*x by omega] using
    Nat.dvd_sub (Nat.dvd_mul_left_of_dvd h₁ 2) h₂

/-- Keep the valuation of `2*x` and the residue of `t` at a level `k` higher.
We use `t = x` or `t = -x`. -/
def key (p k x : ℕ) (t : ℤ) : ℕ × ℤ :=
  ((2*x).factorization p, t % (↑(p ^ ((2*x).factorization p + k) : ℕ) : ℤ))

lemma key_eq_iff {s t : ℤ} : key p k x s = key p k y t ↔
    (2*x).factorization p = (2*y).factorization p ∧
    s ≡ t [ZMOD ↑(p ^ ((2*x).factorization p + k) : ℕ)] := by
  simp only [key, Prod.mk.injEq, Int.ModEq, and_congr_right_iff]
  intro he
  rw [he]

lemma key_neg_eq_of_num (hp : p.Prime) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (h : p ^ k ∣ num x y) : key p k x (-x) = key p k y y := by
  apply key_eq_iff.mpr
  constructor
  · exact le_antisymm (valuation_le hp hk hy hx (by rwa [num_comm]))
      (valuation_le hp hk hx hy h)
  · rw [Int.modEq_iff_dvd, sub_neg_eq_add, add_comm (y : ℤ), ← Int.natCast_add,
      Int.natCast_dvd_natCast]
    exact (pow_dvd_num_iff hp hk hx).mp h

lemma dvd_den_of_key_eq (hp : p.Prime) (hx : 0 < x)
    (h : key p k x x = key p k y y) : p ^ k ∣ den x y := by
  by_cases he : x = y
  · simp [he, den]
  have hm := Int.natCast_modEq_iff.mp (key_eq_iff.mp h).2
  have hd : p ^ ((2*x).factorization p + k) ∣ Nat.dist x y :=
    Nat.dvd_add hm.symm.dvd' hm.dvd'
  have hd₀ := (Nat.dist_pos_of_ne he).ne'
  have hl := (hp.pow_dvd_iff_le_factorization hd₀).mp hd
  have hg := (Nat.factorization_le_iff_dvd (common_pos hx y).ne' (by omega)).mpr
    (common_dvd_twice x y) p
  rw [hp.pow_dvd_iff_le_factorization (den_pos he).ne', den,
    Nat.factorization_div (show common x y ∣ Nat.dist x y from Nat.gcd_dvd_right _ _),
    Finsupp.tsub_apply]
  omega

lemma dvd_den_of_neg_key_eq (hp : p.Prime) (hx : 0 < x)
    (h : key p k x (-x) = key p k y (-y)) : p ^ k ∣ den x y := by
  obtain ⟨he, hm⟩ := key_eq_iff.mp h
  apply dvd_den_of_key_eq hp hx
  exact key_eq_iff.mpr ⟨he, by simpa only [neg_neg] using hm.neg⟩

/-- A common prime power on sums from a center `z` divides all reduced
absolute differences of the other endpoints. -/
lemma dvd_den_of_star (hp : p.Prime) (hk : 0 < k) (hz : 0 < z)
    (hx : 0 < x) (hy : 0 < y) (h₁ : p ^ k ∣ num z x) (h₂ : p ^ k ∣ num z y) :
    p ^ k ∣ den x y :=
  dvd_den_of_key_eq hp hx <|
    (key_neg_eq_of_num hp hk hz hx h₁).symm.trans (key_neg_eq_of_num hp hk hz hy h₂)

/-! ## Comparing heights on a triangle -/

private lemma gcd_common_dvd (u v x : ℕ) :
    (common u x).gcd (common v x) ∣ common u v := by
  let d := (common u x).gcd (common v x)
  have hu : d ∣ common u x := Nat.gcd_dvd_left _ _
  have hv : d ∣ common v x := Nat.gcd_dvd_right _ _
  have hx : d ∣ 2*x := hu.trans (by rw [common_comm]; exact common_dvd_twice _ _)
  rw [common_eq u v]
  refine Nat.dvd_gcd ?_ (hu.trans (common_dvd_twice _ _))
  apply (Nat.dvd_add_left hx).mp
  rw [show u+v+2*x = (u+x)+(v+x) by omega]
  exact Nat.dvd_add (hu.trans (common_dvd_sum _ _)) (hv.trans (common_dvd_sum _ _))

lemma num_triangle (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) :
    num u v ≤ 2 * num u x * num v x := by
  have h : common u x * common v x ≤ common u v * (2*x) := by
    rw [← Nat.gcd_mul_lcm]
    apply Nat.mul_le_mul (Nat.le_of_dvd (common_pos hu v) (gcd_common_dvd u v x))
    apply Nat.le_of_dvd (by omega)
    rw [common_comm u x, common_comm v x]
    exact Nat.lcm_dvd (common_dvd_twice _ _) (common_dvd_twice _ _)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (common_pos hu x) (common_pos hv x))
  calc
    _ ≤ num u v * (common u v * (2*x)) := Nat.mul_le_mul_left _ h
    _ = (u+v)*(2*x) := by rw [← mul_assoc, num_mul_common]
    _ ≤ 2 * ((u+x)*(v+x)) := by nlinarith
    _ = 2 * num u x * num v x * (common u x * common v x) := by
      rw [← num_mul_common u x, ← num_mul_common v x]
      ring

lemma num_le_cube_or (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hne : u ≠ v) :
    num u v ≤ num u x ^ 3 ∨ num u v ≤ num v x ^ 3 := by
  have h₂ : 2 ≤ max (num u x) (num v x) := by
    by_cases he : u = x
    · exact le_max_of_le_right (one_lt_num hv hx (by omega))
    · exact le_max_of_le_left (one_lt_num hu hx he)
  have h := (num_triangle hu hv hx).trans (Nat.mul_le_mul
    (Nat.mul_le_mul h₂ (le_max_left _ (num v x))) (le_max_right (num u x) _))
  rcases le_total (num u x) (num v x) with he | he
  · right
    rw [max_eq_right he] at h
    simpa only [pow_succ, pow_zero, one_mul] using h
  · left
    rw [max_eq_left he] at h
    simpa only [pow_succ, pow_zero, one_mul] using h

end Erdos126
