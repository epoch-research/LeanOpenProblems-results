import Submission.Criterion
import Submission.HammingGrouping

/-!
# Parameter estimates for grouped stars
-/

noncomputable section
namespace Erdos181
open Finset Filter SimpleGraph
variable {n r k A M B : ℕ} {u : ℝ}

/-- Comparison of binomial coefficients by successive draws without replacement. -/
lemma Hamming.choose_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hkn : k ≤ n)
    (hn : (n:ℝ) - k ≤ x * n) (a : ℕ) :
    ((n-k).choose a : ℝ) ≤ x ^ a * n.choose a := by
  induction a with
  | zero => simp
  | succ a ih =>
    by_cases ha : a ≤ n-k
    case neg =>
      rw [Nat.choose_eq_zero_of_lt (by omega : n-k < a+1), Nat.cast_zero]
      positivity
    have hc : (↑(n-k-a):ℝ) ≤ x * ↑(n-a) := by
      rw [Nat.cast_sub ha, Nat.cast_sub hkn, Nat.cast_sub (show a ≤ n by omega)]
      nlinarith [show (0:ℝ) ≤ a by positivity]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ↑(a+1:ℕ))
    rw [mul_assoc (x ^ (a+1)), ← Nat.cast_mul, ← Nat.cast_mul,
        Nat.choose_succ_right_eq, Nat.choose_succ_right_eq, Nat.cast_mul, Nat.cast_mul]
    exact (mul_le_mul ih hc (by positivity) (by positivity)).trans_eq (by rw [pow_succ]; ring)

lemma Hamming.small_groups (hA : 2 ≤ A) :
    ∃ r : ℕ, ∀ k : ℕ, r < k → ∀ n : ℕ, A*k ≤ n → n ≤ 2*A*k →
      Nonempty (Labels n (2*k) (n^r+1)) := by
  let x := 1 - 1 / (2 * (A:ℝ))
  let q := 1 / (2 * (4:ℝ)^(2*A))
  have hA' : (2:ℝ) ≤ A := by exact_mod_cast hA
  have hx : 0 ≤ x := by
    unfold x
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hx' : x < 1 := sub_lt_self _ (by positivity)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one hq hx'
  refine ⟨r, fun k hk n h₁ h₂ ↦ labels hk hq ?_ ?_⟩
  · have hkn : k ≤ n := (Nat.le_mul_of_pos_left _ (by omega : 0 < A)).trans h₁
    have hn : (n : ℝ) - k ≤ x * n := by
      unfold x
      rw [sub_mul, one_mul, one_div, inv_mul_eq_div, sub_le_sub_iff_left, div_le_iff₀ (by positivity)]
      rw [mul_comm]
      exact_mod_cast h₂
    have hpos : (0:ℝ) < n.choose (r+1) := by exact_mod_cast Nat.choose_pos (by omega : r+1 ≤ n)
    refine (choose_bound hx hx'.le hkn hn _).trans_lt (mul_lt_mul_of_pos_right ?_ hpos)
    exact lt_of_le_of_lt (pow_le_pow_of_le_one hx hx'.le (Nat.le_succ r)) hr
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) h₂) (pow_nonneg hq.le _)) ?_
    rw [pow_mul, ← mul_pow]
    exact pow_lt_one₀ (by positivity) (by unfold q; field_simp; norm_num) (by omega)

namespace Estimate

def α (k : ℕ) : ℝ := ((1:ℝ)/2)^(2*k) / 4

lemma α_pos (k : ℕ) : 0 < α k := by unfold α; positivity

lemma α_le (k : ℕ) : α k ≤ 1 := by
  unfold α
  linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1) (n := 2*k)]

lemma α_bound (hk : 1 ≤ k) (hu : 1 < u) (hu' : u ≤ 2) :
    α k ^ (2*k) ≤ (u^k)⁻¹ / 4 * (((1:ℝ)/2)^(2*k))^(2*k) := by
  have h : 4 * u^k ≤ 4^(2*k) := by
    calc
      _ ≤ (4:ℝ)^1 * 4^k := by rw [pow_one]; gcongr; linarith
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold α
  rw [div_pow, mul_comm ((u^k)⁻¹ / 4), div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  field_simp
  linarith

lemma α_size (hk : 1 ≤ k) :
    α k ^ (2*k) ≤ (((1:ℝ)/2)^(2*k))^(2*k) / 4 := by
  rw [α, div_pow]
  gcongr
  exact le_self_pow₀ (by norm_num) (by omega)

lemma deletion (hu : 1 < u) (hk : 8 * (↑(2*k):ℝ) ≤ u^k) :
    (↑(2*k):ℝ) * ((2*u)⁻¹)^(2*k) * 2 ≤ (u^k)⁻¹ / 4 * ((1:ℝ)/2)^(2*k) := by
  have he : ((2*u)⁻¹)^(2*k) = ((1:ℝ)/2)^(2*k) / (u^k)^2 := by
    rw [mul_inv, mul_pow, one_div, inv_pow u, div_eq_mul_inv, pow_mul', pow_mul']
  rw [he, show ∀ z t : ℝ, z * (((1:ℝ)/2)^(2*k) / t) * 2 =
      z * 2 / t * ((1:ℝ)/2)^(2*k) by intros; ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  field_simp
  linarith

lemma mass (hu : 1 < u) (hZ : 4^k ≤ u^n) (hM : (2*u^4)^n ≤ M) :
    (M:ℝ)⁻¹ / α k ≤ 4 / (2^n * (u^n)^3) := by
  have hm : (0:ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hα : α k = 1 / (4^k*4) := by
    rw [α, div_pow, one_pow, div_div, pow_mul]
    norm_num
  rw [hα, div_div_eq_mul_div, div_one]
  rw [mul_pow, ← pow_mul, pow_mul'] at hM
  calc
    _ ≤ (M:ℝ)⁻¹ * (u^n * 4) := by gcongr
    _ ≤ (2^n * (u^n)^4)⁻¹ * (u^n * 4) := by gcongr
    _ = _ := by field_simp

set_option maxHeartbeats 400000 in
lemma error_terms {T U Z D p a : ℝ} (ht : 1 ≤ T) (hU : 1 ≤ U) (hz : U ≤ Z)
    (hd : 0 ≤ D) (hp : p ≤ 4 / (T * Z^3)) (hnum : 16*D*(a+4+D*5+8) ≤ U) :
    16 * D * (a * U⁻¹ + p * (T*Z) / U⁻¹ + D * (p + U⁻¹) + T * (p+p)) ≤ 1 := by
  have h1 : U ≤ Z^3 := by
    exact hz.trans (le_self_pow₀ (hU.trans hz) (by decide))
  have h2 : U^2 ≤ Z^2 := by gcongr
  have hu : 0 < U := by linarith
  have hz' : 0 < Z := by linarith
  have ht' : 0 < T := by linarith
  have h3 : p * (T*Z) / U⁻¹ ≤ 4 / U := by
    calc
      _ ≤ 4 / (T * Z^3) * (T*Z) / U⁻¹ := by gcongr
      _ = 4 * U / Z^2 := by field_simp
      _ ≤ _ := by field_simp; linarith
  have h4 : T * p ≤ 4 / U := by
    calc
      _ ≤ T * (4 / (T * Z^3)) := by gcongr
      _ = 4 / Z^3 := by field_simp
      _ ≤ _ := by gcongr
  have h5 : p ≤ 4 / U := hp.trans <|
    div_le_div_of_nonneg_left (by norm_num) hu (h1.trans (le_mul_of_one_le_left (by positivity) ht))
  calc
    _ ≤ 16 * D * (a * U⁻¹ + 4/U + D * (4/U + U⁻¹) + (4/U + 4/U)) := by
        rw [mul_add T]; gcongr
    _ = 16*D*(a+4+D*5+8)/U := by ring
    _ ≤ 1 := (div_le_one hu).mpr hnum

/-- A shorter sufficient condition: the slack `u^k` need only dominate a
polynomial in the dimension and the overlap bound. -/
lemma criterion (l : Labels n (2*k) B) (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (hu : 1 < u) (hu' : u ≤ 2) (hZ : 4^k ≤ u^n) (hM : (2*u^4)^n ≤ M)
    (hd : 8 * (↑(2*k):ℝ) ≤ u^k)
    (hnum : let D : ℝ := overlapLimit n B
            16*D*(n+4+D*5+8) ≤ u^k) :
    diagonalGraphRamsey (hypercube n) ≤ 4*M := by
  have hm : 0 < M := by exact_mod_cast lt_of_lt_of_le (by positivity : (0:ℝ) < (2*u^4)^n) hM
  refine ramsey_criterion l (by omega) hn hm (α_pos k) (α_le k)
    (show 0 < (2*u)⁻¹ by positivity) (show 0 < (u^k)⁻¹ by positivity) (α_pos k)
    (show 0 < (u^k)⁻¹ by positivity) (α_bound hk hu hu') (deletion hu hd) (α_size hk) ?_
  dsimp only
  rw [inv_inv, mul_pow]
  exact error_terms (one_le_pow₀ (by norm_num)) (one_le_pow₀ hu.le)
    (pow_le_pow_right₀ hu.le (by omega : k ≤ n)) (by positivity) (mass hu hZ hM) hnum

end Estimate
end Erdos181
