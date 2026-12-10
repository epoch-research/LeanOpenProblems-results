import Submission.AlgExclusion
import Submission.AlgCount
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity

/-! # Lower bound for powers of rooted templates

First specialize algebraic exclusion to fields of size `q = 2 ^ j`. To pass
from the host sizes `q ^ P.b` to all large `n`, compare extremal densities
with the next larger host size; no monotonicity of the raw extremal number
is needed.
-/

namespace E571
open SimpleGraph

/-- At every sufficiently large dyadic field size, the algebraic host gives
an extremal number of at least one quarter of the query count. -/
theorem rooted_lower_dyadic (P : Rooted) (ha : 0 < P.a) (hab : P.a < P.b) :
    ∃ t : ℕ, 0 < t ∧ ∃ N : ℕ, ∀ j : ℕ, 0 < j → N < 2 ^ j →
      (2 ^ j : ℕ) ^ (2 * P.b - P.a) ≤
        4 * extremalNumber ((2 ^ j) ^ P.b) (P.power t).graph := by
  classical
  obtain ⟨t, ht, N, hN⟩ := Alg.finite_exclusion.{0} P ha hab
  refine ⟨t, ht, N, ?_⟩
  intro j hj hqN
  let q : ℕ := 2 ^ j
  let K := GaloisField 2 j
  let : Fintype K := Fintype.ofFinite K
  have hq : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 j hj.ne'
  obtain ⟨θ, hfree⟩ := hN K (by rwa [hq])
  have he : edges (Alg.graph P θ) ≤ extremalNumber (q ^ P.b) (P.power t).graph := by
    simpa only [edges, Alg.card_vertices P hab.le K, hq] using
      card_edgeFinset_le_extremalNumber hfree
  have hm := Alg.graph_mass P hab.le K θ
  rw [hq] at hm
  have hq2 : 2 ≤ q := Nat.one_lt_pow hj.ne' (by decide : 1 < 2)
  -- The vertex term in the mass estimate is at most half the query count.
  have hd : 2 * q ^ P.b ≤ q ^ (2 * P.b - P.a) := calc
    2 * q ^ P.b ≤ q * q ^ P.b := Nat.mul_le_mul_right _ hq2
    _ = q ^ (P.b + 1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ q ^ (2 * P.b - P.a) := Nat.pow_le_pow_right (by omega) (by omega)
  change q ^ (2 * P.b - P.a) ≤ 4 * extremalNumber (q ^ P.b) (P.power t).graph
  omega

/-- A host size just above `n`, at most a fixed multiple of `n`. -/
private theorem next_host {b n : ℕ} (hb : 0 < b) (hn : 0 < n) :
    ∃ j : ℕ, 0 < j ∧ n < (2 ^ j) ^ b ∧ (2 ^ j) ^ b ≤ n * 2 ^ b := by
  let B : ℕ := 2 ^ b
  let j := (Nat.log B n).succ
  have heq : (2 ^ j) ^ b = B ^ j := pow_right_comm (2 : ℕ) j b
  refine ⟨j, Nat.succ_pos _, ?_, ?_⟩
  · rw [heq]
    exact Nat.lt_pow_succ_log_self (Nat.one_lt_pow hb.ne' (by decide : 1 < 2)) n
  · calc (2 ^ j) ^ b = B ^ j := heq
         _ = B ^ Nat.log B n * B := pow_succ B _
         _ ≤ n * B := Nat.mul_le_mul_right B (Nat.pow_log_le_self B hn.ne')

/-- Comparing extremal densities loses only a constant factor when the two
host sizes differ by at most a factor `B`. -/
private theorem extremal_nearby {W : Type*} (H : SimpleGraph W) {n M B : ℕ}
    (hn : 2 ≤ n) (hnM : n ≤ M) (hM : M ≤ n * B) :
    (extremalNumber M H : ℝ) ≤ (2 * (B : ℝ) ^ 2) * (extremalNumber n H : ℝ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hM' : (M : ℝ) ≤ (n : ℝ) * B := by exact_mod_cast hM
  have hc : (M.choose 2 : ℝ) ≤ (2 * (B : ℝ) ^ 2) * (n.choose 2 : ℝ) := by
    simp only [Nat.cast_choose_two]
    calc
      _ ≤ (M : ℝ) ^ 2 / 2 := by linarith only [Nat.cast_nonneg (α := ℝ) M]
      _ ≤ ((n : ℝ) * B) ^ 2 / 2 := by gcongr
      _ ≤ _ := by
        have hsq : (n : ℝ) ^ 2 ≤ 2 * n * (n - 1) := by
          nlinarith only [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hn')]
        nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg (B : ℝ))]
  have hd := antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hnM) hnM
  have hcn : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hcM : (0 : ℝ) < M.choose 2 := by exact_mod_cast Nat.choose_pos (hn.trans hnM)
  apply (mul_le_mul_iff_left₀ hcn).mp
  calc
    _ ≤ (extremalNumber n H : ℝ) * (M.choose 2 : ℝ) := (div_le_div_iff₀ hcM hcn).mp hd
    _ ≤ (extremalNumber n H : ℝ) * ((2 * (B : ℝ) ^ 2) * (n.choose 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem host_rpow (q a b : ℕ) (hab : a < b) :
    ((q ^ b : ℕ) : ℝ) ^ (1 + ((b - a : ℕ) : ℝ) / (b : ℝ)) =
      ((q ^ (2 * b - a) : ℕ) : ℝ) := by
  have hb : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (b : ℝ) * (1 + ((b - a : ℕ) : ℝ) / (b : ℝ)) = ((2 * b - a : ℕ) : ℝ) := by
    rw [show 2 * b - a = b + (b - a) by omega, Nat.cast_add]
    field_simp [hb]
  simp only [Nat.cast_pow]
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg q), he, Real.rpow_natCast]

/-- Some positive power of the rooted template has extremal number growing
at least as fast as `n ^ (1 + (b-a)/b)`. -/
theorem rooted_lower (P : Rooted) (ha : 0 < P.a) (hab : P.a < P.b) :
    ∃ t : ℕ, 0 < t ∧ Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (n : ℝ) ^ (1 + ((P.b - P.a : ℕ) : ℝ) / (P.b : ℝ)))
      (fun n : ℕ => (extremalNumber n (P.power t).graph : ℝ)) := by
  obtain ⟨t, ht, N, hN⟩ := rooted_lower_dyadic P ha hab
  let H := (P.power t).graph
  let B : ℕ := 2 ^ P.b
  let α : ℝ := 1 + ((P.b - P.a : ℕ) : ℝ) / (P.b : ℝ)
  refine ⟨t, ht, Asymptotics.isBigO_iff.mpr ⟨4 * (2 * (B : ℝ) ^ 2),
    Filter.eventually_atTop.mpr ⟨max 2 (N ^ P.b), ?_⟩⟩⟩
  intro n hn
  have hn2 : 2 ≤ n := (le_max_left ..).trans hn
  have hnN : N ^ P.b ≤ n := (le_max_right ..).trans hn
  obtain ⟨j, hj, hnM, hM⟩ := next_host (b := P.b) (n := n) (by omega) (by omega)
  let q : ℕ := 2 ^ j
  let M : ℕ := q ^ P.b
  change n < M at hnM
  change M ≤ n * B at hM
  have hq : N < q := by
    by_contra! h
    exact hnM.not_ge ((Nat.pow_le_pow_left h P.b).trans hnN)
  have hm : ((q ^ (2 * P.b - P.a) : ℕ) : ℝ) ≤ 4 * (extremalNumber M H : ℝ) := by
    exact_mod_cast hN j hj hq
  change ‖(n : ℝ) ^ α‖ ≤ (4 * (2 * (B : ℝ) ^ 2)) * ‖(extremalNumber n H : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc (n : ℝ) ^ α ≤ (M : ℝ) ^ α := Real.rpow_le_rpow (Nat.cast_nonneg n)
         (by exact_mod_cast hnM.le) (by dsimp [α]; positivity)
       _ = ((q ^ (2 * P.b - P.a) : ℕ) : ℝ) := host_rpow q P.a P.b hab
       _ ≤ 4 * (extremalNumber M H : ℝ) := hm
       _ ≤ 4 * ((2 * (B : ℝ) ^ 2) * (extremalNumber n H : ℝ)) :=
         mul_le_mul_of_nonneg_left (extremal_nearby H hn2 hnM.le hM) (by norm_num)
       _ = _ := (mul_assoc ..).symm

end E571
