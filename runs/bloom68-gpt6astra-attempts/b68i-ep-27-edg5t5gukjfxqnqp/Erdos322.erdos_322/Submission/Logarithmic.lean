import Submission.Unbounded

/-!
# A logarithmic lower bound for representation counts

For every `k ≥ 2`, infinitely many natural numbers `n` have more than
`c * Real.log n` ordered positive representations as a sum of `k` positive
`k`th powers, for a constant `c > 0` depending on `k`.

We use exactly `Erdos322Cubic.representationCount`. The modular construction
from `Submission.Unbounded` is made quantitative by retaining the bounds on
the pigeonhole witness. This is only a **logarithmic** lower bound, not the
positive-power lower bound `n^c` in the full problem.
-/

namespace Erdos322Logarithmic

open Erdos322Cubic Erdos322Unbounded

/-- Shift residues into `[q,2q)` and pigeonhole their power sums, which are
positive multiples of `q`. The harmless factor `2^(d+1)` avoids a special
case for the zero residue. -/
theorem large_modular_count_forces_count_bounded {d q R : ℕ} (hq : 0 < q)
    (hlarge : ((d + 1) * 2 ^ (d + 1) * q ^ d) * R <
      Fintype.card (ModularTuple (d + 1) q)) :
    ∃ n, q ≤ n ∧ n ≤ (d + 1) * 2 ^ (d + 1) * q ^ (d + 1) ∧
      R < representationCount (d + 1) n := by
  classical
  let a (x : ModularTuple (d + 1) q) (i : Fin (d + 1)) := (x.val i : ℕ) + q
  let S (x : ModularTuple (d + 1) q) := ∑ i, a x i ^ (d + 1)
  let B := (d + 1) * 2 ^ (d + 1) * q ^ d
  have hpos x i : 0 < a x i := by dsimp [a]; omega
  have hdiv x : q ∣ S x := by
    apply Nat.modEq_zero_iff_dvd.mp
    refine (Nat.ModEq.sum fun i _ ↦ ?_).trans x.property.modEq_zero_nat
    apply Nat.ModEq.pow
    simp [a, Nat.ModEq]
  have hlo x : q ≤ S x := by
    calc
      q ≤ a x 0 := by dsimp [a]; omega
      _ ≤ a x 0 ^ (d + 1) := Nat.le_self_pow (by omega) _
      _ ≤ S x := Finset.single_le_sum (f := fun i ↦ a x i ^ (d + 1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
  have hhi x : S x ≤ q * B := by
    calc
      S x ≤ ∑ _i : Fin (d + 1), (2 * q) ^ (d + 1) := by
        apply Finset.sum_le_sum
        intro i _
        apply Nat.pow_le_pow_left
        dsimp [a]
        have := (x.val i).isLt
        omega
      _ = (d + 1) * (2 * q) ^ (d + 1) := by simp
      _ = q * B := by dsimp [B]; rw [mul_pow, pow_succ q]; ring
  have hmaps : ∀ x ∈ (Finset.univ : Finset (ModularTuple (d + 1) q)),
      S x / q ∈ Finset.Icc 1 B := by
    intro x _
    apply Finset.mem_Icc.mpr
    constructor
    · exact (Nat.le_div_iff_mul_le hq).mpr (by simpa using hlo x)
    · exact Nat.div_le_of_le_mul (hhi x)
  obtain ⟨s, hs, hsize⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    hmaps (by simpa only [Nat.card_Icc, Nat.add_sub_cancel, Finset.card_univ] using hlarge)
  let A := {x : ModularTuple (d + 1) q // S x / q = s}
  have hA : R < Fintype.card A := by
    simpa only [A, Fintype.card_subtype] using hsize
  have hsum (x : A) : ∑ i, a x.val i ^ (d + 1) = q * s := by
    change S x.val = q * s
    rw [← Nat.mul_div_cancel' (hdiv x.val), x.property]
  have hinj : Function.Injective (fun x : A ↦ a x.val) := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hi := congrFun h i
    dsimp [a] at hi
    omega
  refine ⟨q * s, ?_, ?_, hA.trans_le ?_⟩
  · simpa using Nat.mul_le_mul_left q (Finset.mem_Icc.mp hs).1
  · calc
      q * s ≤ q * B := Nat.mul_le_mul_left q (Finset.mem_Icc.mp hs).2
      _ = (d + 1) * 2 ^ (d + 1) * q ^ (d + 1) := by
        dsimp [B]
        rw [pow_succ q]
        ring
  · exact count_ge_of_injective (by omega) (fun x : A ↦ a x.val)
      (fun x i ↦ hpos x.val i) hsum hinj

/-- A non-singular modular seed gives a large count at a controlled size.
Here `q = m^((d+1)(C R+1))`, where `C = (d+1) 2^(d+1) m^d`. -/
theorem bounded_count_of_seed {d m : ℕ} (hm : 1 < m) (hkm : (d + 1).Coprime m)
    (b : Fin d → ℕ) (hb : ∀ i, b i < m)
    (hseed : m ∣ 1 + ∑ i, b i ^ (d + 1)) (R : ℕ) :
    let C := (d + 1) * 2 ^ (d + 1) * m ^ d
    let q := m ^ ((d + 1) * (C * R + 1))
    ∃ n, q ≤ n ∧ n ≤ (d + 1) * 2 ^ (d + 1) * q ^ (d + 1) ∧
      R < representationCount (d + 1) n := by
  let t := ((d + 1) * 2 ^ (d + 1) * m ^ d) * R
  let q := m ^ ((d + 1) * (t + 1))
  have hm0 : 0 < m := by omega
  have hq : 0 < q := pow_pos hm0 _
  have he : q ^ d = m ^ d * m ^ (d * ((d + 1) * t + d)) := by
    dsimp [q]
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  apply large_modular_count_forces_count_bounded hq
  calc
    ((d + 1) * 2 ^ (d + 1) * q ^ d) * R =
        t * m ^ (d * ((d + 1) * t + d)) := by
      rw [he]
      dsimp [t]
      ring
    _ < (t + 1) * m ^ (d * ((d + 1) * t + d)) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self t) (pow_pos hm0 _)
    _ ≤ Fintype.card (ModularTuple (d + 1) q) :=
      modular_count_growth hm hkm b hb hseed t

/-- The size bound from the modular construction becomes affine in `R`
after taking logarithms: `log n ≤ α R + β`. -/
theorem log_le_of_bounded {k m C R n : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hn : 0 < n)
    (hbound : n ≤ k * 2 ^ k * (m ^ (k * (C * R + 1))) ^ k) :
    Real.log (n : ℝ) ≤
      (k : ℝ) ^ 2 * (C : ℝ) * Real.log (m : ℝ) * (R : ℝ) +
        (Real.log ((k * 2 ^ k : ℕ) : ℝ) + (k : ℝ) ^ 2 * Real.log (m : ℝ)) := by
  calc
    Real.log (n : ℝ) ≤
        Real.log ((k * 2 ^ k * (m ^ (k * (C * R + 1))) ^ k : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hbound)
    _ = _ := by
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
      push_cast
      ring

/-- Affine control of the logarithm of a large-count witness gives infinitely
many logarithmic spikes, with the explicit coefficient `1 / (2 (α + β + 1))`.
Infinitude follows by taking `R` larger than all counts up to any fixed cutoff. -/
theorem logarithmic_infinite_of_affine_bound {k : ℕ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : ∀ R : ℕ, ∃ n : ℕ, R < representationCount k n ∧
      Real.log (n : ℝ) ≤ α * (R : ℝ) + β) :
    {n : ℕ | (1 / (2 * (α + β + 1))) * Real.log (n : ℝ) <
      (representationCount k n : ℝ)}.Infinite := by
  let D := α + β + 1
  let c := 1 / (2 * D)
  have hD : 0 < D := by dsimp [D]; linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hc_cancel : c * (2 * D) = 1 := one_div_mul_cancel (by positivity)
  change {n : ℕ | c * Real.log (n : ℝ) < (representationCount k n : ℝ)}.Infinite
  apply Set.infinite_of_forall_exists_gt
  intro M
  let R := 1 + ∑ i ∈ Finset.range (M + 1), representationCount k i
  have hR : 1 ≤ R := by dsimp [R]; omega
  have hRreal : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  obtain ⟨n, hcount, hlog⟩ := h R
  refine ⟨n, ?_, ?_⟩
  · have hlogR : Real.log (n : ℝ) ≤ (α + β) * (R : ℝ) := by
      have hβR : β ≤ β * (R : ℝ) := le_mul_of_one_le_right hβ hRreal
      nlinarith
    have hfactor : α + β < 2 * D := by dsimp [D]; linarith
    have hstrict : Real.log (n : ℝ) < (2 * D) * (R : ℝ) :=
      hlogR.trans_lt (mul_lt_mul_of_pos_right hfactor (by linarith))
    change c * Real.log (n : ℝ) < (representationCount k n : ℝ)
    calc
      c * Real.log (n : ℝ) < c * ((2 * D) * (R : ℝ)) :=
        mul_lt_mul_of_pos_left hstrict hc
      _ = (R : ℝ) := by rw [← mul_assoc, hc_cancel, one_mul]
      _ < (representationCount k n : ℝ) := by exact_mod_cast hcount
  · by_contra! hnM
    have hle : representationCount k n ≤
        ∑ i ∈ Finset.range (M + 1), representationCount k i :=
      Finset.single_le_sum (f := representationCount k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    dsimp [R] at hcount
    omega

/-- A non-singular modular seed implies an infinite logarithmic lower bound.
Writing `k = d+1` and `C = k 2^k m^d`, the proof uses
`α = k² C log m`, `β = log(k 2^k) + k² log m`, and
`c = 1 / (2 (α + β + 1)) > 0`. -/
theorem logarithmic_of_seed {d m : ℕ} (hm : 1 < m) (hkm : (d + 1).Coprime m)
    (b : Fin d → ℕ) (hb : ∀ i, b i < m)
    (hseed : m ∣ 1 + ∑ i, b i ^ (d + 1)) :
    ∃ c > (0 : ℝ),
      {n : ℕ | c * Real.log (n : ℝ) < (representationCount (d + 1) n : ℝ)}.Infinite := by
  let C := (d + 1) * 2 ^ (d + 1) * m ^ d
  let α : ℝ := ((d + 1 : ℕ) : ℝ) ^ 2 * (C : ℝ) * Real.log (m : ℝ)
  let β : ℝ := Real.log (((d + 1) * 2 ^ (d + 1) : ℕ) : ℝ) +
    ((d + 1 : ℕ) : ℝ) ^ 2 * Real.log (m : ℝ)
  have hlogm : 0 ≤ Real.log (m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hlogK : 0 ≤ Real.log (((d + 1) * 2 ^ (d + 1) : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (Nat.succ_le_of_lt (by positivity : 0 < (d + 1) * 2 ^ (d + 1)))
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  refine ⟨1 / (2 * (α + β + 1)), by positivity, ?_⟩
  apply logarithmic_infinite_of_affine_bound hα hβ
  intro R
  obtain ⟨n, hlo, hhi, hcount⟩ := bounded_count_of_seed hm hkm b hb hseed R
  refine ⟨n, hcount, ?_⟩
  have hn : 0 < n := (pow_pos (by omega : 0 < m) _).trans_le hlo
  exact log_le_of_bounded (by omega) (by omega) hn hhi

/-- For every `k ≥ 2`, infinitely many `n` have more than `c log n` ordered
positive representations, for some `c > 0`. This is a logarithmic bound,
not the positive-power bound in the full conjecture. -/
theorem representationCount_logarithmic_infinite (k : ℕ) (hk : 2 ≤ k) :
    ∃ c > (0 : ℝ),
      {n : ℕ | c * Real.log (n : ℝ) < (representationCount k n : ℝ)}.Infinite := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  let m := (d + 2) ^ (d + 2) + 1
  have hm : 1 < m := by
    have : 0 < (d + 2) ^ (d + 2) := by positivity
    dsimp [m]
    omega
  have hkm : (d + 2).Coprime m := by
    dsimp [m]
    apply (Nat.coprime_add_iff_right (dvd_pow_self (d + 2) (by omega))).mpr
    simp
  let b : Fin (d + 1) → ℕ := Fin.cons (d + 2) (fun _ ↦ 0)
  have hb : ∀ i, b i < m := by
    intro i
    refine Fin.cases ?_ (fun _ ↦ ?_) i
    · change d + 2 < (d + 2) ^ (d + 2) + 1
      exact Nat.lt_succ_of_le (Nat.le_self_pow (by omega) _)
    · change 0 < m
      omega
  have hseed : m ∣ 1 + ∑ i, b i ^ (d + 2) := by
    have hs : ∑ i, b i ^ (d + 2) = (d + 2) ^ (d + 2) := by
      simp [b, Fin.sum_univ_succ]
    rw [hs, add_comm 1]
  exact logarithmic_of_seed hm hkm b hb hseed

/-- The all-`k` logarithmic conclusion, using the original representation count. -/
theorem all_k_logarithmic :
    ∀ k : ℕ, 2 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | c * Real.log (n : ℝ) < (representationCount k n : ℝ)}.Infinite := by
  intro k hk
  exact representationCount_logarithmic_infinite k hk

end Erdos322Logarithmic
