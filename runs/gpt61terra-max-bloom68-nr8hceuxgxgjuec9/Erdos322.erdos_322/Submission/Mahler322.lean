import Submission.Spec

/-!
# Mahler's three-cube construction for Erdős 322

This file uses only `representationCount` from the specification.  In particular it is a partial result for k = 3,
not a proof for all k ≥ 3.
-/

open Finset
open scoped BigOperators
namespace Mahler322

/-- The bases from Mahler's identity, with v = 3t. -/
def base (t u : ℕ) : Fin 3 → ℕ :=
  ![9 * u ^ 4, 9 * u * (9 * t ^ 3 - u ^ 3), 27 * t * (3 * t ^ 3 - u ^ 3)]

lemma mahler_identity (t u : ℕ) (hu : u ≤ t) :
    ∑ i : Fin 3, base t u i ^ 3 = (3 * t) ^ 12 := by
  have hp : u ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left hu 3
  have h9 : u ^ 3 ≤ 9 * t ^ 3 := by omega
  have h3 : u ^ 3 ≤ 3 * t ^ 3 := by omega
  have h : (((9 * u ^ 4) ^ 3 + (9 * u * (9 * t ^ 3 - u ^ 3)) ^ 3 +
      (27 * t * (3 * t ^ 3 - u ^ 3)) ^ 3 : ℕ) : ℤ) = (((3 * t) ^ 12 : ℕ) : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub h9, Nat.cast_sub h3]
    ring
  have hnat : (9 * u ^ 4) ^ 3 + (9 * u * (9 * t ^ 3 - u ^ 3)) ^ 3 +
      (27 * t * (3 * t ^ 3 - u ^ 3)) ^ 3 = (3 * t) ^ 12 := by exact_mod_cast h
  simpa [base, Fin.sum_univ_three] using hnat

lemma mahler_positive (t u : ℕ) (hup : 0 < u) (hu : u ≤ t) :
    ∀ i : Fin 3, 0 < base t u i := by
  have ht : 0 < t := lt_of_lt_of_le hup hu
  have hp : u ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left hu 3
  have hpu : 0 < u ^ 3 := pow_pos hup _
  have h9 : 0 < 9 * t ^ 3 - u ^ 3 := by omega
  have h3 : 0 < 3 * t ^ 3 - u ^ 3 := by omega
  intro i
  fin_cases i
  · change 0 < 9 * u ^ 4
    positivity
  · change 0 < 9 * u * (9 * t ^ 3 - u ^ 3)
    exact Nat.mul_pos (by positivity) h9
  · change 0 < 27 * t * (3 * t ^ 3 - u ^ 3)
    exact Nat.mul_pos (by positivity) h3

lemma mahler_bound (t u : ℕ) (hu : u ≤ t) (i : Fin 3) :
    base t u i ≤ (3 * t) ^ 12 := by
  calc
    base t u i ≤ base t u i ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
    _ ≤ ∑ j : Fin 3, base t u j ^ 3 :=
      Finset.single_le_sum (f := fun j : Fin 3 ↦ base t u j ^ 3)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = _ := mahler_identity t u hu

/-- At least t distinct positive ordered representations for n = (3t)^12. -/
theorem count_ge_t (t : ℕ) :
    t ≤ Erdos322.representationCount 3 ((3 * t) ^ 12) := by
  classical
  let n := (3 * t) ^ 12
  let S : Finset (Fin 3 → Fin (n + 1)) :=
    Finset.univ.filter (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 3 = n)
  let f : Fin t → (Fin 3 → Fin (n + 1)) := fun u i ↦
    ⟨base t (u.val + 1) i, Nat.lt_succ_of_le (mahler_bound t (u.val + 1) (by omega) i)⟩
  have hcard : (Finset.univ : Finset (Fin t)).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn f
    · intro u hu
      change f u ∈ S
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro i
        change 0 < base t (u.val + 1) i
        exact mahler_positive t _ (by omega) (by omega) i
      · change (∑ i : Fin 3, base t (u.val + 1) i ^ 3) = n
        exact mahler_identity t _ (by omega)
    · intro u hu v hv heq
      have hv : 9 * (u.val + 1) ^ 4 = 9 * (v.val + 1) ^ 4 := by
        have h0 := congrArg (fun a : Fin 3 → Fin (n + 1) ↦ (a 0 : ℕ)) heq
        simpa [f, base] using h0
      have hp : (u.val + 1) ^ 4 = (v.val + 1) ^ 4 := by omega
      have huv := Nat.pow_left_injective (by decide : 4 ≠ 0) hp
      apply Fin.ext
      omega
  simpa [Erdos322.representationCount, n, S] using hcard

/-- Every exponent below 1/12 would work eventually; 1/24 is explicit. -/
lemma witness_lt (t : ℕ) (ht : 4 ≤ t) :
    (((3 * t) ^ 12 : ℕ) : ℝ) ^ ((1 : ℝ) / 24) < (t : ℝ) := by
  have hroot : (((3 * t) ^ 12 : ℕ) : ℝ) ^ ((1 : ℝ) / 24) =
      Real.sqrt (3 * (t : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    push_cast
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 3 * (t : ℝ)) 12]
    norm_num
  rw [hroot]
  apply (Real.sqrt_lt (by positivity) (by positivity)).2
  have htt : (4 : ℝ) ≤ t := by exact_mod_cast ht
  nlinarith

/-- The k=3 instance of Erdős 322, independent of the conjecture. -/
theorem cubic_case :
    ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < Erdos322.representationCount 3 n}.Infinite := by
  refine ⟨(1 : ℝ) / 24, by norm_num, ?_⟩
  let f : ℕ → ℕ := fun t ↦ (3 * (t + 4)) ^ 12
  have hf : Function.Injective f := by
    intro a b hab
    have hmul : 3 * (a + 4) = 3 * (b + 4) :=
      Nat.pow_left_injective (by decide : 12 ≠ 0) hab
    omega
  apply Set.Infinite.mono ?_ (Set.infinite_range_of_injective hf)
  intro n hn
  obtain ⟨t, rfl⟩ := hn
  change (((3 * (t + 4)) ^ 12 : ℕ) : ℝ) ^ ((1 : ℝ) / 24) <
    Erdos322.representationCount 3 ((3 * (t + 4)) ^ 12)
  exact lt_of_lt_of_le (witness_lt (t + 4) (by omega)) (by exact_mod_cast count_ge_t (t + 4))

/-- The bases are strictly increasing if the parameter is at most two thirds of t. -/
lemma base_strict (t u : ℕ) (hup : 0 < u) (h3u : 3 * u ≤ 2 * t) :
    base t u 0 < base t u 1 ∧ base t u 1 < base t u 2 := by
  have hu : u ≤ t := by omega
  have ht : 0 < t := by omega
  have hp : u ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left hu 3
  have hpu : 0 < u ^ 3 := pow_pos hup _
  have h8 : 8 * u ^ 3 ≤ 9 * t ^ 3 - u ^ 3 := by omega
  have h2 : 2 * t ^ 3 ≤ 3 * t ^ 3 - u ^ 3 := by omega
  have hsub : 9 * t ^ 3 - u ^ 3 < 9 * t ^ 3 :=
    Nat.sub_lt (by positivity) hpu
  have h01 : 9 * u ^ 4 < 9 * u * (9 * t ^ 3 - u ^ 3) := by
    have hleft : 9 * u * (8 * u ^ 3) ≤ 9 * u * (9 * t ^ 3 - u ^ 3) :=
      Nat.mul_le_mul_left _ h8
    have hup4 : 0 < u ^ 4 := pow_pos hup _
    nlinarith
  have hb : 9 * u * (9 * t ^ 3 - u ^ 3) < 81 * u * t ^ 3 := by
    have hm := (Nat.mul_lt_mul_left (by positivity : 0 < 9 * u)).mpr hsub
    nlinarith
  have hm : 81 * u * t ^ 3 ≤ 54 * t ^ 4 := by
    have hh := Nat.mul_le_mul_left (27 * t ^ 3) h3u
    nlinarith
  have hc : 54 * t ^ 4 ≤ 27 * t * (3 * t ^ 3 - u ^ 3) := by
    have hh := Nat.mul_le_mul_left (27 * t) h2
    nlinarith
  constructor
  · exact h01
  · exact hb.trans_le (hm.trans hc)

lemma base_le_all (t u : ℕ) (hup : 0 < u) (h3u : 3 * u ≤ 2 * t) (i : Fin 3) :
    base t u 0 ≤ base t u i := by
  have h := base_strict t u hup h3u
  fin_cases i
  · rfl
  · exact h.1.le
  · exact (h.1.trans h.2).le

lemma base_injective (t u : ℕ) (hup : 0 < u) (h3u : 3 * u ≤ 2 * t) :
    Function.Injective (base t u) := by
  have h := base_strict t u hup h3u
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

/-- Ordered tuples let us use all six permutations of each strictly increasing triple. -/
theorem count_ge_six_m (t m : ℕ) (hmpos : 0 < m) (hm : 3 * m ≤ 2 * t) :
    6 * m ≤ Erdos322.representationCount 3 ((3 * t) ^ 12) := by
  classical
  have hmt : m ≤ t := by omega
  let n := (3 * t) ^ 12
  let S : Finset (Fin 3 → Fin (n + 1)) :=
    Finset.univ.filter (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 3 = n)
  let f : Fin m × Equiv.Perm (Fin 3) → (Fin 3 → Fin (n + 1)) := fun p i ↦
    ⟨base t (p.1.val + 1) (p.2 i),
      Nat.lt_succ_of_le (mahler_bound t (p.1.val + 1) (by omega) (p.2 i))⟩
  have hcard : (Finset.univ : Finset (Fin m × Equiv.Perm (Fin 3))).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      change f p ∈ S
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro i
        change 0 < base t (p.1.val + 1) (p.2 i)
        exact mahler_positive t _ (by omega) (by omega) _
      · change (∑ i : Fin 3, base t (p.1.val + 1) (p.2 i) ^ 3) = n
        rw [Equiv.sum_comp p.2 (fun i ↦ base t (p.1.val + 1) i ^ 3)]
        exact mahler_identity t _ (by omega)
    · intro p hp q hq heq
      have hp3 : 3 * (p.1.val + 1) ≤ 2 * t := by omega
      have hq3 : 3 * (q.1.val + 1) ≤ 2 * t := by omega
      have hle1 : base t (p.1.val + 1) 0 ≤ base t (q.1.val + 1) 0 := by
        have hh := base_le_all t (p.1.val + 1) (by omega) hp3 (p.2 (q.2.symm 0))
        have hv := congrArg (fun a : Fin 3 → Fin (n + 1) ↦ (a (q.2.symm 0) : ℕ)) heq
        simp only [f, Equiv.apply_symm_apply] at hv
        omega
      have hle2 : base t (q.1.val + 1) 0 ≤ base t (p.1.val + 1) 0 := by
        have hh := base_le_all t (q.1.val + 1) (by omega) hq3 (q.2 (p.2.symm 0))
        have hv := congrArg (fun a : Fin 3 → Fin (n + 1) ↦ (a (p.2.symm 0) : ℕ)) heq
        simp only [f, Equiv.apply_symm_apply] at hv
        omega
      have hzero : 9 * (p.1.val + 1) ^ 4 = 9 * (q.1.val + 1) ^ 4 := by
        simpa [base] using (Nat.le_antisymm hle1 hle2)
      have hpow : (p.1.val + 1) ^ 4 = (q.1.val + 1) ^ 4 := by omega
      have hfirst : p.1 = q.1 := by
        apply Fin.ext
        have hsucc := Nat.pow_left_injective (by decide : 4 ≠ 0) hpow
        omega
      apply Prod.ext hfirst
      apply Equiv.ext
      intro i
      apply base_injective t (p.1.val + 1) (by omega) hp3
      have hv := congrArg (fun a : Fin 3 → Fin (n + 1) ↦ (a i : ℕ)) heq
      simpa only [f, ← hfirst] using hv
  simpa [Erdos322.representationCount, n, S, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fin, Nat.factorial, mul_comm] using hcard

/-- In particular, at least 12s representations of `(9s)^12`. -/
theorem count_ge_twelve_s (s : ℕ) (hs : 0 < s) :
    12 * s ≤ Erdos322.representationCount 3 ((9 * s) ^ 12) := by
  have h := count_ge_six_m (3 * s) (2 * s) (by omega) (by omega)
  simpa only [← Nat.mul_assoc, show 6 * 2 = 12 by decide, show 3 * 3 = 9 by decide] using h

lemma exact_twelfth_root (s : ℕ) :
    (((9 * s) ^ 12 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) = 9 * (s : ℝ) := by
  push_cast
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 9 * (s : ℝ)) 12]
  norm_num

/-- This is the concrete strict inequality required by the specification. -/
theorem explicit_witness (s : ℕ) (hs : 0 < s) :
    ((((9 * s) ^ 12 : ℕ) : ℝ) ^ ((1 : ℝ) / 12)) <
      Erdos322.representationCount 3 ((9 * s) ^ 12) := by
  rw [exact_twelfth_root]
  have hcount := count_ge_twelve_s s hs
  have hcountR : 12 * (s : ℝ) ≤
      Erdos322.representationCount 3 ((9 * s) ^ 12) := by exact_mod_cast hcount
  have hpos : 0 < (s : ℝ) := by exact_mod_cast hs
  calc
    9 * (s : ℝ) < 12 * (s : ℝ) := by linarith only [hpos]
    _ ≤ _ := hcountR

/-- Mahler's construction with permutations meets the strict bound at c = 1/12. -/
theorem cubic_witness_infinite :
    {n : ℕ | (n : ℝ) ^ ((1 : ℝ) / 12) < Erdos322.representationCount 3 n}.Infinite := by
  let f : ℕ → ℕ := fun t ↦ (9 * (t + 1)) ^ 12
  have hf : Function.Injective f := by
    intro a b hab
    have hmul : 9 * (a + 1) = 9 * (b + 1) :=
      Nat.pow_left_injective (by decide : 12 ≠ 0) hab
    omega
  apply Set.Infinite.mono ?_ (Set.infinite_range_of_injective hf)
  intro n hn
  obtain ⟨t, rfl⟩ := hn
  exact explicit_witness (t + 1) (by omega)

/-- The quantified k=3 instance of Erdős 322. -/
theorem cubic_case_strong :
    ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < Erdos322.representationCount 3 n}.Infinite :=
  ⟨(1 : ℝ) / 12, by norm_num, cubic_witness_infinite⟩


end Mahler322
