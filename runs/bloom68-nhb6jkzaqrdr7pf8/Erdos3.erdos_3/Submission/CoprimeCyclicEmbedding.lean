import Submission.DyadicReduction

/-!
# Coprime Cyclic Group Embedding (`ZMod N`) for `k`-AP-Free Subsets of `[0, 2^m)`

Given a subset `S ⊆ Finset.range M` (with `M = 2^m`), we embed `S` into `ZMod N` where
`N = (k - 1)! * M + 1`. Since `N ≥ 2 * M` (for `k ≥ 3` and `M ≥ 1`), any non-trivial `k`-AP in the
image of `S` inside `ZMod N` lifts to a genuine positive-step `k`-AP in `S ⊆ ℕ` without wrap-around,
and every step multiplier `1 ≤ r < k` is coprime to `N` (hence a unit in `ZMod N`).
-/

namespace Erdos3

open scoped BigOperators

/-- A subset `A : Finset (ZMod N)` contains a non-trivial `k`-term arithmetic progression if
there exist `a, d : ZMod N` with `d ≠ 0` such that `a + n * d ∈ A` for all `n < k`. -/
def HasNonTrivialAP {N : ℕ} (A : Finset (ZMod N)) (k : ℕ) : Prop :=
  ∃ a d : ZMod N, d ≠ 0 ∧ ∀ n < k, a + (n : ZMod N) * d ∈ A

/-- Embed a finite subset `S : Finset ℕ` into `ZMod N` via `Nat.cast`. -/
def embedMod (N : ℕ) (S : Finset ℕ) : Finset (ZMod N) :=
  S.image (fun x : ℕ ↦ (x : ZMod N))

lemma card_embedMod_eq_of_subset_range {N M : ℕ} [NeZero N] (hMN : M ≤ N)
    {S : Finset ℕ} (hS : S ⊆ Finset.range M) :
    (embedMod N S).card = S.card := by
  rw [embedMod, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  have hxM : x < N := lt_of_lt_of_le (Finset.mem_range.mp (hS hx)) hMN
  have hyM : y < N := lt_of_lt_of_le (Finset.mem_range.mp (hS hy)) hMN
  have hval := congrArg ZMod.val hxy
  rwa [ZMod.val_natCast_of_lt hxM, ZMod.val_natCast_of_lt hyM] at hval

/-- If a sequence `x : ℕ → ℕ` satisfies the 3-term arithmetic progression identity
`x (n + 2) + x n = 2 * x (n + 1)` for all `n + 2 < k`, then either `x 0 ≤ x 1` and
`x n = x 0 + n * (x 1 - x 0)` for all `n < k`, or `x 1 ≤ x 0` and
`x n + n * (x 0 - x 1) = x 0` for all `n < k`. -/
lemma nat_ap_of_three_term_rel {k : ℕ} (x : ℕ → ℕ)
    (hrel : ∀ n, n + 2 < k → x (n + 2) + x n = 2 * x (n + 1)) :
    (x 0 ≤ x 1 ∧ ∀ n < k, x n = x 0 + n * (x 1 - x 0)) ∨
    (x 1 ≤ x 0 ∧ ∀ n < k, x n + n * (x 0 - x 1) = x 0) := by
  by_cases h01 : x 0 ≤ x 1
  · left
    refine ⟨h01, ?_⟩
    intro n hn
    induction' n using Nat.strong_induction_on with n ih
    rcases n with _ | _ | n
    · omega
    · simp
      omega
    · change x (n + 2) = x 0 + (n + 2) * (x 1 - x 0)
      have hrec := hrel n hn
      have ih0 := ih n (by omega) (by omega)
      have ih1 := ih (n + 1) (by omega) (by omega)
      have hmul1 : (n + 1) * (x 1 - x 0) = n * (x 1 - x 0) + (x 1 - x 0) := by ring
      have hmul2 : (n + 2) * (x 1 - x 0) = n * (x 1 - x 0) + 2 * (x 1 - x 0) := by ring
      omega
  · right
    have h10 : x 1 ≤ x 0 := by omega
    refine ⟨h10, ?_⟩
    intro n hn
    induction' n using Nat.strong_induction_on with n ih
    rcases n with _ | _ | n
    · simp
    · simp
      omega
    · change x (n + 2) + (n + 2) * (x 0 - x 1) = x 0
      have hrec := hrel n hn
      have ih0 := ih n (by omega) (by omega)
      have ih1 := ih (n + 1) (by omega) (by omega)
      have hmul1 : (n + 1) * (x 0 - x 1) = n * (x 0 - x 1) + (x 0 - x 1) := by ring
      have hmul2 : (n + 2) * (x 0 - x 1) = n * (x 0 - x 1) + 2 * (x 0 - x 1) := by ring
      omega

/-- For any `N ≥ 2 * M` and `S ⊆ Finset.range M`, any non-trivial `k`-AP (`k ≥ 2`) in
`embedMod N S` lifts to a positive-step `k`-AP in `S`. -/
theorem hasPosAP_of_hasNonTrivialAP_embedMod {N M k : ℕ} [NeZero N]
    (hk : 2 ≤ k) (hMN : 2 * M ≤ N) {S : Finset ℕ} (hS : S ⊆ Finset.range M)
    (hap : HasNonTrivialAP (embedMod N S) k) :
    HasPosAP (S : Set ℕ) k := by
  rcases hap with ⟨a, d, hd, hmem⟩
  let x : ℕ → ℕ := fun n ↦ (a + (n : ZMod N) * d).val
  have hxS : ∀ n < k, x n ∈ S := by
    intro n hn
    have h := hmem n hn
    simp only [embedMod, Finset.mem_image] at h
    rcases h with ⟨y, hyS, hy_eq⟩
    have hyM : y < N := by
      have := Finset.mem_range.mp (hS hyS)
      omega
    have hval : y = x n := by
      simpa [x, ZMod.val_natCast_of_lt hyM] using congrArg ZMod.val hy_eq
    rwa [← hval]
  have hxM : ∀ n < k, x n < M := fun n hn ↦ Finset.mem_range.mp (hS (hxS n hn))
  have hx_cast : ∀ n, (x n : ZMod N) = a + (n : ZMod N) * d := fun n ↦ ZMod.natCast_zmod_val _
  have hrel : ∀ n, n + 2 < k → x (n + 2) + x n = 2 * x (n + 1) := by
    intro n hn
    have hcast : ((x (n + 2) + x n : ℕ) : ZMod N) = ((2 * x (n + 1) : ℕ) : ZMod N) := by
      push_cast
      rw [hx_cast (n + 2), hx_cast n, hx_cast (n + 1)]
      push_cast
      ring
    have hlt1 : x (n + 2) + x n < N := by
      have := hxM (n + 2) hn
      have := hxM n (by omega)
      omega
    have hlt2 : 2 * x (n + 1) < N := by
      have := hxM (n + 1) (by omega)
      omega
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
  have h01_ne : x 0 ≠ x 1 := by
    intro heq
    apply hd
    have hcast := congrArg (fun m : ℕ ↦ (m : ZMod N)) heq
    rw [hx_cast 0, hx_cast 1] at hcast
    simpa using hcast.symm
  rcases nat_ap_of_three_term_rel x hrel with ⟨h01, hform⟩ | ⟨h10, hform⟩
  · refine ⟨x 0, x 1 - x 0, by omega, fun n hn ↦ ?_⟩
    rw [← hform n hn]
    exact hxS n hn
  · refine ⟨x (k - 1), x 0 - x 1, by omega, fun n hn ↦ ?_⟩
    have hkn : k - 1 - n < k := by omega
    have h1 := hform (k - 1) (by omega)
    have h2 := hform (k - 1 - n) hkn
    have h3 : (k - 1) * (x 0 - x 1) = (k - 1 - n) * (x 0 - x 1) + n * (x 0 - x 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have heq : x (k - 1) + n * (x 0 - x 1) = x (k - 1 - n) := by omega
    rw [heq]
    exact hxS (k - 1 - n) hkn

/-- The canonical coprime cyclic modulus `N = (k - 1)! * 2^m + 1`. -/
def cyclicModulus (k m : ℕ) : ℕ :=
  (k - 1).factorial * 2 ^ m + 1

instance instNeZeroCyclicModulus (k m : ℕ) : NeZero (cyclicModulus k m) :=
  ⟨by rw [cyclicModulus]; positivity⟩

lemma two_mul_pow_le_cyclicModulus {k m : ℕ} (hk : 3 ≤ k) :
    2 * 2 ^ m ≤ cyclicModulus k m := by
  rw [cyclicModulus]
  have hfact : 2 ≤ (k - 1).factorial := by
    have h2 : 2 ≤ k - 1 := by omega
    exact Nat.factorial_le h2
  nlinarith [Nat.one_le_two_pow (n := m)]

lemma coprime_cyclicModulus {k m r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k) :
    Nat.Coprime r (cyclicModulus k m) := by
  rw [cyclicModulus]
  have hdvd : r ∣ (k - 1).factorial := Nat.dvd_factorial hr1 (by omega)
  rcases hdvd with ⟨c, hc⟩
  have h_eq : (k - 1).factorial * 2 ^ m + 1 = 1 + (c * 2 ^ m) * r := by
    rw [hc]
    ring
  rw [h_eq, Nat.coprime_add_mul_right_right]
  exact Nat.coprime_one_right r

lemma isUnit_cast_cyclicModulus {k m r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k) :
    IsUnit (r : ZMod (cyclicModulus k m)) :=
  (ZMod.isUnit_iff_coprime r (cyclicModulus k m)).mpr (coprime_cyclicModulus hr1 hrk)

lemma dyadic_density_le_cyclicModulus_density {k m : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range (2 ^ m)) :
    (S.card : ℝ) / (2 ^ m : ℝ) ≤
      (((k - 1).factorial + 1 : ℕ) : ℝ) *
        (((embedMod (cyclicModulus k m) S).card : ℝ) / (cyclicModulus k m : ℝ)) := by
  have hle : 2 ^ m ≤ cyclicModulus k m := by
    rw [cyclicModulus]
    have hpos : 1 ≤ (k - 1).factorial := Nat.factorial_pos (k - 1)
    nlinarith [Nat.one_le_two_pow (n := m)]
  rw [card_embedMod_eq_of_subset_range hle hS]
  have hN_le : (cyclicModulus k m : ℝ) ≤ (((k - 1).factorial + 1 : ℕ) : ℝ) * (2 ^ m : ℝ) := by
    have h1 : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_two_pow
    have hnat : cyclicModulus k m ≤ ((k - 1).factorial + 1) * 2 ^ m := by
      rw [cyclicModulus, Nat.add_mul, Nat.one_mul]
      omega
    exact_mod_cast hnat
  have hN_pos : (0 : ℝ) < (cyclicModulus k m : ℝ) := by
    rw [cyclicModulus]
    positivity
  have hpow_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  rw [ ← mul_div_assoc, le_div_iff₀ hN_pos, div_mul_eq_mul_div, div_le_iff₀ hpow_pos]
  calc
    (S.card : ℝ) * (cyclicModulus k m : ℝ)
      ≤ (S.card : ℝ) * ((((k - 1).factorial + 1 : ℕ) : ℝ) * (2 ^ m : ℝ)) := by gcongr
    _ = (((k - 1).factorial + 1 : ℕ) : ℝ) * (S.card : ℝ) * (2 ^ m : ℝ) := by ring

/-- Reduction of `erdos_3` to a summable density bound for `k`-AP-free subsets of
`ZMod (cyclicModulus k m)` for infinitely many `k ≥ 3`. -/
theorem erdos_3_of_frequently_cyclicModulus_summable_bound
    (h : ∃ᶠ k : ℕ in Filter.atTop, 3 ≤ k ∧ ∃ b : ℕ → ℝ, (∀ m, 0 ≤ b m) ∧ Summable b ∧
      ∀ (m : ℕ) (A : Finset (ZMod (cyclicModulus k m))),
        ¬ HasNonTrivialAP A k → ((A.card : ℝ) / (cyclicModulus k m : ℝ)) ≤ b m) :
    ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k := by
  apply erdos_3_of_frequently_summable_bound
  refine h.mono fun k ⟨hk, b, hb_nonneg, hb_sum, hbound⟩ ↦ ?_
  let C : ℝ := (((k - 1).factorial + 1 : ℕ) : ℝ)
  refine ⟨fun m ↦ C * b m, fun m ↦ mul_nonneg (by positivity) (hb_nonneg m),
    hb_sum.mul_left C, fun m S hS hno ↦ ?_⟩
  have hno_mod : ¬ HasNonTrivialAP (embedMod (cyclicModulus k m) S) k := by
    intro hap
    exact hno (hasPosAP_of_hasNonTrivialAP_embedMod (by omega)
      (two_mul_pow_le_cyclicModulus hk) hS hap)
  calc
    (S.card : ℝ) / (2 ^ m : ℝ)
      ≤ C * (((embedMod (cyclicModulus k m) S).card : ℝ) / (cyclicModulus k m : ℝ)) :=
        dyadic_density_le_cyclicModulus_density hS
    _ ≤ C * b m := mul_le_mul_of_nonneg_left (hbound m _ hno_mod) (by positivity)

end Erdos3
