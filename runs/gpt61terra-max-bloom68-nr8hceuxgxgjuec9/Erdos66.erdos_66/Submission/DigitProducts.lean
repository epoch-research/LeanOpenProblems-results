import Submission.Necessary

/-!
# Block products and the representation function

A block product consists of independently chosen lower digits, smaller than the
block size, and upper digits.  At sums congruent to `M - 1` modulo `M`, there
is no carry from the lower block.  We use this to rule out a nonzero Erdős 66
limit for a set admitting arbitrarily large independent blocks.
-/

namespace Erdos66

open Filter AdditiveCombinatorics
open scoped Topology BigOperators

/-- The independent product of a lower block `B` and an upper block `D`. -/
def blockProduct (M : ℕ) (B D : Set ℕ) : Set ℕ :=
  {n | ∃ b ∈ B, ∃ d ∈ D, n = b + M * d}

/-- An `M`-block product has lower digits in `[0,M)` and permits a zero
upper block.  The factors are allowed to depend on `M`. -/
def IsBlockProduct (M : ℕ) (A : Set ℕ) : Prop :=
  2 ≤ M ∧ ∃ B D : Set ℕ, B ⊆ Set.Iio M ∧ 0 ∈ D ∧ A = blockProduct M B D

/-- The finite set of ordered representations of `n` by elements of `A`. -/
noncomputable def representations (A : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.HasAntidiagonal.antidiagonal n).filter
    (fun p : ℕ × ℕ ↦ p.1 ∈ A ∧ p.2 ∈ A)

@[simp] theorem mem_representations (A : Set ℕ) (n : ℕ) (p : ℕ × ℕ) :
    p ∈ representations A n ↔ p.1 + p.2 = n ∧ p.1 ∈ A ∧ p.2 ∈ A := by
  classical
  simp [representations]

theorem card_representations (A : Set ℕ) (n : ℕ) :
    (representations A n).card = sumRep A n := by
  classical
  rw [sumRep_def]
  rfl

/-- Reduction modulo `M` and division by `M` recover the two independent
blocks uniquely. -/
theorem blockProduct_components {M : ℕ} {B D : Set ℕ}
    (hM : 0 < M) (hB : B ⊆ Set.Iio M) {n : ℕ}
    (hn : n ∈ blockProduct M B D) : n % M ∈ B ∧ n / M ∈ D := by
  rcases hn with ⟨b, hb, d, hd, rfl⟩
  have hbM : b < M := hB hb
  constructor
  · simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbM] using hb
  · simpa [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hbM] using hd

/-- A lower-block sum congruent to `M - 1` cannot carry, since it is at most
`2M - 2`. -/
theorem no_carry_at_block_end {M k b₁ b₂ d₁ d₂ : ℕ}
    (hM : 0 < M) (hb₁ : b₁ < M) (hb₂ : b₂ < M)
    (hsum : (b₁ + M * d₁) + (b₂ + M * d₂) = M * k + (M - 1)) :
    b₁ + b₂ = M - 1 ∧ d₁ + d₂ = k := by
  have htotal : (b₁ + b₂) + M * (d₁ + d₂) = (M - 1) + M * k := by
    calc
      (b₁ + b₂) + M * (d₁ + d₂) = (b₁ + M * d₁) + (b₂ + M * d₂) := by ring
      _ = M * k + (M - 1) := hsum
      _ = (M - 1) + M * k := by omega
  have hmod : (b₁ + b₂) % M = M - 1 := by
    have hh := congrArg (fun n : ℕ ↦ n % M) htotal
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show M - 1 < M by omega)] using hh
  have hlow : b₁ + b₂ = M - 1 := by
    by_cases hlt : b₁ + b₂ < M
    · simpa only [Nat.mod_eq_of_lt hlt] using hmod
    · have hge : M ≤ b₁ + b₂ := by omega
      have hlt' : b₁ + b₂ - M < M := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt'] at hmod
      omega
  have hmul : M * (d₁ + d₂) = M * k := by rw [hlow] at htotal; omega
  exact ⟨hlow, Nat.eq_of_mul_eq_mul_left hM hmul⟩

/-- Exact factorization at the end of any block.  Ordered representations
of the whole number correspond bijectively to a pair of ordered lower and
upper-block representations. -/
theorem sumRep_blockProduct_end (M k : ℕ) (B D : Set ℕ)
    (hM : 0 < M) (hB : B ⊆ Set.Iio M) :
    sumRep (blockProduct M B D) (M * k + (M - 1)) =
      sumRep B (M - 1) * sumRep D k := by
  classical
  let s := representations (blockProduct M B D) (M * k + (M - 1))
  let t := (representations B (M - 1)).product (representations D k)
  have hcard : s.card = t.card := by
    apply Finset.card_nbij'
      (fun p : ℕ × ℕ ↦ ((p.1 % M, p.2 % M), (p.1 / M, p.2 / M)))
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦
        (q.1.1 + M * q.2.1, q.1.2 + M * q.2.2))
    · intro ⟨x, y⟩ hp
      simp only [Finset.mem_coe, s, mem_representations] at hp
      simp only [Finset.mem_coe, t, Finset.product_eq_sprod, Finset.mem_product, mem_representations]
      obtain ⟨hxs, hxd⟩ := blockProduct_components hM hB hp.2.1
      obtain ⟨hys, hyd⟩ := blockProduct_components hM hB hp.2.2
      have hsum : (x % M + M * (x / M)) + (y % M + M * (y / M)) =
          M * k + (M - 1) := by
        rw [Nat.mod_add_div, Nat.mod_add_div]
        exact hp.1
      have hsplit := no_carry_at_block_end hM (Nat.mod_lt x hM) (Nat.mod_lt y hM) hsum
      exact ⟨⟨hsplit.1, hxs, hys⟩, ⟨hsplit.2, hxd, hyd⟩⟩
    · intro ⟨⟨b₁, b₂⟩, ⟨d₁, d₂⟩⟩ hq
      simp only [Finset.mem_coe, t, Finset.product_eq_sprod, Finset.mem_product, mem_representations] at hq
      simp only [Finset.mem_coe, s, mem_representations]
      rcases hq with ⟨⟨hbs, hb₁, hb₂⟩, ⟨hds, hd₁, hd₂⟩⟩
      refine ⟨?_, ⟨b₁, hb₁, d₁, hd₁, rfl⟩, ⟨b₂, hb₂, d₂, hd₂, rfl⟩⟩
      calc
        (b₁ + M * d₁) + (b₂ + M * d₂) = (b₁ + b₂) + M * (d₁ + d₂) := by ring
        _ = M * k + (M - 1) := by rw [hbs, hds]; omega
    · intro ⟨x, y⟩ hp
      simp only
      exact Prod.ext (Nat.mod_add_div x M) (Nat.mod_add_div y M)
    · intro ⟨⟨b₁, b₂⟩, ⟨d₁, d₂⟩⟩ hq
      simp only [Finset.mem_coe, t, Finset.product_eq_sprod, Finset.mem_product, mem_representations] at hq
      have hb₁ : b₁ < M := hB hq.1.2.1
      have hb₂ : b₂ < M := hB hq.1.2.2
      simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hM,
        Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂,
        Nat.div_eq_of_lt hb₁, Nat.div_eq_of_lt hb₂]
  simpa only [s, t, Finset.product_eq_sprod, Finset.card_product, card_representations] using hcard

/-- The unique ordered representation of zero is `(0,0)`. -/
theorem sumRep_zero_of_mem (D : Set ℕ) (h0 : 0 ∈ D) : sumRep D 0 = 1 := by
  classical
  have hs : representations D 0 = {(0, 0)} := by
    ext ⟨a, b⟩
    simp only [mem_representations, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, _, _⟩
      omega
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, h0, h0⟩
  rw [← card_representations, hs]
  simp

open scoped Classical in
/-- The ordered representations of `1` are `(0,1)` and `(1,0)`. -/
theorem sumRep_one_of_zero_mem (D : Set ℕ) (h0 : 0 ∈ D) :
    sumRep D 1 = 2 * (if 1 ∈ D then 1 else 0) := by
  classical
  have hs : representations D 1 = if 1 ∈ D then {(0, 1), (1, 0)} else ∅ := by
    ext ⟨a, b⟩
    simp only [mem_representations]
    split_ifs with h1
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, ha, hb⟩
        omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨rfl, h0, h1⟩
        · exact ⟨rfl, h1, h0⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hab, ha, hb⟩
      have hor : a = 1 ∨ b = 1 := by omega
      rcases hor with rfl | rfl <;> contradiction
  rw [← card_representations, hs]
  split_ifs <;> simp

/-- Exact count at `M - 1`: only the zero upper blocks can contribute. -/
theorem sumRep_blockProduct_pred (M : ℕ) (B D : Set ℕ)
    (hM : 2 ≤ M) (hB : B ⊆ Set.Iio M) (h0 : 0 ∈ D) :
    sumRep (blockProduct M B D) (M - 1) = sumRep B (M - 1) := by
  have h := sumRep_blockProduct_end M 0 B D (by omega) hB
  simpa only [Nat.mul_zero, Nat.zero_add, sumRep_zero_of_mem D h0, Nat.mul_one] using h

open scoped Classical in
/-- Exact count at `2M - 1`: the upper blocks must be `0` and `1` in one
of the two possible orders.  No lower-block carry occurs. -/
theorem sumRep_blockProduct_two_pred (M : ℕ) (B D : Set ℕ)
    (hM : 2 ≤ M) (hB : B ⊆ Set.Iio M) (h0 : 0 ∈ D) :
    sumRep (blockProduct M B D) (2 * M - 1) =
      2 * (if 1 ∈ D then 1 else 0) * sumRep B (M - 1) := by
  have h := sumRep_blockProduct_end M 1 B D (by omega) hB
  have hindex : M * 1 + (M - 1) = 2 * M - 1 := by omega
  rw [hindex, sumRep_one_of_zero_mem D h0] at h
  simpa only [Nat.mul_comm] using h

open scoped Classical in
/-- The witnesses of any abstract `M`-block product satisfy both exact
ordered-representation identities. -/
theorem IsBlockProduct.sumRep_identities {M : ℕ} {A : Set ℕ} (h : IsBlockProduct M A) :
    ∃ B D : Set ℕ, B ⊆ Set.Iio M ∧ 0 ∈ D ∧ A = blockProduct M B D ∧
      sumRep A (M - 1) = sumRep B (M - 1) ∧
      sumRep A (2 * M - 1) = 2 * (if 1 ∈ D then 1 else 0) * sumRep B (M - 1) := by
  rcases h with ⟨hM, B, D, hB, h0, hA⟩
  refine ⟨B, D, hB, h0, hA, ?_, ?_⟩
  · rw [hA]
    exact sumRep_blockProduct_pred M B D hM hB h0
  · rw [hA]
    exact sumRep_blockProduct_two_pred M B D hM hB h0

/-- Arbitrarily large block sizes, with the factors permitted to vary with the
block size. -/
def HasUnboundedBlockProducts (A : Set ℕ) : Prop :=
  ∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧ IsBlockProduct M A

/-- Every bounded set has arbitrarily large blocks, taking the set itself as
the lower factor and `{0}` as the upper factor. -/
theorem bounded_hasUnboundedBlockProducts (A : Set ℕ)
    (hbounded : ∃ K : ℕ, A ⊆ Set.Iio K) : HasUnboundedBlockProducts A := by
  obtain ⟨K, hK⟩ := hbounded
  intro N
  let M := N + K + 2
  have hM : 2 ≤ M := by dsimp [M]; omega
  refine ⟨M, by dsimp [M]; omega, hM, A, {0}, ?_, by simp, ?_⟩
  · intro b hb
    have hbK : b < K := hK hb
    change b < M
    dsimp [M]
    omega
  · ext n
    constructor
    · intro hn
      exact ⟨n, hn, 0, by simp, by simp⟩
    · rintro ⟨b, hb, d, hd, heq⟩
      have hd0 : d = 0 := by simpa using hd
      subst d
      simpa only [Nat.mul_zero, Nat.add_zero] using heq ▸ hb

/-- A nonzero Erdős 66 limit excludes *all* sufficiently large independent
blocks, not merely some subsequence of block sizes. -/
theorem sumRep_limit_forbids_large_blocks (A : Set ℕ) (c : ℝ)
    (hc : c ≠ 0)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∀ᶠ M : ℕ in atTop, ¬ IsBlockProduct M A := by
  have hcpos : 0 < c := sumRep_limit_pos A c hc h
  have hlow : 9 * c / 10 < c := by linarith
  have hhigh : c < 11 * c / 10 := by linarith
  have hbounds : ∀ᶠ n : ℕ in atTop,
      (9 * c / 10) * Real.log n ≤ (sumRep A n : ℝ) ∧
        (sumRep A n : ℝ) ≤ (11 * c / 10) * Real.log n := by
    filter_upwards [h.eventually (Ioo_mem_nhds hlow hhigh),
      eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    exact ⟨(le_div_iff₀ hlog).mp hn.1.le, (div_le_iff₀ hlog).mp hn.2.le⟩
  obtain ⟨N, hN⟩ := hbounds.exists_forall_of_atTop
  obtain ⟨P, hP⟩ := (sumRep_eventually_pos A c hc h).exists_forall_of_atTop
  have hloggrow : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := (hloggrow.eventually_ge_atTop (2 * Real.log 3)).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (N + P + K + 3)] with M hM hblock
  rcases hblock with ⟨hM2, B, D, hB, h0, hA⟩
  have hrep1 := sumRep_blockProduct_pred M B D hM2 hB h0
  have hrep2 := sumRep_blockProduct_two_pred M B D hM2 hB h0
  rw [← hA] at hrep1 hrep2
  have hpos : 0 < sumRep A (2 * M - 1) := hP _ (by omega)
  have h1 : 1 ∈ D := by
    by_contra h1
    simp only [if_neg h1, Nat.mul_zero, Nat.zero_mul] at hrep2
    omega
  rw [if_pos h1, Nat.mul_one, ← hrep1] at hrep2
  have htwice : (sumRep A (2 * M - 1) : ℝ) = 2 * (sumRep A (M - 1) : ℝ) := by
    exact_mod_cast hrep2
  have hbound1 := (hN (M - 1) (by omega)).1
  have hbound2 := (hN (2 * M - 1) (by omega)).2
  have hlogpos : 0 < Real.log ((M - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 2 ≤ M - 1 by omega))
  have hargpos : (0 : ℝ) < ((2 * M - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * M - 1 by omega)
  have hargle : ((2 * M - 1 : ℕ) : ℝ) ≤ ((3 * (M - 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * M - 1 ≤ 3 * (M - 1) by omega)
  have hmne : ((M - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show M - 1 ≠ 0 by omega)
  have hlogle := Real.log_le_log hargpos hargle
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hmne] at hlogle
  have hlarge := hK (M - 1) (by omega)
  have hlogratio : Real.log ((2 * M - 1 : ℕ) : ℝ) ≤
      (3 / 2 : ℝ) * Real.log ((M - 1 : ℕ) : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hlogratio (show 0 ≤ 11 * c / 10 by positivity)
  have hproduct : 0 < c * Real.log ((M - 1 : ℕ) : ℝ) := mul_pos hcpos hlogpos
  nlinarith

/-- No set with arbitrarily large independent blocks can have a nonzero
logarithmic representation-function limit. -/
theorem no_nonzero_limit_of_unbounded_blocks (A : Set ℕ)
    (hA : HasUnboundedBlockProducts A) (c : ℝ) (hc : c ≠ 0) :
    ¬ Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c) := by
  intro h
  obtain ⟨N, hN⟩ := (sumRep_limit_forbids_large_blocks A c hc h).exists_forall_of_atTop
  obtain ⟨M, hMN, hM⟩ := hA N
  exact hN M hMN hM

/-- If such a limit exists for a set with unbounded blocks, it must be zero. -/
theorem sumRep_limit_eq_zero_of_unbounded_blocks (A : Set ℕ)
    (hA : HasUnboundedBlockProducts A) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    c = 0 := by
  by_contra hc
  exact no_nonzero_limit_of_unbounded_blocks A hA c hc h

/-- The Erdős 66 asymptotic is impossible for any unbounded-block product. -/
theorem unbounded_blocks_not_erdos66 (A : Set ℕ)
    (hA : HasUnboundedBlockProducts A) :
    ¬ ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c) := by
  rintro ⟨c, hc, h⟩
  exact no_nonzero_limit_of_unbounded_blocks A hA c hc h

/-
## Independent mixed-radix digit sets

The digit at position `i` of a natural number `n` is the remainder of
`n / place i` modulo the `i`th radix.  Thus `mixedRadixDigitSet` imposes an
independent membership condition on each canonical digit.  Radices at least
2 make the place values unbounded, so every natural number has only finitely
many nonzero digits.
-/

/-- The place value before digit `k`, i.e. the product of the first `k`
radices. -/
def mixedPlace (radix : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, radix i

@[simp] theorem mixedPlace_zero (radix : ℕ → ℕ) : mixedPlace radix 0 = 1 := by
  simp [mixedPlace]

@[simp] theorem mixedPlace_succ (radix : ℕ → ℕ) (k : ℕ) :
    mixedPlace radix (k + 1) = mixedPlace radix k * radix k := by
  simp [mixedPlace, Finset.prod_range_succ]

/-- Earlier place values divide later place values. -/
theorem mixedPlace_dvd (radix : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    mixedPlace radix i ∣ mixedPlace radix j := by
  exact Finset.prod_dvd_prod_of_subset _ _ radix (Finset.range_mono hij)

/-- If all radices are positive, so are all place values. -/
theorem mixedPlace_pos (radix : ℕ → ℕ) (hradix : ∀ i, 0 < radix i) (k : ℕ) :
    0 < mixedPlace radix k := by
  exact Finset.prod_pos (fun i _ ↦ hradix i)

/-- Radices of at least 2 give unbounded place values. -/
theorem mixedPlace_ge_succ (radix : ℕ → ℕ) (hradix : ∀ i, 2 ≤ radix i) (k : ℕ) :
    k + 1 ≤ mixedPlace radix k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [mixedPlace_succ]
      have hm := Nat.mul_le_mul_left (mixedPlace radix k) (hradix k)
      omega

/-- Consequently, the place values are unbounded. -/
theorem mixedPlace_unbounded (radix : ℕ → ℕ) (hradix : ∀ i, 2 ≤ radix i) :
    ∀ N : ℕ, ∃ k : ℕ, N ≤ mixedPlace radix k := by
  intro N
  refine ⟨N, ?_⟩
  have hp := mixedPlace_ge_succ radix hradix N
  omega

/-- The canonical digit of `n` at position `i`. -/
def mixedDigit (radix : ℕ → ℕ) (n i : ℕ) : ℕ :=
  n / mixedPlace radix i % radix i

/-- Taking the remainder by the next place value exposes this digit. -/
theorem mixedDigit_eq_mod_div (radix : ℕ → ℕ) (n i : ℕ) :
    mixedDigit radix n i = (n % mixedPlace radix (i + 1)) / mixedPlace radix i := by
  rw [mixedDigit, mixedPlace_succ, Nat.mod_mul_right_div_self]

/-- Reducing modulo the `k`th place value preserves every earlier digit. -/
theorem mixedDigit_mod_low (radix : ℕ → ℕ) (n k i : ℕ) (hi : i < k) :
    mixedDigit radix (n % mixedPlace radix k) i = mixedDigit radix n i := by
  rw [mixedDigit_eq_mod_div, mixedDigit_eq_mod_div]
  rw [Nat.mod_mod_of_dvd n (mixedPlace_dvd radix (show i + 1 ≤ k by omega))]

/-- Removing the lower `k` digits preserves every later digit. -/
theorem mixedDigit_div_high (radix : ℕ → ℕ) (hradix : ∀ i, 0 < radix i)
    (n k i : ℕ) (hi : k ≤ i) :
    mixedDigit radix (mixedPlace radix k * (n / mixedPlace radix k)) i =
      mixedDigit radix n i := by
  obtain ⟨q, hq⟩ := mixedPlace_dvd radix hi
  have hp : 0 < mixedPlace radix k := mixedPlace_pos radix hradix k
  simp only [mixedDigit, hq, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ hp]

/-- All naturals whose canonical mixed-radix digits independently belong to
the prescribed sets. -/
def mixedRadixDigitSet (radix : ℕ → ℕ) (digits : ℕ → Set ℕ) : Set ℕ :=
  {n | ∀ i, mixedDigit radix n i ∈ digits i}

/-- The permissible lower `k` digits, viewed as numbers below the `k`th
place value. -/
def mixedRadixLowerBlock (radix : ℕ → ℕ) (digits : ℕ → Set ℕ) (k : ℕ) : Set ℕ :=
  {b | b < mixedPlace radix k ∧ ∀ i, i < k → mixedDigit radix b i ∈ digits i}

/-- The permissible upper digits after the `k`th place, shifted down by that
place value. -/
def mixedRadixUpperBlock (radix : ℕ → ℕ) (digits : ℕ → Set ℕ) (k : ℕ) : Set ℕ :=
  {d | ∀ i, k ≤ i → mixedDigit radix (mixedPlace radix k * d) i ∈ digits i}

/-- Splitting any mixed-radix digit restriction at any place gives an exact
independent block product.  The equality itself does not require zero to be
an allowed digit. -/
theorem mixedRadix_split (radix : ℕ → ℕ) (digits : ℕ → Set ℕ)
    (hradix : ∀ i, 0 < radix i) (k : ℕ) :
    mixedRadixDigitSet radix digits = blockProduct (mixedPlace radix k)
      (mixedRadixLowerBlock radix digits k) (mixedRadixUpperBlock radix digits k) := by
  have hp : 0 < mixedPlace radix k := mixedPlace_pos radix hradix k
  ext n
  constructor
  · intro hn
    change ∀ i, mixedDigit radix n i ∈ digits i at hn
    refine ⟨n % mixedPlace radix k, ⟨Nat.mod_lt _ hp, ?_⟩,
      n / mixedPlace radix k, ?_, (Nat.mod_add_div n (mixedPlace radix k)).symm⟩
    · intro i hi
      rw [mixedDigit_mod_low radix n k i hi]
      exact hn i
    · intro i hi
      rw [mixedDigit_div_high radix hradix n k i hi]
      exact hn i
  · rintro ⟨b, ⟨hb, hlow⟩, d, hhigh, rfl⟩
    change ∀ i, mixedDigit radix (b + mixedPlace radix k * d) i ∈ digits i
    intro i
    by_cases hi : i < k
    · have hmod : (b + mixedPlace radix k * d) % mixedPlace radix k = b := by
        simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
      have heq := mixedDigit_mod_low radix (b + mixedPlace radix k * d) k i hi
      rw [hmod] at heq
      rw [← heq]
      exact hlow i hi
    · have hki : k ≤ i := by omega
      have hdiv : (b + mixedPlace radix k * d) / mixedPlace radix k = d := by
        simp [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hb]
      have heq := mixedDigit_div_high radix hradix (b + mixedPlace radix k * d) k i hki
      rw [hdiv] at heq
      rw [← heq]
      exact hhigh i hki

/-- If zero is allowed in every digit, the upper factor always contains zero. -/
theorem mixedRadix_isBlockProduct (radix : ℕ → ℕ) (digits : ℕ → Set ℕ)
    (hradix : ∀ i, 0 < radix i) (hzero : ∀ i, 0 ∈ digits i) (k : ℕ)
    (hk : 2 ≤ mixedPlace radix k) :
    IsBlockProduct (mixedPlace radix k) (mixedRadixDigitSet radix digits) := by
  refine ⟨hk, mixedRadixLowerBlock radix digits k, mixedRadixUpperBlock radix digits k,
    ?_, ?_, mixedRadix_split radix digits hradix k⟩
  · intro b hb
    exact hb.1
  · intro i hi
    simpa [mixedDigit] using hzero i

/-- The block conclusion only needs positive radices and unbounded place
values; some individual radices may equal 1. -/
theorem mixedRadix_hasUnboundedBlockProducts_of_unbounded_places
    (radix : ℕ → ℕ) (digits : ℕ → Set ℕ) (hradix : ∀ i, 0 < radix i)
    (hzero : ∀ i, 0 ∈ digits i) (hplaces : ∀ N, ∃ k, N ≤ mixedPlace radix k) :
    HasUnboundedBlockProducts (mixedRadixDigitSet radix digits) := by
  intro N
  obtain ⟨k, hk⟩ := hplaces (N + 2)
  refine ⟨mixedPlace radix k, by omega, ?_⟩
  exact mixedRadix_isBlockProduct radix digits hradix hzero k (by omega)

/-- The nonzero limit is impossible as soon as positive place values are
unbounded. -/
theorem mixedRadix_not_erdos66_of_unbounded_places
    (radix : ℕ → ℕ) (digits : ℕ → Set ℕ) (hradix : ∀ i, 0 < radix i)
    (hzero : ∀ i, 0 ∈ digits i) (hplaces : ∀ N, ∃ k, N ≤ mixedPlace radix k) :
    ¬ ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (sumRep (mixedRadixDigitSet radix digits) n : ℝ) /
        Real.log n) atTop (𝓝 c) :=
  unbounded_blocks_not_erdos66 _
    (mixedRadix_hasUnboundedBlockProducts_of_unbounded_places radix digits hradix hzero hplaces)

/-- Every independent mixed-radix digit set (with zero allowed at every
position and all radices at least 2) has unbounded independent blocks. -/
theorem mixedRadix_hasUnboundedBlockProducts (radix : ℕ → ℕ) (digits : ℕ → Set ℕ)
    (hradix : ∀ i, 2 ≤ radix i) (hzero : ∀ i, 0 ∈ digits i) :
    HasUnboundedBlockProducts (mixedRadixDigitSet radix digits) := by
  intro N
  have hp := mixedPlace_ge_succ radix hradix (N + 1)
  refine ⟨mixedPlace radix (N + 1), by omega, ?_⟩
  apply mixedRadix_isBlockProduct radix digits (fun i ↦ by have := hradix i; omega) hzero
  omega

/-- Pure independent mixed-radix digit sets cannot satisfy the Erdős 66
asymptotic. -/
theorem mixedRadix_not_erdos66 (radix : ℕ → ℕ) (digits : ℕ → Set ℕ)
    (hradix : ∀ i, 2 ≤ radix i) (hzero : ∀ i, 0 ∈ digits i) :
    ¬ ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (sumRep (mixedRadixDigitSet radix digits) n : ℝ) /
        Real.log n) atTop (𝓝 c) :=
  unbounded_blocks_not_erdos66 _ (mixedRadix_hasUnboundedBlockProducts radix digits hradix hzero)

/-- The value of a finite mixed-radix digit string, with position `0` the
least significant digit. -/
def mixedValue (radix : ℕ → ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, mixedPlace radix i * f i

@[simp] theorem mixedValue_zero (radix f : ℕ → ℕ) : mixedValue radix f 0 = 0 := by
  simp [mixedValue]

@[simp] theorem mixedValue_succ (radix f : ℕ → ℕ) (k : ℕ) :
    mixedValue radix f (k + 1) = mixedValue radix f k + mixedPlace radix k * f k := by
  simp [mixedValue, Finset.sum_range_succ]

/-- The first `k` valid digits have value less than the next place. -/
theorem mixedValue_lt_place (radix f : ℕ → ℕ) (k : ℕ)
    (hf : ∀ i, i < k → f i < radix i) :
    mixedValue radix f k < mixedPlace radix k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hprev : mixedValue radix f k < mixedPlace radix k :=
        ih (fun i hi ↦ hf i (by omega))
      have hlast : f k < radix k := hf k (by omega)
      have hmul := Nat.mul_le_mul_left (mixedPlace radix k)
        (show f k + 1 ≤ radix k by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      rw [mixedValue_succ, mixedPlace_succ]
      omega

/-- Digit extraction recovers every valid finite digit string, padding it
with zeros past the end. -/
theorem mixedDigit_mixedValue (radix f : ℕ → ℕ) (hradix : ∀ i, 0 < radix i)
    (k : ℕ) (hf : ∀ i, i < k → f i < radix i) (i : ℕ) :
    mixedDigit radix (mixedValue radix f k) i = if i < k then f i else 0 := by
  induction k with
  | zero => simp [mixedDigit]
  | succ k ih =>
      have hfprev : ∀ j, j < k → f j < radix j := fun j hj ↦ hf j (by omega)
      have hprev := mixedValue_lt_place radix f k hfprev
      have hp : 0 < mixedPlace radix k := mixedPlace_pos radix hradix k
      rw [mixedValue_succ]
      by_cases hi : i < k
      · have heq := mixedDigit_mod_low radix
          (mixedValue radix f k + mixedPlace radix k * f k) k i hi
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hprev] at heq
        rw [← heq, ih hfprev]
        simp [hi, show i < k + 1 by omega]
      · by_cases hik : i = k
        · subst i
          have hdiv : (mixedValue radix f k + mixedPlace radix k * f k) /
              mixedPlace radix k = f k := by
            simp [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hprev]
          have hlast : f k < radix k := hf k (by omega)
          simp [mixedDigit, hdiv, Nat.mod_eq_of_lt hlast]
        · have hki : k + 1 ≤ i := by omega
          have htotal : mixedValue radix f k + mixedPlace radix k * f k <
              mixedPlace radix (k + 1) := by
            simpa only [mixedValue_succ] using mixedValue_lt_place radix f (k + 1) hf
          have hplace : mixedPlace radix (k + 1) ≤ mixedPlace radix i :=
            Nat.le_of_dvd (mixedPlace_pos radix hradix i) (mixedPlace_dvd radix hki)
          have hdiv : (mixedValue radix f k + mixedPlace radix k * f k) /
              mixedPlace radix i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le htotal hplace)
          simp [mixedDigit, hdiv, show ¬ i < k + 1 by omega]

/-- The first `k` canonical digits plus the remaining high block reconstruct
any natural number. -/
theorem mixedValue_reconstruct (radix : ℕ → ℕ) (n k : ℕ) :
    mixedValue radix (mixedDigit radix n) k +
      mixedPlace radix k * (n / mixedPlace radix k) = n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [mixedValue_succ, mixedPlace_succ]
      have hdiv : n / (mixedPlace radix k * radix k) =
          (n / mixedPlace radix k) / radix k := by
        rw [Nat.div_div_eq_div_mul]
      rw [hdiv]
      have hdecomp : mixedDigit radix n k + radix k * ((n / mixedPlace radix k) / radix k) =
          n / mixedPlace radix k := Nat.mod_add_div _ _
      calc
        mixedValue radix (mixedDigit radix n) k +
            mixedPlace radix k * mixedDigit radix n k +
              mixedPlace radix k * radix k * (n / mixedPlace radix k / radix k) =
            mixedValue radix (mixedDigit radix n) k + mixedPlace radix k *
              (mixedDigit radix n k + radix k * (n / mixedPlace radix k / radix k)) := by ring
        _ = mixedValue radix (mixedDigit radix n) k +
              mixedPlace radix k * (n / mixedPlace radix k) := by rw [hdecomp]
        _ = n := ih

/-- The usual finite-expansion definition: an element is a finite sum of
independently chosen allowed digits, each below its radix. -/
def finiteMixedRadixDigitSet (radix : ℕ → ℕ) (digits : ℕ → Set ℕ) : Set ℕ :=
  {n | ∃ k : ℕ, ∃ f : ℕ → ℕ,
    (∀ i, i < k → f i < radix i ∧ f i ∈ digits i) ∧ n = mixedValue radix f k}

/-- The canonical-digit and finite-expansion formulations of independent
mixed-radix products coincide if zero is allowed and the place values are
unbounded. -/
theorem mixedRadixDigitSet_eq_finite_of_unbounded_places
    (radix : ℕ → ℕ) (digits : ℕ → Set ℕ) (hradix : ∀ i, 0 < radix i)
    (hzero : ∀ i, 0 ∈ digits i) (hplaces : ∀ N, ∃ k, N ≤ mixedPlace radix k) :
    mixedRadixDigitSet radix digits = finiteMixedRadixDigitSet radix digits := by
  ext n
  constructor
  · intro hn
    change ∀ i, mixedDigit radix n i ∈ digits i at hn
    obtain ⟨k, hk⟩ := hplaces (n + 1)
    refine ⟨k, mixedDigit radix n, ?_, ?_⟩
    · intro i hi
      exact ⟨Nat.mod_lt _ (hradix i), hn i⟩
    · have hplace : n < mixedPlace radix k := by omega
      have hrecon := mixedValue_reconstruct radix n k
      rw [Nat.div_eq_of_lt hplace, Nat.mul_zero, Nat.add_zero] at hrecon
      exact hrecon.symm
  · rintro ⟨k, f, hf, rfl⟩
    change ∀ i, mixedDigit radix (mixedValue radix f k) i ∈ digits i
    have hvalid : ∀ i, i < k → f i < radix i := fun i hi ↦ (hf i hi).1
    intro i
    rw [mixedDigit_mixedValue radix f hradix k hvalid i]
    by_cases hi : i < k
    · simpa only [if_pos hi] using (hf i hi).2
    · simpa only [if_neg hi] using hzero i

/-- In the standard case (each radix is at least 2), the finite-sum and
canonical-digit definitions coincide. -/
theorem mixedRadixDigitSet_eq_finite (radix : ℕ → ℕ) (digits : ℕ → Set ℕ)
    (hradix : ∀ i, 2 ≤ radix i) (hzero : ∀ i, 0 ∈ digits i) :
    mixedRadixDigitSet radix digits = finiteMixedRadixDigitSet radix digits :=
  mixedRadixDigitSet_eq_finite_of_unbounded_places radix digits
    (fun i ↦ by have := hradix i; omega) hzero (mixedPlace_unbounded radix hradix)

/-- In the ordinary finite-expansion formulation the block sizes are
unbounded, even when some positive radices equal 1. -/
theorem finiteMixedRadix_hasUnboundedBlockProducts_of_unbounded_places
    (radix : ℕ → ℕ) (digits : ℕ → Set ℕ) (hradix : ∀ i, 0 < radix i)
    (hzero : ∀ i, 0 ∈ digits i) (hplaces : ∀ N, ∃ k, N ≤ mixedPlace radix k) :
    HasUnboundedBlockProducts (finiteMixedRadixDigitSet radix digits) := by
  rw [← mixedRadixDigitSet_eq_finite_of_unbounded_places radix digits hradix hzero hplaces]
  exact mixedRadix_hasUnboundedBlockProducts_of_unbounded_places radix digits hradix hzero hplaces

/-- The finite-expansion formulation also has unbounded block sizes when all
radices are at least 2. -/
theorem finiteMixedRadix_hasUnboundedBlockProducts
    (radix : ℕ → ℕ) (digits : ℕ → Set ℕ)
    (hradix : ∀ i, 2 ≤ radix i) (hzero : ∀ i, 0 ∈ digits i) :
    HasUnboundedBlockProducts (finiteMixedRadixDigitSet radix digits) := by
  rw [← mixedRadixDigitSet_eq_finite radix digits hradix hzero]
  exact mixedRadix_hasUnboundedBlockProducts radix digits hradix hzero

/-- Finite mixed-radix sums also cannot realize the asymptotic for positive
radices with unbounded place values. -/
theorem finiteMixedRadix_not_erdos66_of_unbounded_places
    (radix : ℕ → ℕ) (digits : ℕ → Set ℕ) (hradix : ∀ i, 0 < radix i)
    (hzero : ∀ i, 0 ∈ digits i) (hplaces : ∀ N, ∃ k, N ≤ mixedPlace radix k) :
    ¬ ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (sumRep (finiteMixedRadixDigitSet radix digits) n : ℝ) /
        Real.log n) atTop (𝓝 c) :=
  unbounded_blocks_not_erdos66 _
    (finiteMixedRadix_hasUnboundedBlockProducts_of_unbounded_places radix digits hradix hzero hplaces)

/-- Even if positive radices include 1 and the place values do not grow
without bound, finite mixed-radix products still have unbounded blocks:
in the bounded-place case the whole digit set is bounded. -/
theorem finiteMixedRadix_hasUnboundedBlockProducts_of_positive
    (radix : ℕ → ℕ) (digits : ℕ → Set ℕ) (hradix : ∀ i, 0 < radix i)
    (hzero : ∀ i, 0 ∈ digits i) :
    HasUnboundedBlockProducts (finiteMixedRadixDigitSet radix digits) := by
  classical
  by_cases hplaces : ∀ N, ∃ k, N ≤ mixedPlace radix k
  · exact finiteMixedRadix_hasUnboundedBlockProducts_of_unbounded_places
      radix digits hradix hzero hplaces
  · push Not at hplaces
    obtain ⟨K, hK⟩ := hplaces
    apply bounded_hasUnboundedBlockProducts
    refine ⟨K, ?_⟩
    intro n hn
    rcases hn with ⟨k, f, hf, hn⟩
    have hvalid : ∀ i, i < k → f i < radix i := fun i hi ↦ (hf i hi).1
    change n < K
    rw [hn]
    exact lt_trans (mixedValue_lt_place radix f k hvalid) (hK k)

/-- Thus no finite-sum independent mixed-radix digit product with zero allowed
can satisfy the Erdős 66 asymptotic, for any positive radices. -/
theorem finiteMixedRadix_not_erdos66_of_positive
    (radix : ℕ → ℕ) (digits : ℕ → Set ℕ) (hradix : ∀ i, 0 < radix i)
    (hzero : ∀ i, 0 ∈ digits i) :
    ¬ ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (sumRep (finiteMixedRadixDigitSet radix digits) n : ℝ) /
        Real.log n) atTop (𝓝 c) :=
  unbounded_blocks_not_erdos66 _
    (finiteMixedRadix_hasUnboundedBlockProducts_of_positive radix digits hradix hzero)

/-- A zero radix stops every valid finite digit string at that position;
the resulting set of values is bounded, without any assumption on digits. -/
theorem finiteMixedRadix_bounded_of_zero_radix
    (radix : ℕ → ℕ) (digits : ℕ → Set ℕ) {i : ℕ} (hi : radix i = 0) :
    ∃ K : ℕ, finiteMixedRadixDigitSet radix digits ⊆ Set.Iio K := by
  refine ⟨(Finset.range (i + 1)).sup (mixedPlace radix) + 1, ?_⟩
  intro n hn
  rcases hn with ⟨k, f, hf, hn⟩
  have hk : k ≤ i := by
    by_contra hki
    have hlt := (hf i (by omega)).1
    omega
  have hplace : mixedPlace radix k ≤ (Finset.range (i + 1)).sup (mixedPlace radix) :=
    Finset.le_sup (Finset.mem_range.mpr (by omega))
  have hvalid : ∀ j, j < k → f j < radix j := fun j hj ↦ (hf j hj).1
  have hvalue := mixedValue_lt_place radix f k hvalid
  change n < (Finset.range (i + 1)).sup (mixedPlace radix) + 1
  rw [hn]
  omega

/-- In fact the finite-sum formulation has unbounded blocks even for a
zero radix: in that degenerate case it is bounded. -/
theorem finiteMixedRadix_hasUnboundedBlockProducts_any_radices
    (radix : ℕ → ℕ) (digits : ℕ → Set ℕ) (hzero : ∀ i, 0 ∈ digits i) :
    HasUnboundedBlockProducts (finiteMixedRadixDigitSet radix digits) := by
  classical
  by_cases hradix : ∀ i, 0 < radix i
  · exact finiteMixedRadix_hasUnboundedBlockProducts_of_positive radix digits hradix hzero
  · push Not at hradix
    obtain ⟨i, hi⟩ := hradix
    have hi0 : radix i = 0 := by omega
    exact bounded_hasUnboundedBlockProducts _
      (finiteMixedRadix_bounded_of_zero_radix radix digits hi0)

/-- No finite-sum independent digit product with zero allowed can have a
nonzero Erdős 66 limit; no nondegeneracy hypothesis on the radices is needed. -/
theorem finiteMixedRadix_not_erdos66_any_radices
    (radix : ℕ → ℕ) (digits : ℕ → Set ℕ) (hzero : ∀ i, 0 ∈ digits i) :
    ¬ ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (sumRep (finiteMixedRadixDigitSet radix digits) n : ℝ) /
        Real.log n) atTop (𝓝 c) :=
  unbounded_blocks_not_erdos66 _
    (finiteMixedRadix_hasUnboundedBlockProducts_any_radices radix digits hzero)

/-- In particular, finite sums of independently chosen allowed digits
cannot satisfy the Erdős 66 asymptotic when all radices are at least 2. -/
theorem finiteMixedRadix_not_erdos66 (radix : ℕ → ℕ) (digits : ℕ → Set ℕ)
    (hradix : ∀ i, 2 ≤ radix i) (hzero : ∀ i, 0 ∈ digits i) :
    ¬ ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (sumRep (finiteMixedRadixDigitSet radix digits) n : ℝ) /
        Real.log n) atTop (𝓝 c) := by
  rw [← mixedRadixDigitSet_eq_finite radix digits hradix hzero]
  exact mixedRadix_not_erdos66 radix digits hradix hzero

end Erdos66
