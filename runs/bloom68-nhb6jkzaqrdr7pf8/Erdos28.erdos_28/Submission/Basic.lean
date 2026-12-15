import FormalConjecturesUtil

/-!
# Basic Counting and Representation Bounds for Erdős Problem 28
-/

set_option linter.style.openClassical false

open Filter Set AdditiveCombinatorics Finset
open scoped Pointwise Classical

namespace Erdos28

lemma sumRep_pos_of_mem_add {A : Set ℕ} {n : ℕ} (hn : n ∈ A + A) : 1 ≤ sumRep A n := by
  rw [sumRep_def, Finset.one_le_card]
  rcases Set.mem_add.mp hn with ⟨a, ha, b, hb, rfl⟩
  exact ⟨(a, b), Finset.mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr rfl, ha, hb⟩⟩

lemma eventually_sumRep_pos {A : Set ℕ} (h : (A + A)ᶜ.Finite) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ sumRep A n := by
  have h1 : ∀ᶠ n in atTop, n ∈ A + A := by
    rw [← cofinite_eq_atTop]
    exact h
  rw [Filter.eventually_atTop] at h1
  rcases h1 with ⟨n₀, hn₀⟩
  exact ⟨n₀, fun n hn => sumRep_pos_of_mem_add (hn₀ n hn)⟩

lemma bounded_of_limsup_ne_top {f : ℕ → ℕ}
    (h : limsup (fun n => (f n : ℕ∞)) atTop ≠ ⊤) :
    ∃ K : ℕ, ∀ n : ℕ, f n ≤ K := by
  rw [Filter.limsup_eq] at h
  have hex : ∃ a : ℕ∞, (∀ᶠ n in atTop, (f n : ℕ∞) ≤ a) ∧ a ≠ ⊤ := by
    by_contra! hall
    apply h
    exact le_antisymm le_top (le_sInf fun a ha => (hall a ha).symm.le)
  rcases hex with ⟨a, ha, hne⟩
  rcases ENat.ne_top_iff_exists.mp hne with ⟨K₀, rfl⟩
  rw [Filter.eventually_atTop] at ha
  rcases ha with ⟨N₀, hN₀⟩
  refine ⟨K₀ + ∑ i ∈ Finset.range N₀, f i, fun n => ?_⟩
  by_cases hn : N₀ ≤ n
  · have := Nat.cast_le.mp (hN₀ n hn)
    omega
  · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr (not_le.mp hn)
    have hle : f n ≤ ∑ i ∈ Finset.range N₀, f i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (f i)) hmem
    omega

/-- The finite truncation `A ∩ [u, v]` as a `Finset ℕ`. -/
noncomputable def A_Icc (A : Set ℕ) (u v : ℕ) : Finset ℕ :=
  (Finset.Icc u v).filter (· ∈ A)

@[simp]
lemma mem_A_Icc {A : Set ℕ} {u v x : ℕ} :
    x ∈ A_Icc A u v ↔ (u ≤ x ∧ x ≤ v) ∧ x ∈ A := by
  simp [A_Icc]

/-- Universal upper bound on the number of elements of `A` in any interval `[u, u + L]`. -/
lemma card_A_Icc_sq_le {A : Set ℕ} {K : ℕ} (hK : ∀ n, sumRep A n ≤ K) (u L : ℕ) :
    (A_Icc A u (u + L)).card ^ 2 ≤ (2 * L + 1) * K := by
  set S := A_Icc A u (u + L)
  have h1 : S.card ^ 2 = (S ×ˢ S).card := by rw [sq, Finset.card_product]
  rw [h1]
  have hsub : S ×ˢ S ⊆ (Finset.Icc (2 * u) (2 * u + 2 * L)).biUnion
      (fun n => (antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [mem_A_Icc] at hp1 hp2
    rw [Finset.mem_biUnion]
    refine ⟨p.1 + p.2, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal]
      exact ⟨rfl, hp1.2, hp2.2⟩
  calc
    (S ×ˢ S).card ≤ ((Finset.Icc (2 * u) (2 * u + 2 * L)).biUnion
        (fun n => (antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ n ∈ Finset.Icc (2 * u) (2 * u + 2 * L),
        ((antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)).card :=
      Finset.card_biUnion_le
    _ = ∑ n ∈ Finset.Icc (2 * u) (2 * u + 2 * L), sumRep A n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [sumRep_def]
    _ ≤ ∑ _n ∈ Finset.Icc (2 * u) (2 * u + 2 * L), K :=
      Finset.sum_le_sum fun n _ => hK n
    _ = (2 * L + 1) * K := by
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      have : 2 * u + 2 * L + 1 - 2 * u = 2 * L + 1 := by omega
      rw [this]

/-- Universal lower bound on `(A ∩ [0, N]).card ^ 2`. -/
lemma card_A_Icc_zero_sq_ge {A : Set ℕ} {n₀ : ℕ} (hn₀ : ∀ n ≥ n₀, 1 ≤ sumRep A n) (N : ℕ) :
    N + 1 - n₀ ≤ (A_Icc A 0 N).card ^ 2 := by
  set S := A_Icc A 0 N
  have h1 : S.card ^ 2 = (S ×ˢ S).card := by rw [sq, Finset.card_product]
  rw [h1]
  have hdisj : Set.PairwiseDisjoint (Finset.Ico n₀ (N + 1) : Set ℕ)
      (fun n => (antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)) := by
    intro m _ n _ hmn
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => hmn ?_
    rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at hp1 hp2
    omega
  have hsub : (Finset.Ico n₀ (N + 1)).biUnion
      (fun n => (antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)) ⊆ S ×ˢ S := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨n, hn, hp⟩
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
    rw [Finset.mem_product, mem_A_Icc, mem_A_Icc]
    refine ⟨⟨⟨Nat.zero_le _, by omega⟩, hp.2.1⟩, ⟨⟨Nat.zero_le _, by omega⟩, hp.2.2⟩⟩
  calc
    N + 1 - n₀ = ∑ _n ∈ Finset.Ico n₀ (N + 1), 1 := by
      rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    _ ≤ ∑ n ∈ Finset.Ico n₀ (N + 1), sumRep A n :=
      Finset.sum_le_sum fun n hn => hn₀ n (Finset.mem_Ico.mp hn).1
    _ = ∑ n ∈ Finset.Ico n₀ (N + 1),
        ((antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)).card := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [sumRep_def]
    _ = ((Finset.Ico n₀ (N + 1)).biUnion
        (fun n => (antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A))).card :=
      (Finset.card_biUnion hdisj).symm
    _ ≤ (S ×ˢ S).card := Finset.card_le_card hsub

/-- Universal lower bound on dyadic block `A ∩ [M + 1, 4 * M]`. -/
lemma card_A_dyadic_sq_ge {A : Set ℕ} {n₀ K : ℕ}
    (hn₀ : ∀ n ≥ n₀, 1 ≤ sumRep A n) (hK : ∀ n, sumRep A n ≤ K)
    {M : ℕ} (hM : n₀ ≤ 2 * M + 1) (hM1 : 1 ≤ M) :
    M ≤ 9 * K * (A_Icc A (M + 1) (4 * M)).card ^ 2 := by
  set B := A_Icc A (M + 1) (4 * M)
  set S := A_Icc A 0 (4 * M)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (2 * M + 1) (4 * M) : Set ℕ)
      (fun n => (antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)) := by
    intro m _ n _ hmn
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => hmn ?_
    rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at hp1 hp2
    omega
  have hsub : (Finset.Icc (2 * M + 1) (4 * M)).biUnion
      (fun n => (antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)) ⊆
      (B ×ˢ S) ∪ (S ×ˢ B) := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨n, hn, hp⟩
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
    by_cases hp1 : M + 1 ≤ p.1
    · left
      rw [mem_A_Icc, mem_A_Icc]
      exact ⟨⟨⟨hp1, by omega⟩, hp.2.1⟩, ⟨⟨Nat.zero_le _, by omega⟩, hp.2.2⟩⟩
    · right
      rw [mem_A_Icc, mem_A_Icc]
      exact ⟨⟨⟨Nat.zero_le _, by omega⟩, hp.2.1⟩, ⟨⟨by omega, by omega⟩, hp.2.2⟩⟩
  have h2M : 2 * M ≤ 2 * (B.card * S.card) := by
    calc
      2 * M = ∑ _n ∈ Finset.Icc (2 * M + 1) (4 * M), 1 := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
        omega
      _ ≤ ∑ n ∈ Finset.Icc (2 * M + 1) (4 * M), sumRep A n :=
        Finset.sum_le_sum fun n hn => hn₀ n (by have := (Finset.mem_Icc.mp hn).1; omega)
      _ = ∑ n ∈ Finset.Icc (2 * M + 1) (4 * M),
          ((antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)).card := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [sumRep_def]
      _ = ((Finset.Icc (2 * M + 1) (4 * M)).biUnion
          (fun n => (antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A))).card :=
        (Finset.card_biUnion hdisj).symm
      _ ≤ ((B ×ˢ S) ∪ (S ×ˢ B)).card := Finset.card_le_card hsub
      _ ≤ (B ×ˢ S).card + (S ×ˢ B).card := Finset.card_union_le _ _
      _ = 2 * (B.card * S.card) := by
        rw [Finset.card_product, Finset.card_product]
        ring
  have hMS : M ≤ B.card * S.card := by omega
  have hS : S.card ^ 2 ≤ (8 * M + 1) * K := by
    have := card_A_Icc_sq_le hK 0 (4 * M)
    rw [zero_add] at this
    dsimp [S]
    linarith
  have hsq : M ^ 2 ≤ B.card ^ 2 * ((8 * M + 1) * K) := by
    calc
      M ^ 2 ≤ (B.card * S.card) ^ 2 := Nat.pow_le_pow_left hMS 2
      _ = B.card ^ 2 * S.card ^ 2 := by ring
      _ ≤ B.card ^ 2 * ((8 * M + 1) * K) := Nat.mul_le_mul_left _ hS
  have h9 : (8 * M + 1) * K ≤ 9 * M * K := by
    nlinarith
  nlinarith

/-- Cauchy–Schwarz on a `Finset`: `(∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2`. -/
lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f
  simpa using h

/-- Ordered pairs `(x, y) ∈ B ×ˢ B` with `x < y ≤ x + L`. -/
def diffPairs (B : Finset ℕ) (L : ℕ) : Finset (ℕ × ℕ) :=
  (B ×ˢ B).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + L)

@[simp]
lemma mem_diffPairs {B : Finset ℕ} {L : ℕ} {p : ℕ × ℕ} :
    p ∈ diffPairs B L ↔ (p.1 ∈ B ∧ p.2 ∈ B) ∧ p.1 < p.2 ∧ p.2 ≤ p.1 + L := by
  simp [diffPairs]

/-- Sub-interval difference concentration: if `B ⊆ (u, u + Q * L]`, then
`B.card ^ 2 ≤ Q * (B.card + 2 * (diffPairs B L).card)`. -/
lemma card_sq_le_mul_card_add_two_mul_diffPairs {B : Finset ℕ} {u Q L : ℕ}
    (hL : 1 ≤ L) (hB : ∀ x ∈ B, u < x ∧ x ≤ u + Q * L) :
    B.card ^ 2 ≤ Q * (B.card + 2 * (diffPairs B L).card) := by
  let Bq : ℕ → Finset ℕ := fun q => B.filter (fun x => u + q * L < x ∧ x ≤ u + (q + 1) * L)
  let C : Finset (ℕ × ℕ) := (B ×ˢ B).filter (fun p => p.1 ≤ p.2 + L ∧ p.2 ≤ p.1 + L)
  have hB_sub : B ⊆ (Finset.range Q).biUnion Bq := by
    intro x hx
    rcases hB x hx with ⟨hx1, hx2⟩
    let q := (x - 1 - u) / L
    have hqL : q * L ≤ x - 1 - u := Nat.div_mul_le_self (x - 1 - u) L
    have hqL2 : x - 1 - u < (q + 1) * L := by
      rw [Nat.add_comm q 1, ← Nat.div_lt_iff_lt_mul (by omega)]
      omega
    have hq_lt : q < Q := by
      by_contra! hQle
      have : Q * L ≤ q * L := Nat.mul_le_mul_right L hQle
      omega
    rw [Finset.mem_biUnion]
    refine ⟨q, Finset.mem_range.mpr hq_lt, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨hx, by omega, by omega⟩
  have hB_card : B.card ≤ ∑ q ∈ Finset.range Q, (Bq q).card :=
    (Finset.card_le_card hB_sub).trans Finset.card_biUnion_le
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range Q)) (fun q => Bq q ×ˢ Bq q) := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp1 hp2
    rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
    · have : (q₁ + 1) * L ≤ q₂ * L := Nat.mul_le_mul_right L hlt
      omega
    · exact hne rfl
    · have : (q₂ + 1) * L ≤ q₁ * L := Nat.mul_le_mul_right L hgt
      omega
  have hsubC : (Finset.range Q).biUnion (fun q => Bq q ×ˢ Bq q) ⊆ C := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨q, _, hpq⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hpq
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hpq.1.1, hpq.2.1⟩, ?_⟩
    have : (q + 1) * L = q * L + L := by ring
    omega
  let Bdiag := B.image (fun x => (x, x))
  have hC_sub : C ⊆ Bdiag ∪ (diffPairs B L ∪ (diffPairs B L).image Prod.swap) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_union, Finset.mem_union]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · right; left
      rw [mem_diffPairs]
      exact ⟨hp.1, hlt, hp.2.2⟩
    · left
      rw [Finset.mem_image]
      exact ⟨p.1, hp.1.1, Prod.ext rfl heq⟩
    · right; right
      rw [Finset.mem_image]
      refine ⟨(p.2, p.1), ?_, Prod.swap_prod_mk⟩
      rw [mem_diffPairs]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hgt, hp.2.1⟩
  have hsum_sq : ∑ q ∈ Finset.range Q, (Bq q).card ^ 2 ≤ B.card + 2 * (diffPairs B L).card := by
    calc
      ∑ q ∈ Finset.range Q, (Bq q).card ^ 2
        = ∑ q ∈ Finset.range Q, (Bq q ×ˢ Bq q).card := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.card_product, sq]
      _ = ((Finset.range Q).biUnion (fun q => Bq q ×ˢ Bq q)).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ C.card := Finset.card_le_card hsubC
      _ ≤ (Bdiag ∪ (diffPairs B L ∪ (diffPairs B L).image Prod.swap)).card :=
          Finset.card_le_card hC_sub
      _ ≤ Bdiag.card + (diffPairs B L ∪ (diffPairs B L).image Prod.swap).card :=
          Finset.card_union_le _ _
      _ ≤ Bdiag.card + ((diffPairs B L).card + ((diffPairs B L).image Prod.swap).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ B.card + ((diffPairs B L).card + (diffPairs B L).card) :=
          Nat.add_le_add Finset.card_image_le (Nat.add_le_add_left Finset.card_image_le _)
      _ = B.card + 2 * (diffPairs B L).card := by ring
  calc
    B.card ^ 2 ≤ (∑ q ∈ Finset.range Q, (Bq q).card) ^ 2 := Nat.pow_le_pow_left hB_card 2
    _ ≤ (Finset.range Q).card * ∑ q ∈ Finset.range Q, (Bq q).card ^ 2 :=
        sq_sum_le_card_mul_sum_sq (Finset.range Q) (fun q => (Bq q).card)
    _ = Q * ∑ q ∈ Finset.range Q, (Bq q).card ^ 2 := by rw [Finset.card_range]
    _ ≤ Q * (B.card + 2 * (diffPairs B L).card) := Nat.mul_le_mul_left Q hsum_sq

/-- Scale-invariant difference bound on a single dyadic block `A ∩ [Q * L + 1, 4 * Q * L]`. -/
lemma le_diffPairs_dyadic {A : Set ℕ} {n₀ K Q L : ℕ}
    (hn₀ : ∀ n ≥ n₀, 1 ≤ sumRep A n) (hK : ∀ n, sumRep A n ≤ K)
    (hQ : 1 ≤ Q) (hL : 1 ≤ L) (hM : n₀ ≤ 2 * (Q * L) + 1) :
    L ≤ 27 * K * ((A_Icc A (Q * L + 1) (4 * (Q * L))).card +
      2 * (diffPairs (A_Icc A (Q * L + 1) (4 * (Q * L))) L).card) := by
  let M := Q * L
  let B := A_Icc A (M + 1) (4 * M)
  have hM1 : 1 ≤ M := Nat.mul_pos hQ hL
  have h1 : M ≤ 9 * K * B.card ^ 2 := card_A_dyadic_sq_ge hn₀ hK hM hM1
  have h2 : B.card ^ 2 ≤ (3 * Q) * (B.card + 2 * (diffPairs B L).card) := by
    refine @card_sq_le_mul_card_add_two_mul_diffPairs B M (3 * Q) L hL fun x hx => ?_
    rw [mem_A_Icc] at hx
    dsimp [M] at hx ⊢
    have : (3 * Q) * L = 3 * (Q * L) := by ring
    omega
  have h3 : Q * L ≤ 9 * K * ((3 * Q) * (B.card + 2 * (diffPairs B L).card)) :=
    h1.trans (Nat.mul_le_mul_left (9 * K) h2)
  have h4 : Q * L ≤ Q * (27 * K * (B.card + 2 * (diffPairs B L).card)) := by
    calc
      Q * L ≤ 9 * K * ((3 * Q) * (B.card + 2 * (diffPairs B L).card)) := h3
      _ = Q * (27 * K * (B.card + 2 * (diffPairs B L).card)) := by ring
  exact Nat.le_of_mul_le_mul_left h4 hQ

/-- Multi-scale difference concentration: across `J` disjoint dyadic blocks
`B_k = A ∩ [4^k L + 1, 4^(k+1) L]`, the number of difference pairs in `A ∩ [0, 4^J L]`
with difference `≤ L` grows at least linearly in `J * L`. -/
lemma mul_le_diffPairs_A_Icc {A : Set ℕ} {n₀ K J L : ℕ}
    (hn₀ : ∀ n ≥ n₀, 1 ≤ sumRep A n) (hK : ∀ n, sumRep A n ≤ K)
    (hL : 1 ≤ L) (hn₀L : n₀ ≤ 2 * L + 1) :
    J * L ≤ 27 * K * ((A_Icc A 0 (4 ^ J * L)).card +
      2 * (diffPairs (A_Icc A 0 (4 ^ J * L)) L).card) := by
  let S := A_Icc A 0 (4 ^ J * L)
  let B : ℕ → Finset ℕ := fun k => A_Icc A (4 ^ k * L + 1) (4 * (4 ^ k * L))
  have hB_sub : ∀ k ∈ Finset.range J, B k ⊆ S := by
    intro k hk x hx
    rw [Finset.mem_range] at hk
    rw [mem_A_Icc] at hx ⊢
    have hk_pow : 4 ^ (k + 1) ≤ 4 ^ J := Nat.pow_le_pow_right (by omega) hk
    have hk_mul : 4 * (4 ^ k * L) ≤ 4 ^ J * L := by
      calc
        4 * (4 ^ k * L) = 4 ^ (k + 1) * L := by ring
        _ ≤ 4 ^ J * L := Nat.mul_le_mul_right L hk_pow
    exact ⟨⟨Nat.zero_le _, hx.1.2.trans hk_mul⟩, hx.2⟩
  have hB_disj : Set.PairwiseDisjoint (↑(Finset.range J)) B := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_A_Icc] at hx1 hx2
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hk_pow : 4 * 4 ^ k₁ ≤ 4 ^ k₂ := by
        calc
          4 * 4 ^ k₁ = 4 ^ (k₁ + 1) := by ring
          _ ≤ 4 ^ k₂ := Nat.pow_le_pow_right (by omega) hlt
      have : 4 * (4 ^ k₁ * L) ≤ 4 ^ k₂ * L := by
        calc
          4 * (4 ^ k₁ * L) = (4 * 4 ^ k₁) * L := by ring
          _ ≤ 4 ^ k₂ * L := Nat.mul_le_mul_right L hk_pow
      omega
    · exact hne rfl
    · have hk_pow : 4 * 4 ^ k₂ ≤ 4 ^ k₁ := by
        calc
          4 * 4 ^ k₂ = 4 ^ (k₂ + 1) := by ring
          _ ≤ 4 ^ k₁ := Nat.pow_le_pow_right (by omega) hgt
      have : 4 * (4 ^ k₂ * L) ≤ 4 ^ k₁ * L := by
        calc
          4 * (4 ^ k₂ * L) = (4 * 4 ^ k₂) * L := by ring
          _ ≤ 4 ^ k₁ * L := Nat.mul_le_mul_right L hk_pow
      omega
  have hdiff_disj : Set.PairwiseDisjoint (↑(Finset.range J)) (fun k => diffPairs (B k) L) := by
    intro k₁ hk1 k₂ hk2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_diffPairs] at hp1 hp2
    exact Finset.disjoint_left.mp (hB_disj hk1 hk2 hne) hp1.1.1 hp2.1.1
  have hsum_B : ∑ k ∈ Finset.range J, (B k).card ≤ S.card := by
    rw [← Finset.card_biUnion hB_disj]
    refine Finset.card_le_card fun x hx => ?_
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨k, hk, hxk⟩
    exact hB_sub k hk hxk
  have hsum_diff : ∑ k ∈ Finset.range J, (diffPairs (B k) L).card ≤ (diffPairs S L).card := by
    rw [← Finset.card_biUnion hdiff_disj]
    refine Finset.card_le_card fun p hp => ?_
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨k, hk, hpk⟩
    rw [mem_diffPairs] at hpk ⊢
    exact ⟨⟨hB_sub k hk hpk.1.1, hB_sub k hk hpk.1.2⟩, hpk.2⟩
  have hstep : ∀ k ∈ Finset.range J,
      L ≤ 27 * K * ((B k).card + 2 * (diffPairs (B k) L).card) := by
    intro k _
    have hQ : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    have hM : n₀ ≤ 2 * (4 ^ k * L) + 1 := by
      have : 1 * L ≤ 4 ^ k * L := Nat.mul_le_mul_right L hQ
      omega
    exact le_diffPairs_dyadic hn₀ hK hQ hL hM
  calc
    J * L = ∑ _k ∈ Finset.range J, L := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range J, 27 * K * ((B k).card + 2 * (diffPairs (B k) L).card) :=
      Finset.sum_le_sum hstep
    _ = 27 * K * ((∑ k ∈ Finset.range J, (B k).card) +
        2 * ∑ k ∈ Finset.range J, (diffPairs (B k) L).card) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 27 * K * (S.card + 2 * (diffPairs S L).card) :=
      Nat.mul_le_mul_left (27 * K) (Nat.add_le_add hsum_B (Nat.mul_le_mul_left 2 hsum_diff))

/-- The difference fiber `W^+(S, d) = {x ∈ S : x + d ∈ S}`. -/
def shiftSet (S : Finset ℕ) (d : ℕ) : Finset ℕ :=
  S.filter (fun x => x + d ∈ S)

@[simp]
lemma mem_shiftSet {S : Finset ℕ} {d x : ℕ} :
    x ∈ shiftSet S d ↔ x ∈ S ∧ x + d ∈ S := by
  simp [shiftSet]

/-- Decomposition of `diffPairs S L` into difference buckets `shiftSet S d` for `d ∈ [1, L]`. -/
lemma card_diffPairs_le_sum_shiftSet (S : Finset ℕ) (L : ℕ) :
    (diffPairs S L).card ≤ ∑ d ∈ Finset.Icc 1 L, (shiftSet S d).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => ⟨p.2 - p.1, p.1⟩) ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, mem_diffPairs] at hp
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, mem_shiftSet]
    dsimp only
    refine ⟨⟨by omega, by omega⟩, hp.1.1, ?_⟩
    have : p.1 + (p.2 - p.1) = p.2 := by omega
    rw [this]
    exact hp.1.2
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, mem_diffPairs] at hp₁ hp₂
    dsimp only at heq
    injection heq with hd hx
    exact Prod.ext hx (by omega)

/-- Any two elements `x < y` in `shiftSet (A_Icc A 0 N) d` (`d ≥ 1`) produce at least 3
representations of `x + y + d` in `A + A`. -/
lemma three_le_sumRep_of_mem_shiftSet {A : Set ℕ} {N d x y : ℕ}
    (hd : 1 ≤ d) (hx : x ∈ shiftSet (A_Icc A 0 N) d) (hy : y ∈ shiftSet (A_Icc A 0 N) d)
    (hxy : x < y) :
    3 ≤ sumRep A (x + y + d) := by
  rw [mem_shiftSet, mem_A_Icc, mem_A_Icc] at hx hy
  rw [sumRep_def]
  let T : Finset (ℕ × ℕ) := {(x, y + d), (y + d, x), (y, x + d)}
  have hsub : T ⊆ (antidiagonal (x + y + d)).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A) := by
    intro p hp
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal]
    rcases hp with rfl | rfl | rfl
    · exact ⟨by omega, hx.1.2, hy.2.2⟩
    · exact ⟨by omega, hy.2.2, hx.1.2⟩
    · exact ⟨by omega, hy.1.2, hx.2.2⟩
  have hcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.mk.injEq]
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- Any two elements `x < y` with `y ≠ x + d` in `shiftSet (A_Icc A 0 N) d` (`d ≥ 1`)
produce at least 4 representations of `x + y + d` in `A + A`. -/
lemma four_le_sumRep_of_mem_shiftSet {A : Set ℕ} {N d x y : ℕ}
    (hd : 1 ≤ d) (hx : x ∈ shiftSet (A_Icc A 0 N) d) (hy : y ∈ shiftSet (A_Icc A 0 N) d)
    (hxy : x < y) (hne : y ≠ x + d) :
    4 ≤ sumRep A (x + y + d) := by
  rw [mem_shiftSet, mem_A_Icc, mem_A_Icc] at hx hy
  rw [sumRep_def]
  let T : Finset (ℕ × ℕ) := {(x, y + d), (y + d, x), (x + d, y), (y, x + d)}
  have hsub : T ⊆ (antidiagonal (x + y + d)).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A) := by
    intro p hp
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal]
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by omega, hx.1.2, hy.2.2⟩
    · exact ⟨by omega, hy.2.2, hx.1.2⟩
    · exact ⟨by omega, hx.2.2, hy.1.2⟩
    · exact ⟨by omega, hy.1.2, hx.2.2⟩
  have hcard : T.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- Ordered representations of `n` with both summands in `A_Icc A 0 y`. -/
noncomputable def repIcc (A : Set ℕ) (y n : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter (fun p => p.1 ∈ A_Icc A 0 y ∧ p.2 ∈ A_Icc A 0 y)

@[simp]
lemma mem_repIcc {A : Set ℕ} {y n : ℕ} {p : ℕ × ℕ} :
    p ∈ repIcc A y n ↔ p.1 + p.2 = n ∧ p.1 ∈ A_Icc A 0 y ∧ p.2 ∈ A_Icc A 0 y := by
  rw [repIcc, Finset.mem_filter, HasAntidiagonal.mem_antidiagonal]

lemma card_repIcc_le_sumRep (A : Set ℕ) (y n : ℕ) :
    (repIcc A y n).card ≤ sumRep A n := by
  rw [sumRep_def]
  refine Finset.card_le_card (fun p hp => ?_)
  rw [mem_repIcc, mem_A_Icc, mem_A_Icc] at hp
  exact Finset.mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr hp.1, hp.2.1.2, hp.2.2.2⟩

/-- For a cutoff `y` and multiplicity threshold `s`, `Z A s y` is the set of `x' ∈ A ∩ [0, y]`
such that `x' + y` has at least `s` ordered representations in `(A ∩ [0, y]) + (A ∩ [0, y])`. -/
noncomputable def Z (A : Set ℕ) (s y : ℕ) : Finset ℕ :=
  (A_Icc A 0 y).filter (fun x' => s ≤ (repIcc A y (x' + y)).card)

@[simp]
lemma mem_Z {A : Set ℕ} {s y x' : ℕ} :
    x' ∈ Z A s y ↔ (0 ≤ x' ∧ x' ≤ y) ∧ x' ∈ A ∧ s ≤ (repIcc A y (x' + y)).card := by
  rw [Z, Finset.mem_filter, mem_A_Icc, and_assoc]

/-- Exact Cutoff Promotion Lemma: if `1 ≤ d`, `x ∈ A`, `y + d ∈ A`, and `x + d ∈ Z A s y`,
then `x ∈ Z A (s + 2) (y + d)`. -/
lemma mem_Z_add_two_of_shift {A : Set ℕ} {s y d x : ℕ}
    (hd : 1 ≤ d) (hx : x ∈ A) (hyd : y + d ∈ A) (hxd : x + d ∈ Z A s y) :
    x ∈ Z A (s + 2) (y + d) := by
  rw [mem_Z] at hxd ⊢
  rcases hxd with ⟨⟨_, hxdy⟩, hxdA, hs⟩
  refine ⟨⟨Nat.zero_le x, by omega⟩, hx, ?_⟩
  have hsum : x + d + y = x + (y + d) := by omega
  rw [hsum] at hs
  let R₀ := repIcc A y (x + (y + d))
  let R₁ := repIcc A (y + d) (x + (y + d))
  change s ≤ R₀.card at hs
  change s + 2 ≤ R₁.card
  let p₁ : ℕ × ℕ := (x, y + d)
  let p₂ : ℕ × ℕ := (y + d, x)
  have hp₁_not : p₁ ∉ R₀ := by
    simp only [R₀, p₁, mem_repIcc, mem_A_Icc]
    omega
  have hp₂_not : p₂ ∉ R₀ := by
    simp only [R₀, p₂, mem_repIcc, mem_A_Icc]
    omega
  have hp₁₂ : p₁ ∉ insert p₂ R₀ := by
    rw [Finset.mem_insert, not_or]
    refine ⟨?_, hp₁_not⟩
    intro h
    injection h with h1 _
    omega
  have hsub : insert p₁ (insert p₂ R₀) ⊆ R₁ := by
    intro p hp
    simp only [Finset.mem_insert] at hp
    simp only [R₁, R₀, p₁, p₂, mem_repIcc, mem_A_Icc] at hp ⊢
    rcases hp with rfl | rfl | ⟨hp_sum, ⟨⟨_, hp1y⟩, hp1A⟩, ⟨⟨_, hp2y⟩, hp2A⟩⟩
    · exact ⟨by omega, ⟨⟨Nat.zero_le x, by omega⟩, hx⟩, ⟨⟨Nat.zero_le (y + d), by omega⟩, hyd⟩⟩
    · exact ⟨by omega, ⟨⟨Nat.zero_le (y + d), by omega⟩, hyd⟩, ⟨⟨Nat.zero_le x, by omega⟩, hx⟩⟩
    · exact ⟨hp_sum, ⟨⟨Nat.zero_le p.1, by omega⟩, hp1A⟩, ⟨⟨Nat.zero_le p.2, by omega⟩, hp2A⟩⟩
  have hcard : (insert p₁ (insert p₂ R₀)).card = R₀.card + 2 := by
    rw [Finset.card_insert_of_notMem hp₁₂, Finset.card_insert_of_notMem hp₂_not]
  have hle := Finset.card_le_card hsub
  omega

/-- Any `x' ∈ Z A s y` gives `s ≤ sumRep A (x' + y)`. -/
lemma le_sumRep_of_mem_Z {A : Set ℕ} {s y x' : ℕ} (h : x' ∈ Z A s y) :
    s ≤ sumRep A (x' + y) := by
  rw [mem_Z] at h
  exact le_trans h.2.2 (card_repIcc_le_sumRep A y (x' + y))

/-- Base stratum (`s = 2`): for any `y ∈ A` and `x' ∈ A` with `x' < y`, `x' ∈ Z A 2 y`. -/
lemma mem_Z_two {A : Set ℕ} {y x' : ℕ} (hx' : x' ∈ A) (hy : y ∈ A) (hxy : x' < y) :
    x' ∈ Z A 2 y := by
  rw [mem_Z]
  refine ⟨⟨Nat.zero_le x', by omega⟩, hx', ?_⟩
  let T : Finset (ℕ × ℕ) := {(x', y), (y, x')}
  have hcard : T.card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [← hcard]
  refine Finset.card_le_card (fun p hp => ?_)
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
  rw [mem_repIcc, mem_A_Icc, mem_A_Icc]
  rcases hp with rfl | rfl
  · exact ⟨by omega, ⟨⟨Nat.zero_le x', by omega⟩, hx'⟩, ⟨⟨Nat.zero_le y, by omega⟩, hy⟩⟩
  · exact ⟨by omega, ⟨⟨Nat.zero_le y, by omega⟩, hy⟩, ⟨⟨Nat.zero_le x', by omega⟩, hx'⟩⟩

/-- The cutoff representation count `W A u v = (repIcc A (max u v) (u + v)).card`. -/
noncomputable def W (A : Set ℕ) (u v : ℕ) : ℕ :=
  (repIcc A (max u v) (u + v)).card

lemma W_symm (A : Set ℕ) (u v : ℕ) : W A u v = W A v u := by
  simp only [W, Nat.max_comm u v, Nat.add_comm u v]

lemma W_le_sumRep (A : Set ℕ) (u v : ℕ) : W A u v ≤ sumRep A (u + v) :=
  card_repIcc_le_sumRep A (max u v) (u + v)

lemma two_le_W {A : Set ℕ} {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) :
    2 ≤ W A u v := by
  rw [W]
  let T : Finset (ℕ × ℕ) := {(u, v), (v, u)}
  have hcard : T.card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [← hcard]
  refine Finset.card_le_card (fun p hp => ?_)
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
  rw [mem_repIcc, mem_A_Icc, mem_A_Icc]
  rcases hp with rfl | rfl
  · exact ⟨by omega, ⟨⟨Nat.zero_le u, le_max_left u v⟩, hu⟩, ⟨⟨Nat.zero_le v, le_max_right u v⟩, hv⟩⟩
  · exact ⟨by omega, ⟨⟨Nat.zero_le v, le_max_right u v⟩, hv⟩, ⟨⟨Nat.zero_le u, le_max_left u v⟩, hu⟩⟩

/-- Universal Shift Promotion Lemma: for any `x < y` and `1 ≤ d` with `x ∈ A` and `y + d ∈ A`,
`W A (x + d) y + 2 ≤ W A x (y + d)`. -/
lemma W_add_two_le_W_shift {A : Set ℕ} {x y d : ℕ}
    (hxy : x < y) (hd : 1 ≤ d) (hx : x ∈ A) (hyd : y + d ∈ A) :
    W A (x + d) y + 2 ≤ W A x (y + d) := by
  simp only [W]
  have hsum : x + d + y = x + (y + d) := by omega
  rw [hsum]
  let R₀ := repIcc A (max (x + d) y) (x + (y + d))
  let R₁ := repIcc A (max x (y + d)) (x + (y + d))
  change R₀.card + 2 ≤ R₁.card
  let p₁ : ℕ × ℕ := (x, y + d)
  let p₂ : ℕ × ℕ := (y + d, x)
  have hmax₀ : max (x + d) y < y + d := by omega
  have hmax₁ : max x (y + d) = y + d := by omega
  have hp₁_not : p₁ ∉ R₀ := by
    simp only [R₀, p₁, mem_repIcc, mem_A_Icc]
    omega
  have hp₂_not : p₂ ∉ R₀ := by
    simp only [R₀, p₂, mem_repIcc, mem_A_Icc]
    omega
  have hp₁₂ : p₁ ∉ insert p₂ R₀ := by
    rw [Finset.mem_insert, not_or]
    refine ⟨?_, hp₁_not⟩
    intro h
    injection h with h1 _
    omega
  have hsub : insert p₁ (insert p₂ R₀) ⊆ R₁ := by
    intro p hp
    simp only [Finset.mem_insert] at hp
    simp only [R₁, R₀, p₁, p₂, mem_repIcc, mem_A_Icc] at hp ⊢
    rcases hp with rfl | rfl | ⟨hp_sum, ⟨⟨_, hp1y⟩, hp1A⟩, ⟨⟨_, hp2y⟩, hp2A⟩⟩
    · exact ⟨by omega, ⟨⟨Nat.zero_le x, by omega⟩, hx⟩, ⟨⟨Nat.zero_le (y + d), by omega⟩, hyd⟩⟩
    · exact ⟨by omega, ⟨⟨Nat.zero_le (y + d), by omega⟩, hyd⟩, ⟨⟨Nat.zero_le x, by omega⟩, hx⟩⟩
    · exact ⟨hp_sum, ⟨⟨Nat.zero_le p.1, by omega⟩, hp1A⟩, ⟨⟨Nat.zero_le p.2, by omega⟩, hp2A⟩⟩
  have hcard : (insert p₁ (insert p₂ R₀)).card = R₀.card + 2 := by
    rw [Finset.card_insert_of_notMem hp₁₂, Finset.card_insert_of_notMem hp₂_not]
  have hle := Finset.card_le_card hsub
  omega

/-- Multi-scale difference concentration forces arbitrarily large difference fibers `shiftSet`. -/
lemma exists_shiftSet_card_ge {A : Set ℕ} {n₀ K : ℕ}
    (hn₀ : ∀ n ≥ n₀, 1 ≤ sumRep A n) (hK : ∀ n, sumRep A n ≤ K) (M₀ : ℕ) :
    ∃ N d : ℕ, 1 ≤ d ∧ M₀ ≤ (shiftSet (A_Icc A 0 N) d).card := by
  let J : ℕ := 27 * K * (2 * M₀ + 1) + 1
  have hJ_def : J = 27 * K * (2 * M₀ + 1) + 1 := rfl
  let L : ℕ := n₀ + 3 * K * 4 ^ J + 1
  have hL_def : L = n₀ + 3 * K * 4 ^ J + 1 := rfl
  have hL : 1 ≤ L := by omega
  have hn₀L : n₀ ≤ 2 * L + 1 := by omega
  let N : ℕ := 4 ^ J * L
  have hN_def : N = 4 ^ J * L := rfl
  have hS_sq : (A_Icc A 0 N).card ^ 2 ≤ L ^ 2 := by
    have h1 := card_A_Icc_sq_le hK 0 N
    rw [zero_add] at h1
    have h4J : 1 ≤ 4 ^ J := Nat.one_le_pow J 4 (by omega)
    nlinarith
  have hS_le : (A_Icc A 0 N).card ≤ L := by nlinarith
  have hmul := mul_le_diffPairs_A_Icc hn₀ hK (J := J) hL hn₀L
  rw [← hN_def] at hmul
  have hdiff : M₀ * L ≤ (diffPairs (A_Icc A 0 N) L).card := by
    nlinarith
  have hsum := le_trans hdiff (card_diffPairs_le_sum_shiftSet (A_Icc A 0 N) L)
  by_contra! hall
  have hstep : ∀ d ∈ Finset.Icc 1 L, (shiftSet (A_Icc A 0 N) d).card + 1 ≤ M₀ := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have := hall N d hd.1
    omega
  have hsum_upper : (∑ d ∈ Finset.Icc 1 L, (shiftSet (A_Icc A 0 N) d).card) + L ≤ M₀ * L := by
    have h2 := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Nat.card_Icc,
        smul_eq_mul, smul_eq_mul] at h2
    have : L + 1 - 1 = L := by omega
    rw [this] at h2
    linarith
  omega

/-- Every asymptotic additive basis of order 2 has `sumRep A n ≥ 4` infinitely often
(finitary form: `∃ n, 4 ≤ sumRep A n`). -/
lemma exists_four_le_sumRep {A : Set ℕ} {n₀ K : ℕ}
    (hn₀ : ∀ n ≥ n₀, 1 ≤ sumRep A n) (hK : ∀ n, sumRep A n ≤ K) :
    ∃ n : ℕ, 4 ≤ sumRep A n := by
  rcases exists_shiftSet_card_ge hn₀ hK 3 with ⟨N, d, hd, hcard⟩
  have hT_nonempty : (shiftSet (A_Icc A 0 N) d).Nonempty := Finset.card_pos.mp (by omega)
  let x := (shiftSet (A_Icc A 0 N) d).min' hT_nonempty
  have hx : x ∈ shiftSet (A_Icc A 0 N) d := Finset.min'_mem _ hT_nonempty
  have hT₁ : 2 ≤ ((shiftSet (A_Icc A 0 N) d).erase x).card := by
    have := Finset.card_erase_of_mem hx
    omega
  have hT₂ : 1 ≤ (((shiftSet (A_Icc A 0 N) d).erase x).erase (x + d)).card := by
    have := Finset.pred_card_le_card_erase (s := (shiftSet (A_Icc A 0 N) d).erase x) (a := x + d)
    omega
  rcases Finset.card_pos.mp hT₂ with ⟨y, hy₂⟩
  have hy₁ : y ∈ (shiftSet (A_Icc A 0 N) d).erase x := Finset.mem_of_mem_erase hy₂
  have hy_ne_xd : y ≠ x + d := Finset.ne_of_mem_erase hy₂
  have hy : y ∈ shiftSet (A_Icc A 0 N) d := Finset.mem_of_mem_erase hy₁
  have hy_ne_x : y ≠ x := Finset.ne_of_mem_erase hy₁
  have hxy : x < y := lt_of_le_of_ne (Finset.min'_le _ y hy) hy_ne_x.symm
  exact ⟨x + y + d, four_le_sumRep_of_mem_shiftSet hd hx hy hxy hy_ne_xd⟩

/-- Set-level difference fiber `setShift A d = {x ∈ A | x + d ∈ A}`. -/
def setShift (A : Set ℕ) (d : ℕ) : Set ℕ :=
  {x ∈ A | x + d ∈ A}

@[simp]
lemma mem_setShift {A : Set ℕ} {d x : ℕ} :
    x ∈ setShift A d ↔ x ∈ A ∧ x + d ∈ A := Iff.rfl

/-- Difference-Set Representation Boost Lemma: for any `A : Set ℕ`, `1 ≤ d`, and `m : ℕ`,
if `1 ≤ sumRep (setShift A d) m`, then `sumRep (setShift A d) m + 1 ≤ sumRep A (m + d)`. -/
lemma sumRep_setShift_add_one_le {A : Set ℕ} {d m : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ sumRep (setShift A d) m) :
    sumRep (setShift A d) m + 1 ≤ sumRep A (m + d) := by
  rw [sumRep_def] at hm ⊢
  rw [sumRep_def]
  set R₀ := (antidiagonal m).filter (fun p => p.1 ∈ setShift A d ∧ p.2 ∈ setShift A d)
  set R₁ := (antidiagonal (m + d)).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)
  let f₁ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.2 + d)
  have hf₁_inj : Function.Injective f₁ := by
    intro p₁ p₂ h
    dsimp [f₁] at h
    injection h with h1 h2
    exact Prod.ext h1 (by omega)
  have himg_card : (R₀.image f₁).card = R₀.card := Finset.card_image_of_injective R₀ hf₁_inj
  have hR₀_nonempty : R₀.Nonempty := Finset.card_pos.mp (by omega)
  let X := R₀.image Prod.fst
  have hX_nonempty : X.Nonempty := hR₀_nonempty.image Prod.fst
  let x_max := X.max' hX_nonempty
  have hx_max : x_max ∈ X := Finset.max'_mem X hX_nonempty
  rcases Finset.mem_image.mp hx_max with ⟨p_max, hp_max, hp_fst⟩
  let q : ℕ × ℕ := (p_max.1 + d, p_max.2)
  have hq_not_mem : q ∉ R₀.image f₁ := by
    intro hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, hp_eq⟩
    dsimp [f₁, q] at hp_eq
    injection hp_eq with h1 _
    have hp_in_X : p.1 ∈ X := Finset.mem_image_of_mem Prod.fst hp
    have hp_le : p.1 ≤ x_max := Finset.le_max' X p.1 hp_in_X
    omega
  have hsub : insert q (R₀.image f₁) ⊆ R₁ := by
    intro r hr
    rw [Finset.mem_insert, Finset.mem_image] at hr
    rcases hr with rfl | ⟨p, hp, rfl⟩
    · have hp := Finset.mem_filter.mp hp_max
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      refine Finset.mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr ?_,
        hp.2.1.2, hp.2.2.1⟩
      dsimp [q]
      omega
    · have hp := Finset.mem_filter.mp hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      refine Finset.mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr ?_,
        hp.2.1.1, hp.2.2.2⟩
      dsimp [f₁]
      omega
  have hcard : (insert q (R₀.image f₁)).card = R₀.card + 1 := by
    rw [Finset.card_insert_of_notMem hq_not_mem, himg_card]
  have hle := Finset.card_le_card hsub
  omega

/-- Iterated difference fiber `iterShift A [d₁, ..., dₖ]`. -/
def iterShift (A : Set ℕ) : List ℕ → Set ℕ
  | [] => A
  | d :: ds => setShift (iterShift A ds) d

/-- Iterated Difference-Set Representation Boost Lemma: for any list of positive steps `ds`,
if `1 ≤ sumRep (iterShift A ds) m`, then
`sumRep (iterShift A ds) m + ds.length ≤ sumRep A (m + ds.sum)`. -/
lemma sumRep_iterShift_add_length_le {A : Set ℕ} {ds : List ℕ}
    (hds : ∀ d ∈ ds, 1 ≤ d) {m : ℕ} (hm : 1 ≤ sumRep (iterShift A ds) m) :
    sumRep (iterShift A ds) m + ds.length ≤ sumRep A (m + ds.sum) := by
  induction ds generalizing m with
  | nil =>
    simp [iterShift]
  | cons d ds ih =>
    simp only [iterShift, List.length_cons, List.sum_cons] at hm ⊢
    have hd : 1 ≤ d := hds d List.mem_cons_self
    have hds' : ∀ d' ∈ ds, 1 ≤ d' := fun d' hd' => hds d' (List.mem_cons_of_mem d hd')
    have hstep := sumRep_setShift_add_one_le hd hm
    have hm' : 1 ≤ sumRep (iterShift A ds) (m + d) := by omega
    have hrec := ih hds' hm'
    have hadd : m + d + ds.sum = m + (d + ds.sum) := by omega
    rw [hadd] at hrec
    omega

/-- If `iterShift A ds` contains any element `x` (i.e., `A` contains the Hilbert cube
`x + {0, d₁} + ⋯ + {0, dₖ}`), then `ds.length + 1 ≤ sumRep A (x + x + ds.sum)`. -/
lemma length_add_one_le_sumRep_of_mem_iterShift {A : Set ℕ} {ds : List ℕ}
    (hds : ∀ d ∈ ds, 1 ≤ d) {x : ℕ} (hx : x ∈ iterShift A ds) :
    ds.length + 1 ≤ sumRep A (x + x + ds.sum) := by
  have hm : 1 ≤ sumRep (iterShift A ds) (x + x) :=
    sumRep_pos_of_mem_add ⟨x, hx, x, hx, rfl⟩
  have h := sumRep_iterShift_add_length_le hds hm
  omega

/-- A pair `(u, v)` has a palindromic step chain `ds = [d₁, ..., dₖ]` in `A` if it is obtained
from an inner pair `x' < y` in `A` by successively shifting `(x + d, y) ↦ (x, y + d)` in `A × A`. -/
inductive HasPalindromicChain (A : Set ℕ) : List ℕ → ℕ → ℕ → Prop
  | nil {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) :
      HasPalindromicChain A [] x y
  | cons {d : ℕ} {ds : List ℕ} {x y : ℕ}
      (hd : 1 ≤ d) (hx : x ∈ A) (hyd : y + d ∈ A)
      (h : HasPalindromicChain A ds (x + d) y) :
      HasPalindromicChain A (d :: ds) x (y + d)

/-- Palindromic Chain Theorem: if `HasPalindromicChain A ds u v`, then
`u ∈ Z A (2 * ds.length + 2) v` and `2 * ds.length + 2 ≤ sumRep A (u + v)`. -/
lemma mem_Z_of_hasPalindromicChain {A : Set ℕ} {ds : List ℕ} {u v : ℕ}
    (h : HasPalindromicChain A ds u v) :
    u ∈ Z A (2 * ds.length + 2) v := by
  induction h with
  | nil hx hy hxy =>
    exact mem_Z_two hx hy hxy
  | cons hd hx hyd _ ih =>
    simp only [List.length_cons, Nat.mul_add]
    exact mem_Z_add_two_of_shift hd hx hyd ih

lemma le_sumRep_of_hasPalindromicChain {A : Set ℕ} {ds : List ℕ} {u v : ℕ}
    (h : HasPalindromicChain A ds u v) :
    2 * ds.length + 2 ≤ sumRep A (u + v) :=
  le_sumRep_of_mem_Z (mem_Z_of_hasPalindromicChain h)

/-- Forward chain predicate: `inChain A [d₁, ..., dₖ] x` means
`x ∈ A`, `x + d₁ ∈ A`, ..., `x + d₁ + ⋯ + dₖ ∈ A`. -/
def inChain (A : Set ℕ) : List ℕ → ℕ → Prop
  | [], x => x ∈ A
  | d :: ds, x => x ∈ A ∧ inChain A ds (x + d)

/-- Reversed chain predicate: `inRevChain A [d₁, ..., dₖ] y` means
`y ∈ A`, `y + dₖ ∈ A`, ..., `y + dₖ + ⋯ + d₁ ∈ A`. -/
def inRevChain (A : Set ℕ) : List ℕ → ℕ → Prop
  | [], y => y ∈ A
  | d :: ds, y => inRevChain A ds y ∧ (y + ds.sum) + d ∈ A

/-- Chain Doubling Theorem: any forward chain `inChain A ds x` and reversed chain
`inRevChain A ds y` with `x + ds.sum < y` form a palindromic chain and yield
`2 * ds.length + 2 ≤ sumRep A (x + y + ds.sum)`. -/
lemma hasPalindromicChain_of_inChain_inRevChain {A : Set ℕ} {ds : List ℕ}
    (hds : ∀ d ∈ ds, 1 ≤ d) {x y : ℕ}
    (hx : inChain A ds x) (hy : inRevChain A ds y) (hxy : x + ds.sum < y) :
    HasPalindromicChain A ds x (y + ds.sum) := by
  induction ds generalizing x with
  | nil =>
    simp only [inChain, inRevChain, List.sum_nil, add_zero] at hx hy hxy ⊢
    exact HasPalindromicChain.nil hx hy hxy
  | cons d ds ih =>
    simp only [inChain, inRevChain, List.sum_cons] at hx hy hxy ⊢
    have hd : 1 ≤ d := hds d List.mem_cons_self
    have hds' : ∀ d' ∈ ds, 1 ≤ d' := fun d' hd' => hds d' (List.mem_cons_of_mem d hd')
    have hxy' : x + d + ds.sum < y := by omega
    have hrec := ih hds' hx.2 hy.1 hxy'
    have hsum : y + (d + ds.sum) = (y + ds.sum) + d := by omega
    rw [hsum]
    exact HasPalindromicChain.cons hd hx.1 hy.2 hrec

lemma le_sumRep_of_inChain_inRevChain {A : Set ℕ} {ds : List ℕ}
    (hds : ∀ d ∈ ds, 1 ≤ d) {x y : ℕ}
    (hx : inChain A ds x) (hy : inRevChain A ds y) (hxy : x + ds.sum < y) :
    2 * ds.length + 2 ≤ sumRep A (x + y + ds.sum) := by
  have h := le_sumRep_of_hasPalindromicChain (hasPalindromicChain_of_inChain_inRevChain hds hx hy hxy)
  have hsum : x + (y + ds.sum) = x + y + ds.sum := by omega
  rwa [hsum] at h

/-- Cartesian Product Promotion Theorem: if `U × V ⊆ Z A s` with `U, V ⊆ A`, then for any
`d ≥ 1`, setting `U' = shiftSet U d` and `V' = (shiftSet V d).image (· + d)` gives
`U' ⊆ A`, `V' ⊆ A`, and `U' × V' ⊆ Z A (s + 2)`. -/
lemma cartesian_shiftSet_Z_add_two {A : Set ℕ} {U V : Finset ℕ} {s d : ℕ}
    (hd : 1 ≤ d) (hUA : ∀ u ∈ U, u ∈ A) (hVA : ∀ v ∈ V, v ∈ A)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, u ∈ Z A s v) :
    (∀ u' ∈ shiftSet U d, u' ∈ A) ∧
    (∀ v' ∈ (shiftSet V d).image (· + d), v' ∈ A) ∧
    (∀ u' ∈ shiftSet U d, ∀ v' ∈ (shiftSet V d).image (· + d), u' ∈ Z A (s + 2) v') := by
  refine ⟨?_, ?_, ?_⟩
  · intro u' hu'
    rw [mem_shiftSet] at hu'
    exact hUA u' hu'.1
  · intro v' hv'
    rcases Finset.mem_image.mp hv' with ⟨y, hy, rfl⟩
    rw [mem_shiftSet] at hy
    exact hVA (y + d) hy.2
  · intro u' hu' v' hv'
    rw [mem_shiftSet] at hu'
    rcases Finset.mem_image.mp hv' with ⟨y, hy, rfl⟩
    rw [mem_shiftSet] at hy
    exact mem_Z_add_two_of_shift hd (hUA u' hu'.1) (hVA (y + d) hy.2) (hUV (u' + d) hu'.2 y hy.1)

/-- Base Cartesian Product Theorem: for any disjoint intervals `[a, b]` and `[c, d]` with `b < c`,
`(A_Icc A a b) × (A_Icc A c d) ⊆ Z A 2`. -/
lemma cartesian_A_Icc_Z_two {A : Set ℕ} (a b c d : ℕ) (hbc : b < c) :
    (∀ u ∈ A_Icc A a b, u ∈ A) ∧
    (∀ v ∈ A_Icc A c d, v ∈ A) ∧
    (∀ u ∈ A_Icc A a b, ∀ v ∈ A_Icc A c d, u ∈ Z A 2 v) := by
  refine ⟨fun u hu => (mem_A_Icc.mp hu).2, fun v hv => (mem_A_Icc.mp hv).2, ?_⟩
  intro u hu v hv
  rw [mem_A_Icc] at hu hv
  exact mem_Z_two hu.2 hv.2 (by omega)

/-- Downward shift of `U` into `A`: `U_next A U d = {u - d : u ∈ U, d ≤ u, u - d ∈ A}`. -/
noncomputable def U_next (A : Set ℕ) (U : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (U.filter (fun u => d ≤ u ∧ u - d ∈ A)).image (· - d)

/-- Upward shift of `V` into `A`: `V_next A V d = {v + d : v ∈ V, v + d ∈ A}`. -/
noncomputable def V_next (A : Set ℕ) (V : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (V.filter (fun v => v + d ∈ A)).image (· + d)

/-- Stronger Cartesian Product Promotion Theorem: if `U × V ⊆ Z A s`, then for any `d ≥ 1`,
`(U_next A U d) × (V_next A V d) ⊆ Z A (s + 2)` (requiring only `u - d ∈ A` and `v + d ∈ A`,
not `u - d ∈ U` or `v + d ∈ V`). -/
lemma cartesian_next_Z_add_two {A : Set ℕ} {U V : Finset ℕ} {s d : ℕ}
    (hd : 1 ≤ d) (hUV : ∀ u ∈ U, ∀ v ∈ V, u ∈ Z A s v) :
    (∀ u' ∈ U_next A U d, u' ∈ A) ∧
    (∀ v' ∈ V_next A V d, v' ∈ A) ∧
    (∀ u' ∈ U_next A U d, ∀ v' ∈ V_next A V d, u' ∈ Z A (s + 2) v') := by
  refine ⟨?_, ?_, ?_⟩
  · intro u' hu'
    rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
    exact (Finset.mem_filter.mp hu).2.2
  · intro v' hv'
    rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.mp hv).2
  · intro u' hu' v' hv'
    rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
    rcases Finset.mem_filter.mp hu with ⟨huU, hdu, hudA⟩
    rcases Finset.mem_filter.mp hv with ⟨hvV, hvdA⟩
    have hu_eq : u - d + d = u := by omega
    refine mem_Z_add_two_of_shift hd hudA hvdA ?_
    rw [hu_eq]
    exact hUV u huU v hvV

/-- Iterated downward shift of `U₀` along a list of steps `ds`. -/
noncomputable def U_iter (A : Set ℕ) (U₀ : Finset ℕ) : List ℕ → Finset ℕ
  | [] => U₀
  | d :: ds => U_next A (U_iter A U₀ ds) d

/-- Iterated upward shift of `V₀` along a list of steps `ds`. -/
noncomputable def V_iter (A : Set ℕ) (V₀ : Finset ℕ) : List ℕ → Finset ℕ
  | [] => V₀
  | d :: ds => V_next A (V_iter A V₀ ds) d

/-- Iterated Cartesian Product Promotion Theorem: starting from any disjoint intervals
`[a, b]` and `[c, e]` with `b < c`, for any list of positive steps `ds`,
`(U_iter A (A_Icc A a b) ds) × (V_iter A (A_Icc A c e) ds) ⊆ Z A (2 * ds.length + 2)`. -/
lemma cartesian_iter_Z {A : Set ℕ} {a b c e : ℕ} (hbc : b < c) {ds : List ℕ}
    (hds : ∀ d ∈ ds, 1 ≤ d) :
    ∀ u ∈ U_iter A (A_Icc A a b) ds, ∀ v ∈ V_iter A (A_Icc A c e) ds,
      u ∈ Z A (2 * ds.length + 2) v := by
  induction ds with
  | nil =>
    simp only [U_iter, V_iter, List.length_nil, mul_zero, zero_add]
    exact (cartesian_A_Icc_Z_two a b c e hbc).2.2
  | cons d ds ih =>
    simp only [U_iter, V_iter, List.length_cons, Nat.mul_add]
    have hd : 1 ≤ d := hds d List.mem_cons_self
    have hds' : ∀ d' ∈ ds, 1 ≤ d' := fun d' hd' => hds d' (List.mem_cons_of_mem d hd')
    exact (cartesian_next_Z_add_two hd (ih hds')).2.2

/-- If `U_iter A (A_Icc A a b) ds` and `V_iter A (A_Icc A c e) ds` are both nonempty
(`b < c`, `∀ d ∈ ds, 1 ≤ d`), then `∃ n, 2 * ds.length + 2 ≤ sumRep A n`. -/
lemma exists_le_sumRep_of_U_iter_V_iter_nonempty {A : Set ℕ} {a b c e : ℕ} (hbc : b < c)
    {ds : List ℕ} (hds : ∀ d ∈ ds, 1 ≤ d)
    (hU : (U_iter A (A_Icc A a b) ds).Nonempty)
    (hV : (V_iter A (A_Icc A c e) ds).Nonempty) :
    ∃ n : ℕ, 2 * ds.length + 2 ≤ sumRep A n := by
  rcases hU with ⟨u, hu⟩
  rcases hV with ⟨v, hv⟩
  exact ⟨u + v, le_sumRep_of_mem_Z (cartesian_iter_Z hbc hds u hu v hv)⟩

/-- General Cutoff Promotion Lemma: for any cutoff `M < m` and `u ≤ M` with `u ∈ A` and `m ∈ A`,
if `s ≤ (repIcc A M (u + m)).card`, then `u ∈ Z A (s + 2) m`. -/
lemma mem_Z_add_two_of_repIcc {A : Set ℕ} {s M u m : ℕ}
    (huM : u ≤ M) (hMm : M < m) (hu : u ∈ A) (hm : m ∈ A)
    (hs : s ≤ (repIcc A M (u + m)).card) :
    u ∈ Z A (s + 2) m := by
  rw [mem_Z]
  refine ⟨⟨Nat.zero_le u, by omega⟩, hu, ?_⟩
  let R₀ := repIcc A M (u + m)
  let R₁ := repIcc A m (u + m)
  change s ≤ R₀.card at hs
  change s + 2 ≤ R₁.card
  let p₁ : ℕ × ℕ := (u, m)
  let p₂ : ℕ × ℕ := (m, u)
  have hp₁_not : p₁ ∉ R₀ := by
    simp only [R₀, p₁, mem_repIcc, mem_A_Icc]
    omega
  have hp₂_not : p₂ ∉ R₀ := by
    simp only [R₀, p₂, mem_repIcc, mem_A_Icc]
    omega
  have hp₁₂ : p₁ ∉ insert p₂ R₀ := by
    rw [Finset.mem_insert, not_or]
    refine ⟨?_, hp₁_not⟩
    intro h
    injection h with h1 _
    omega
  have hsub : insert p₁ (insert p₂ R₀) ⊆ R₁ := by
    intro p hp
    simp only [Finset.mem_insert] at hp
    simp only [R₁, R₀, p₁, p₂, mem_repIcc, mem_A_Icc] at hp ⊢
    rcases hp with rfl | rfl | ⟨hp_sum, ⟨⟨_, hp1y⟩, hp1A⟩, ⟨⟨_, hp2y⟩, hp2A⟩⟩
    · exact ⟨by omega, ⟨⟨Nat.zero_le u, by omega⟩, hu⟩, ⟨⟨Nat.zero_le m, by omega⟩, hm⟩⟩
    · exact ⟨by omega, ⟨⟨Nat.zero_le m, by omega⟩, hm⟩, ⟨⟨Nat.zero_le u, by omega⟩, hu⟩⟩
    · exact ⟨hp_sum, ⟨⟨Nat.zero_le p.1, by omega⟩, hp1A⟩, ⟨⟨Nat.zero_le p.2, by omega⟩, hp2A⟩⟩
  have hcard : (insert p₁ (insert p₂ R₀)).card = R₀.card + 2 := by
    rw [Finset.card_insert_of_notMem hp₁₂, Finset.card_insert_of_notMem hp₂_not]
  have hle := Finset.card_le_card hsub
  omega

/-- Cross-scale representations `(u, m)` of `n` with `u ∈ A ∩ [0, M]` and `m ∈ A ∩ [M + 1, 2M]`. -/
noncomputable def crossRep (A : Set ℕ) (M n : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter (fun p => p.1 ∈ A_Icc A 0 M ∧ p.2 ∈ A_Icc A (M + 1) (2 * M))

@[simp]
lemma mem_crossRep {A : Set ℕ} {M n : ℕ} {p : ℕ × ℕ} :
    p ∈ crossRep A M n ↔
      p.1 + p.2 = n ∧ p.1 ∈ A_Icc A 0 M ∧ p.2 ∈ A_Icc A (M + 1) (2 * M) := by
  rw [crossRep, Finset.mem_filter, HasAntidiagonal.mem_antidiagonal]

/-- Every cross-scale representation `(u, m) ∈ crossRep A M n` of `n` with
`s ≤ (repIcc A M n).card` promotes `u` into `Z A (s + 2) m`. -/
lemma mem_Z_add_two_of_mem_crossRep {A : Set ℕ} {s M n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ crossRep A M n) (hs : s ≤ (repIcc A M n).card) :
    p.1 ∈ Z A (s + 2) p.2 := by
  rw [mem_crossRep, mem_A_Icc, mem_A_Icc] at hp
  rcases hp with ⟨rfl, ⟨⟨_, hp1M⟩, hp1A⟩, ⟨⟨hp2M, _⟩, hp2A⟩⟩
  exact mem_Z_add_two_of_repIcc hp1M (by omega) hp1A hp2A hs

/-- Exact Hole-Covering & Cutoff Upper Bound on `[0, 2M]`: for all `n ≤ 2 * M`,
`sumRep A n ≤ (repIcc A M n).card + 2 * (crossRep A M n).card`. -/
lemma sumRep_le_card_repIcc_add_two_mul_crossRep (A : Set ℕ) {M n : ℕ} (hn : n ≤ 2 * M) :
    sumRep A n ≤ (repIcc A M n).card + 2 * (crossRep A M n).card := by
  rw [sumRep_def]
  let R := (antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)
  change R.card ≤ (repIcc A M n).card + 2 * (crossRep A M n).card
  let C_swap := (crossRep A M n).image Prod.swap
  have hswap_card : C_swap.card ≤ (crossRep A M n).card := Finset.card_image_le
  have hsub : R ⊆ repIcc A M n ∪ (crossRep A M n ∪ C_swap) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp'
    rcases hp' with ⟨hsum, hp1A, hp2A⟩
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h1 : p.1 ≤ M
    · by_cases h2 : p.2 ≤ M
      · left
        rw [mem_repIcc, mem_A_Icc, mem_A_Icc]
        exact ⟨hsum, ⟨⟨Nat.zero_le p.1, h1⟩, hp1A⟩, ⟨⟨Nat.zero_le p.2, h2⟩, hp2A⟩⟩
      · right; left
        rw [mem_crossRep, mem_A_Icc, mem_A_Icc]
        exact ⟨hsum, ⟨⟨Nat.zero_le p.1, h1⟩, hp1A⟩, ⟨⟨by omega, by omega⟩, hp2A⟩⟩
    · right; right
      rw [Finset.mem_image]
      refine ⟨(p.2, p.1), ?_, Prod.swap_prod_mk⟩
      rw [mem_crossRep, mem_A_Icc, mem_A_Icc]
      exact ⟨by omega, ⟨⟨Nat.zero_le p.2, by omega⟩, hp2A⟩, ⟨⟨by omega, by omega⟩, hp1A⟩⟩
  have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcard2 := Finset.card_union_le (crossRep A M n) C_swap
  omega

/-- If `n ≤ 2 * M`, `1 ≤ sumRep A n`, and `(repIcc A M n).card = 0`, then `crossRep A M n`
is nonempty (every hole of `A_M + A_M` in `[0, 2M]` is covered by `crossRep A M n`). -/
lemma crossRep_nonempty_of_repIcc_eq_zero {A : Set ℕ} {M n : ℕ}
    (hn : n ≤ 2 * M) (hpos : 1 ≤ sumRep A n) (hzero : (repIcc A M n).card = 0) :
    (crossRep A M n).Nonempty := by
  have h := sumRep_le_card_repIcc_add_two_mul_crossRep A hn
  exact Finset.card_pos.mp (by omega)

/-- Representation Doubling Lemma: if `B ⊆ setShift A d` is `d`-free
(`∀ x ∈ B, x + d ∉ B`), then for every `m : ℕ`, `2 * sumRep B m ≤ sumRep A (m + d)`. -/
lemma two_mul_sumRep_le_sumRep_add {A B : Set ℕ} {d : ℕ}
    (hB : B ⊆ setShift A d) (hfree : ∀ x ∈ B, x + d ∉ B) (m : ℕ) :
    2 * sumRep B m ≤ sumRep A (m + d) := by
  rw [sumRep_def, sumRep_def]
  set R₀ := (antidiagonal m).filter (fun p => p.1 ∈ B ∧ p.2 ∈ B)
  set R₁ := (antidiagonal (m + d)).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)
  let f₁ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.2 + d)
  let f₂ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + d, p.2)
  have hf₁_inj : Function.Injective f₁ := by
    intro p₁ p₂ h; dsimp [f₁] at h; injection h with h1 h2; exact Prod.ext h1 (by omega)
  have hf₂_inj : Function.Injective f₂ := by
    intro p₁ p₂ h; dsimp [f₂] at h; injection h with h1 h2; exact Prod.ext (by omega) h2
  have hcard₁ : (R₀.image f₁).card = R₀.card := Finset.card_image_of_injective R₀ hf₁_inj
  have hcard₂ : (R₀.image f₂).card = R₀.card := Finset.card_image_of_injective R₀ hf₂_inj
  have hdisj : Disjoint (R₀.image f₁) (R₀.image f₂) := by
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, heq⟩
    dsimp [f₁, f₂] at heq
    injection heq with h1 _
    have hp₁B := (Finset.mem_filter.mp hp₁).2.1
    have hp₂B := (Finset.mem_filter.mp hp₂).2.1
    rw [← h1] at hp₁B
    exact hfree p₂.1 hp₂B hp₁B
  have hsub : R₀.image f₁ ∪ R₀.image f₂ ⊆ R₁ := by
    intro q hq
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hq
    rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · have hp' := Finset.mem_filter.mp hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp'
      have h1 := hB hp'.2.1
      have h2 := hB hp'.2.2
      refine Finset.mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr ?_, h1.1, h2.2⟩
      dsimp [f₁]; omega
    · have hp' := Finset.mem_filter.mp hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp'
      have h1 := hB hp'.2.1
      have h2 := hB hp'.2.2
      refine Finset.mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr ?_, h1.2, h2.1⟩
      dsimp [f₂]; omega
  have hcard_union := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_card hsub
  omega

/-- Parity-filtered difference fiber `setShiftParity A d r = {x ∈ setShift A d | (x / d) % 2 = r}`.
For `d ≥ 1`, this set is automatically `d`-free and partitions `setShift A d` into two pieces
(`r = 0` and `r = 1`), halving the maximum `sumRep` from `K` to `K / 2`. -/
def setShiftParity (A : Set ℕ) (d r : ℕ) : Set ℕ :=
  {x ∈ setShift A d | (x / d) % 2 = r}

lemma setShiftParity_d_free {A : Set ℕ} {d r : ℕ} (hd : 1 ≤ d) :
    ∀ x ∈ setShiftParity A d r, x + d ∉ setShiftParity A d r := by
  intro x hx hxd
  rcases hx with ⟨_, hxr⟩
  rcases hxd with ⟨_, hxdr⟩
  have hdiv : (x + d) / d = x / d + 1 := Nat.add_div_right x (by omega)
  rw [hdiv] at hxdr
  omega

lemma two_mul_sumRep_setShiftParity_le {A : Set ℕ} {d r : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    2 * sumRep (setShiftParity A d r) m ≤ sumRep A (m + d) :=
  two_mul_sumRep_le_sumRep_add (fun _ hx => hx.1) (setShiftParity_d_free hd) m

lemma sumRep_setShiftParity_le_div_two {A : Set ℕ} {K d r : ℕ}
    (hK : ∀ n, sumRep A n ≤ K) (hd : 1 ≤ d) (m : ℕ) :
    sumRep (setShiftParity A d r) m ≤ K / 2 := by
  have h1 := two_mul_sumRep_setShiftParity_le (A := A) (r := r) hd m
  have h2 := hK (m + d)
  omega

/-- Iterated parity-filtered difference fiber `iterShiftParity A [(d₁, r₁), ..., (dₜ, rₜ)]`.
Each step halves the upper bound `K` on `sumRep`. -/
def iterShiftParity (A : Set ℕ) : List (ℕ × ℕ) → Set ℕ
  | [] => A
  | dr :: drs => setShiftParity (iterShiftParity A drs) dr.1 dr.2

lemma sumRep_iterShiftParity_le {A : Set ℕ} {K : ℕ} (hK : ∀ n, sumRep A n ≤ K)
    {drs : List (ℕ × ℕ)} (hdrs : ∀ dr ∈ drs, 1 ≤ dr.1) (m : ℕ) :
    2 ^ drs.length * sumRep (iterShiftParity A drs) m ≤ K := by
  induction drs generalizing m with
  | nil =>
    simp only [iterShiftParity, List.length_nil, pow_zero, one_mul]
    exact hK m
  | cons dr drs ih =>
    simp only [iterShiftParity, List.length_cons, pow_succ]
    have hdr : 1 ≤ dr.1 := hdrs dr List.mem_cons_self
    have hdrs' : ∀ dr' ∈ drs, 1 ≤ dr'.1 :=
      fun dr' hdr' => hdrs dr' (List.mem_cons_of_mem dr hdr')
    have hstep := two_mul_sumRep_setShiftParity_le (A := iterShiftParity A drs)
      (r := dr.2) hdr m
    have hrec := ih hdrs' (m + dr.1)
    calc 2 ^ drs.length * 2 * sumRep (setShiftParity (iterShiftParity A drs) dr.1 dr.2) m
        = 2 ^ drs.length * (2 * sumRep (setShiftParity (iterShiftParity A drs) dr.1 dr.2) m) := by
          ring
      _ ≤ 2 ^ drs.length * sumRep (iterShiftParity A drs) (m + dr.1) :=
          Nat.mul_le_mul_left (2 ^ drs.length) hstep
      _ ≤ K := hrec

/-- If `x ≠ y` both belong to `iterShiftParity A drs` (`∀ dr ∈ drs, 1 ≤ dr.1`), then
`2 ^ (drs.length + 1) ≤ sumRep A (x + y + ...)`, so `2 ^ (drs.length + 1) ≤ K`. -/
lemma two_le_sumRep_of_ne {B : Set ℕ} {x y : ℕ} (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) :
    2 ≤ sumRep B (x + y) := by
  rw [sumRep_def]
  let T : Finset (ℕ × ℕ) := {(x, y), (y, x)}
  have hcard : T.card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [← hcard]
  refine Finset.card_le_card (fun p hp => ?_)
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact Finset.mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr rfl, hx, hy⟩
  · exact Finset.mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr (by omega), hy, hx⟩

/-- Recursive Inner Reduction Inequality: for any `1 ≤ d` and `x, y ∈ setShift A d` with `x + d < y`,
`x ∈ Z A ((repIcc A (y - 1) (x + y + d)).card + 4) (y + d)` and
`(repIcc A (y - 1) (x + y + d)).card + 4 ≤ sumRep A (x + y + d)`. -/
lemma card_repIcc_add_four_le_sumRep {A : Set ℕ} {d x y : ℕ}
    (hd : 1 ≤ d) (hx : x ∈ setShift A d) (hy : y ∈ setShift A d) (hxy : x + d < y) :
    (repIcc A (y - 1) (x + y + d)).card + 4 ≤ sumRep A (x + y + d) := by
  have h1 : x + d ∈ Z A ((repIcc A (y - 1) (x + d + y)).card + 2) y :=
    mem_Z_add_two_of_repIcc (by omega) (by omega) hx.2 hy.1 (le_refl _)
  have hsum1 : x + d + y = x + y + d := by omega
  rw [hsum1] at h1
  have h2 : x ∈ Z A ((repIcc A (y - 1) (x + y + d)).card + 2 + 2) (y + d) :=
    mem_Z_add_two_of_shift hd hx.1 hy.2 h1
  have h3 := le_sumRep_of_mem_Z h2
  have hsum2 : x + (y + d) = x + y + d := by omega
  rw [hsum2] at h3
  omega

/-- Monotonicity of `repIcc` in the cutoff `M`. -/
lemma repIcc_mono {A : Set ℕ} {M₁ M₂ n : ℕ} (hM : M₁ ≤ M₂) :
    repIcc A M₁ n ⊆ repIcc A M₂ n := by
  intro p hp
  rw [mem_repIcc, mem_A_Icc, mem_A_Icc] at hp ⊢
  exact ⟨hp.1, ⟨⟨hp.2.1.1.1, hp.2.1.1.2.trans hM⟩, hp.2.1.2⟩,
    ⟨⟨hp.2.2.1.1, hp.2.2.1.2.trans hM⟩, hp.2.2.2⟩⟩

lemma card_repIcc_mono {A : Set ℕ} {M₁ M₂ n : ℕ} (hM : M₁ ≤ M₂) :
    (repIcc A M₁ n).card ≤ (repIcc A M₂ n).card :=
  Finset.card_le_card (repIcc_mono hM)

/-- Cutoff-uniform form of `card_repIcc_add_four_le_sumRep`: for any `M` with `x + d ≤ M < y`,
`(repIcc A M (x + y + d)).card + 4 ≤ sumRep A (x + y + d)`. -/
lemma card_repIcc_add_four_le_sumRep_of_le {A : Set ℕ} {M d x y : ℕ}
    (hd : 1 ≤ d) (hx : x ∈ setShift A d) (hy : y ∈ setShift A d)
    (hxM : x + d ≤ M) (hMy : M < y) :
    (repIcc A M (x + y + d)).card + 4 ≤ sumRep A (x + y + d) := by
  have hmono : (repIcc A M (x + y + d)).card ≤ (repIcc A (y - 1) (x + y + d)).card :=
    card_repIcc_mono (by omega)
  have hrec := card_repIcc_add_four_le_sumRep hd hx hy (by omega)
  omega

/-- Exact Step-by-Step Cutoff Equality: for any `u, m ∈ A` with `u < m`,
`(repIcc A m (u + m)).card = (repIcc A (m - 1) (u + m)).card + 2`. -/
lemma card_repIcc_eq_add_two {A : Set ℕ} {u m : ℕ}
    (hu : u ∈ A) (hm : m ∈ A) (hum : u < m) :
    (repIcc A m (u + m)).card = (repIcc A (m - 1) (u + m)).card + 2 := by
  let R₀ := repIcc A (m - 1) (u + m)
  let R₁ := repIcc A m (u + m)
  let p₁ : ℕ × ℕ := (u, m)
  let p₂ : ℕ × ℕ := (m, u)
  have hp₁_not : p₁ ∉ R₀ := by
    simp only [R₀, p₁, mem_repIcc, mem_A_Icc]; omega
  have hp₂_not : p₂ ∉ R₀ := by
    simp only [R₀, p₂, mem_repIcc, mem_A_Icc]; omega
  have hp₁₂ : p₁ ∉ insert p₂ R₀ := by
    rw [Finset.mem_insert, not_or]
    refine ⟨?_, hp₁_not⟩
    intro h; injection h with h1 _; omega
  have heq : R₁ = insert p₁ (insert p₂ R₀) := by
    ext p
    simp only [R₁, R₀, p₁, p₂, Finset.mem_insert, mem_repIcc, mem_A_Icc]
    constructor
    · rintro ⟨hsum, ⟨⟨_, hp1m⟩, hp1A⟩, ⟨⟨_, hp2m⟩, hp2A⟩⟩
      by_cases h1 : p.1 = m
      · right; left; exact Prod.ext h1 (by omega)
      · by_cases h2 : p.2 = m
        · left; exact Prod.ext (by omega) h2
        · right; right
          exact ⟨hsum, ⟨⟨Nat.zero_le p.1, by omega⟩, hp1A⟩, ⟨⟨Nat.zero_le p.2, by omega⟩, hp2A⟩⟩
    · rintro (rfl | rfl | ⟨hsum, ⟨⟨_, hp1m⟩, hp1A⟩, ⟨⟨_, hp2m⟩, hp2A⟩⟩)
      · exact ⟨by omega, ⟨⟨Nat.zero_le u, by omega⟩, hu⟩, ⟨⟨Nat.zero_le m, by omega⟩, hm⟩⟩
      · exact ⟨by omega, ⟨⟨Nat.zero_le m, by omega⟩, hm⟩, ⟨⟨Nat.zero_le u, by omega⟩, hu⟩⟩
      · exact ⟨hsum, ⟨⟨Nat.zero_le p.1, by omega⟩, hp1A⟩, ⟨⟨Nat.zero_le p.2, by omega⟩, hp2A⟩⟩
  change R₁.card = R₀.card + 2
  rw [heq, Finset.card_insert_of_notMem hp₁₂, Finset.card_insert_of_notMem hp₂_not]

/-- The set of outward shift steps `d ∈ [1, w]` around `(x, y)` such that `x - d ∈ A` and `y + d ∈ A`. -/
noncomputable def shiftHits (A : Set ℕ) (w x y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 w).filter (fun d => x - d ∈ A_Icc A 0 x ∧ y + d ∈ A_Icc A 0 (y + w))

@[simp]
lemma mem_shiftHits {A : Set ℕ} {w x y d : ℕ} (hw : w ≤ x) :
    d ∈ shiftHits A w x y ↔ (1 ≤ d ∧ d ≤ w) ∧ x - d ∈ A ∧ y + d ∈ A := by
  rw [shiftHits, Finset.mem_filter, Finset.mem_Icc, mem_A_Icc, mem_A_Icc]
  constructor
  · rintro ⟨hd, ⟨_, hxdA⟩, ⟨_, hydA⟩⟩
    exact ⟨hd, hxdA, hydA⟩
  · rintro ⟨hd, hxdA, hydA⟩
    exact ⟨hd, ⟨⟨Nat.zero_le _, by omega⟩, hxdA⟩, ⟨⟨Nat.zero_le _, by omega⟩, hydA⟩⟩

/-- Exact Outward Shift Decomposition of `repIcc`: for any `w ≤ x ≤ y`,
`(repIcc A (y + w) (x + y)).card = (repIcc A y (x + y)).card + 2 * (shiftHits A w x y).card`. -/
lemma card_repIcc_add_eq {A : Set ℕ} {w x y : ℕ} (hw : w ≤ x) (hxy : x ≤ y) :
    (repIcc A (y + w) (x + y)).card =
      (repIcc A y (x + y)).card + 2 * (shiftHits A w x y).card := by
  let R₀ := repIcc A y (x + y)
  let R₁ := repIcc A (y + w) (x + y)
  let H := shiftHits A w x y
  let f₁ : ℕ → ℕ × ℕ := fun d => (x - d, y + d)
  let f₂ : ℕ → ℕ × ℕ := fun d => (y + d, x - d)
  have hf₁_inj : Function.Injective f₁ := by
    intro d₁ d₂ h; dsimp [f₁] at h; injection h with _ h2; omega
  have hf₂_inj : Function.Injective f₂ := by
    intro d₁ d₂ h; dsimp [f₂] at h; injection h with h1 _; omega
  have hcard₁ : (H.image f₁).card = H.card := Finset.card_image_of_injective H hf₁_inj
  have hcard₂ : (H.image f₂).card = H.card := Finset.card_image_of_injective H hf₂_inj
  have hdisj₁₂ : Disjoint (H.image f₁) (H.image f₂) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨d₁, hd₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨d₂, hd₂, heq⟩
    rw [mem_shiftHits hw] at hd₁ hd₂
    dsimp [f₁, f₂] at heq
    injection heq with h1 _
    omega
  have hdisj₀ : Disjoint R₀ (H.image f₁ ∪ H.image f₂) := by
    rw [Finset.disjoint_left]
    intro p hp₀ hp₁₂
    rw [mem_repIcc, mem_A_Icc, mem_A_Icc] at hp₀
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp₁₂
    rcases hp₁₂ with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · rw [mem_shiftHits hw] at hd; dsimp [f₁] at hp₀; omega
    · rw [mem_shiftHits hw] at hd; dsimp [f₂] at hp₀; omega
  have heq : R₁ = R₀ ∪ (H.image f₁ ∪ H.image f₂) := by
    ext p
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    simp only [R₁, R₀, mem_repIcc, mem_A_Icc]
    constructor
    · rintro ⟨hsum, ⟨⟨_, hp1⟩, hp1A⟩, ⟨⟨_, hp2⟩, hp2A⟩⟩
      by_cases h1 : p.1 ≤ y
      · by_cases h2 : p.2 ≤ y
        · left
          exact ⟨hsum, ⟨⟨Nat.zero_le p.1, h1⟩, hp1A⟩, ⟨⟨Nat.zero_le p.2, h2⟩, hp2A⟩⟩
        · right; left
          refine ⟨p.2 - y, ?_, ?_⟩
          · rw [mem_shiftHits hw]
            have hd1 : p.1 = x - (p.2 - y) := by omega
            have hd2 : y + (p.2 - y) = p.2 := by omega
            rw [← hd1, hd2]
            exact ⟨⟨by omega, by omega⟩, hp1A, hp2A⟩
          · dsimp [f₁]; ext <;> omega
      · right; right
        refine ⟨p.1 - y, ?_, ?_⟩
        · rw [mem_shiftHits hw]
          have hd1 : y + (p.1 - y) = p.1 := by omega
          have hd2 : p.2 = x - (p.1 - y) := by omega
          rw [hd1, ← hd2]
          exact ⟨⟨by omega, by omega⟩, hp2A, hp1A⟩
        · dsimp [f₂]; ext <;> omega
    · rintro (⟨hsum, ⟨⟨_, hp1⟩, hp1A⟩, ⟨⟨_, hp2⟩, hp2A⟩⟩ | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
      · exact ⟨hsum, ⟨⟨Nat.zero_le p.1, by omega⟩, hp1A⟩, ⟨⟨Nat.zero_le p.2, by omega⟩, hp2A⟩⟩
      · rw [mem_shiftHits hw] at hd
        dsimp [f₁]
        exact ⟨by omega, ⟨⟨Nat.zero_le _, by omega⟩, hd.2.1⟩, ⟨⟨Nat.zero_le _, by omega⟩, hd.2.2⟩⟩
      · rw [mem_shiftHits hw] at hd
        dsimp [f₂]
        exact ⟨by omega, ⟨⟨Nat.zero_le _, by omega⟩, hd.2.2⟩, ⟨⟨Nat.zero_le _, by omega⟩, hd.2.1⟩⟩
  change R₁.card = R₀.card + 2 * H.card
  rw [heq, Finset.card_union_of_disjoint hdisj₀, Finset.card_union_of_disjoint hdisj₁₂,
      hcard₁, hcard₂]
  ring

/-- At cutoff `M = n`, `repIcc A n n` is the full set of representations of `n` in `A + A`. -/
lemma card_repIcc_self_eq_sumRep (A : Set ℕ) (n : ℕ) :
    (repIcc A n n).card = sumRep A n := by
  rw [sumRep_def]
  congr 1
  ext p
  rw [mem_repIcc, mem_A_Icc, mem_A_Icc, Finset.mem_filter, HasAntidiagonal.mem_antidiagonal]
  constructor
  · rintro ⟨hsum, ⟨_, hp1A⟩, ⟨_, hp2A⟩⟩
    exact ⟨hsum, hp1A, hp2A⟩
  · rintro ⟨hsum, hp1A, hp2A⟩
    exact ⟨hsum, ⟨⟨Nat.zero_le p.1, by omega⟩, hp1A⟩, ⟨⟨Nat.zero_le p.2, by omega⟩, hp2A⟩⟩

/-- Exact Decomposition of `sumRep A (x + y)` for `x ≤ y` into inner representations
`repIcc A y (x + y)` and outward shift hits `shiftHits A x x y`. -/
lemma sumRep_eq_card_repIcc_add_two_mul_shiftHits (A : Set ℕ) {x y : ℕ} (hxy : x ≤ y) :
    sumRep A (x + y) = (repIcc A y (x + y)).card + 2 * (shiftHits A x x y).card := by
  have h1 := card_repIcc_add_eq (A := A) (le_refl x) hxy
  have h2 : y + x = x + y := by omega
  rw [h2, card_repIcc_self_eq_sumRep] at h1
  exact h1

/-- Exact Inner-Boundary-Outer Decomposition of `sumRep A (x + y)` for `x, y ∈ A` with `x < y`. -/
lemma sumRep_eq_inner_add_two_add_outer {A : Set ℕ} {x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) :
    sumRep A (x + y) =
      (repIcc A (y - 1) (x + y)).card + 2 + 2 * (shiftHits A x x y).card := by
  rw [sumRep_eq_card_repIcc_add_two_mul_shiftHits A (le_of_lt hxy),
      card_repIcc_eq_add_two hx hy hxy]

/-- Exact Decomposition around a Shift Pair `x, y ∈ setShift A d` (`x + d < y`):
`sumRep A (x + y + d)` equals `(repIcc A (y - 1) (x + y + d)).card + 4` plus twice the number
of additional outward shift hits `d' ≠ d` in `shiftHits A (x + d) (x + d) y`. -/
lemma sumRep_shift_eq_add_four_add_erase {A : Set ℕ} {d x y : ℕ}
    (hd : 1 ≤ d) (hx : x ∈ setShift A d) (hy : y ∈ setShift A d) (hxy : x + d < y) :
    sumRep A (x + y + d) =
      (repIcc A (y - 1) (x + y + d)).card + 4 +
        2 * ((shiftHits A (x + d) (x + d) y).erase d).card := by
  have hsum : x + y + d = (x + d) + y := by omega
  rw [hsum, sumRep_eq_inner_add_two_add_outer hx.2 hy.1 hxy]
  have hd_mem : d ∈ shiftHits A (x + d) (x + d) y := by
    rw [mem_shiftHits (le_refl (x + d))]
    have hxd : (x + d) - d = x := by omega
    rw [hxd]
    exact ⟨⟨hd, by omega⟩, hx.1, hy.2⟩
  have hcard : ((shiftHits A (x + d) (x + d) y).erase d).card + 1 =
      (shiftHits A (x + d) (x + d) y).card :=
    Finset.card_erase_add_one hd_mem
  omega

/-- Combined Stratum and Outward Shift Lower Bound: for any `x ∈ Z A s y`,
`s + 2 * (shiftHits A x x y).card ≤ sumRep A (x + y)`. -/
lemma le_sumRep_of_mem_Z_add_shiftHits {A : Set ℕ} {s y x : ℕ} (h : x ∈ Z A s y) :
    s + 2 * (shiftHits A x x y).card ≤ sumRep A (x + y) := by
  rw [mem_Z] at h
  rcases h with ⟨⟨_, hxy⟩, _, hs⟩
  rw [sumRep_eq_card_repIcc_add_two_mul_shiftHits A hxy]
  omega

/-- The stratum `H_level A N s` of ordered pairs `(u, m)` in `A ∩ [0, N]` with `u < m`
whose pre-cutoff representation count `(repIcc A (m - 1) (u + m)).card` is exactly `s`. -/
noncomputable def H_level (A : Set ℕ) (N s : ℕ) : Finset (ℕ × ℕ) :=
  ((A_Icc A 0 N) ×ˢ (A_Icc A 0 N)).filter
    (fun p => p.1 < p.2 ∧ (repIcc A (p.2 - 1) (p.1 + p.2)).card = s)

@[simp]
lemma mem_H_level {A : Set ℕ} {N s : ℕ} {p : ℕ × ℕ} :
    p ∈ H_level A N s ↔
      (p.1 ∈ A_Icc A 0 N ∧ p.2 ∈ A_Icc A 0 N) ∧
        p.1 < p.2 ∧ (repIcc A (p.2 - 1) (p.1 + p.2)).card = s := by
  simp [H_level]

/-- Exact Injectivity Theorem on `H_level`: for every `s : ℕ`, the sum map `p ↦ p.1 + p.2`
is injective on `H_level A N s` (no two distinct pairs in the same pre-cutoff stratum can
have the same sum). -/
lemma sum_injOn_H_level (A : Set ℕ) (N s : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) (H_level A N s) := by
  intro p₁ hp₁ p₂ hp₂ hsum
  rw [Finset.mem_coe, mem_H_level] at hp₁ hp₂
  dsimp only at hsum
  rcases hp₁ with ⟨⟨hp₁1, hp₁2⟩, hlt₁, hs₁⟩
  rcases hp₂ with ⟨⟨hp₂1, hp₂2⟩, hlt₂, hs₂⟩
  rw [mem_A_Icc] at hp₁1 hp₁2 hp₂1 hp₂2
  rcases lt_trichotomy p₁.2 p₂.2 with hlt | heq | hgt
  · have h1 := card_repIcc_eq_add_two hp₁1.2 hp₁2.2 hlt₁
    have h2 : (repIcc A p₁.2 (p₁.1 + p₁.2)).card ≤ (repIcc A (p₂.2 - 1) (p₂.1 + p₂.2)).card := by
      rw [hsum]
      exact card_repIcc_mono (by omega)
    omega
  · exact Prod.ext (by omega) heq
  · have h1 := card_repIcc_eq_add_two hp₂1.2 hp₂2.2 hlt₂
    have h2 : (repIcc A p₂.2 (p₂.1 + p₂.2)).card ≤ (repIcc A (p₁.2 - 1) (p₁.1 + p₁.2)).card := by
      rw [← hsum]
      exact card_repIcc_mono (by omega)
    omega

/-- Every pair `p ∈ H_level A N s` produces a distinct sum `n = p.1 + p.2 ≤ 2 * N` with
`s + 2 ≤ (repIcc A N n).card`. -/
lemma card_H_level_le_card_filter_repIcc (A : Set ℕ) (N s : ℕ) :
    (H_level A N s).card ≤
      ((Finset.Icc 0 (2 * N)).filter (fun n => s + 2 ≤ (repIcc A N n).card)).card := by
  rw [← Finset.card_image_of_injOn (sum_injOn_H_level A N s)]
  refine Finset.card_le_card fun n hn => ?_
  rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
  rw [mem_H_level] at hp
  rcases hp with ⟨⟨hp1, hp2⟩, hlt, hs⟩
  rw [mem_A_Icc] at hp1 hp2
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
  have h1 := card_repIcc_eq_add_two hp1.2 hp2.2 hlt
  have h2 : (repIcc A p.2 (p.1 + p.2)).card ≤ (repIcc A N (p.1 + p.2)).card :=
    card_repIcc_mono hp2.1.2
  omega

/-- The pre-cutoff representation count `preLevel A u v = (repIcc A (v - 1) (u + v)).card`. -/
noncomputable def preLevel (A : Set ℕ) (u v : ℕ) : ℕ :=
  (repIcc A (v - 1) (u + v)).card

/-- Strict Stratum Advancement under Shift: for any `1 ≤ d` and `x, y ∈ setShift A d` with
`x + d < y`, `preLevel A (x + d) y + 2 ≤ preLevel A x (y + d)`. -/
lemma preLevel_add_two_le_shift {A : Set ℕ} {d x y : ℕ}
    (hd : 1 ≤ d) (hx : x ∈ setShift A d) (hy : y ∈ setShift A d) (hxy : x + d < y) :
    preLevel A (x + d) y + 2 ≤ preLevel A x (y + d) := by
  dsimp [preLevel]
  have h1 := card_repIcc_eq_add_two hx.2 hy.1 hxy
  have hsum : x + d + y = x + (y + d) := by omega
  have h2 : (repIcc A y (x + d + y)).card ≤ (repIcc A (y + d - 1) (x + (y + d))).card := by
    rw [hsum]
    exact card_repIcc_mono (by omega)
  omega

/-- Unconditional Erdős–Turán bound for `K ≤ 3`: no asymptotic additive basis of order 2 can have
`sumRep A n ≤ 3` for all `n` (any uniform upper bound `K` on `sumRep A` satisfies `4 ≤ K`). -/
theorem four_le_of_sumRep_le {A : Set ℕ} {K : ℕ}
    (h : (A + A)ᶜ.Finite) (hK : ∀ n, sumRep A n ≤ K) :
    4 ≤ K := by
  rcases eventually_sumRep_pos h with ⟨n₀, hn₀⟩
  rcases exists_four_le_sumRep hn₀ hK with ⟨n, hn⟩
  exact le_trans hn (hK n)

/-- The set of inward shift steps `d ∈ [1, w]` from `(x, y)` such that both
`x + d ∈ A` and `y - d ∈ A`. -/
noncomputable def inwardHits (A : Set ℕ) (w x y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 w).filter (fun d => x + d ∈ A_Icc A 0 (x + w) ∧ y - d ∈ A_Icc A 0 y)

lemma mem_inwardHits {A : Set ℕ} {w x y d : ℕ} :
    d ∈ inwardHits A w x y ↔ 1 ≤ d ∧ d ≤ w ∧ x + d ∈ A ∧ y - d ∈ A := by
  simp only [inwardHits, Finset.mem_filter, Finset.mem_Icc, mem_A_Icc, Nat.zero_le, true_and]
  constructor
  · rintro ⟨⟨hd1, hdw⟩, ⟨_, hxd⟩, ⟨_, hyd⟩⟩
    exact ⟨hd1, hdw, hxd, hyd⟩
  · rintro ⟨hd1, hdw, hxd, hyd⟩
    exact ⟨⟨hd1, hdw⟩, ⟨by omega, hxd⟩, ⟨by omega, hyd⟩⟩

/-- Each inward shift `d ∈ inwardHits A w x y` (with `x + 2 * w < y`) contributes two distinct
representations `(x + d, y - d)` and `(y - d, x + d)` to `preLevel A x y = (repIcc A (y - 1) (x + y)).card`. -/
lemma two_mul_card_inwardHits_le_preLevel {A : Set ℕ} {w x y : ℕ} (hw : x + 2 * w < y) :
    2 * (inwardHits A w x y).card ≤ preLevel A x y := by
  dsimp [preLevel]
  let f₁ : ℕ → ℕ × ℕ := fun d => (x + d, y - d)
  let f₂ : ℕ → ℕ × ℕ := fun d => (y - d, x + d)
  let S₁ := (inwardHits A w x y).image f₁
  let S₂ := (inwardHits A w x y).image f₂
  have hsub : S₁ ∪ S₂ ⊆ repIcc A (y - 1) (x + y) := by
    intro p hp
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
      rw [mem_inwardHits] at hd
      rcases hd with ⟨hd1, hdw, hxd, hyd⟩
      rw [mem_repIcc, mem_A_Icc, mem_A_Icc]
      dsimp [f₁]
      exact ⟨by omega, ⟨⟨Nat.zero_le _, by omega⟩, hxd⟩, ⟨⟨Nat.zero_le _, by omega⟩, hyd⟩⟩
    · rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
      rw [mem_inwardHits] at hd
      rcases hd with ⟨hd1, hdw, hxd, hyd⟩
      rw [mem_repIcc, mem_A_Icc, mem_A_Icc]
      dsimp [f₂]
      exact ⟨by omega, ⟨⟨Nat.zero_le _, by omega⟩, hyd⟩, ⟨⟨Nat.zero_le _, by omega⟩, hxd⟩⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨d₁, hd₁, hp₁_eq⟩
    rcases Finset.mem_image.mp hp₂ with ⟨d₂, hd₂, hp₂_eq⟩
    rw [mem_inwardHits] at hd₁ hd₂
    have h1 : p.1 = x + d₁ := (Prod.ext_iff.mp hp₁_eq).1.symm
    have h2 : p.2 = y - d₁ := (Prod.ext_iff.mp hp₁_eq).2.symm
    have h3 : p.1 = y - d₂ := (Prod.ext_iff.mp hp₂_eq).1.symm
    have h4 : p.2 = x + d₂ := (Prod.ext_iff.mp hp₂_eq).2.symm
    omega
  have hinj₁ : Set.InjOn f₁ (inwardHits A w x y) := by
    intro d₁ _ d₂ _ heq
    have h1 : x + d₁ = x + d₂ := (Prod.ext_iff.mp heq).1
    omega
  have hinj₂ : Set.InjOn f₂ (inwardHits A w x y) := by
    intro d₁ _ d₂ _ heq
    have h2 : x + d₁ = x + d₂ := (Prod.ext_iff.mp heq).2
    omega
  have hcard : (S₁ ∪ S₂).card = 2 * (inwardHits A w x y).card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hinj₁, Finset.card_image_of_injOn hinj₂]
    omega
  calc 2 * (inwardHits A w x y).card = (S₁ ∪ S₂).card := hcard.symm
    _ ≤ (repIcc A (y - 1) (x + y)).card := Finset.card_le_card hsub

/-- Combined Inward-Boundary-Outward Representation Bound: for any `x, y ∈ A` and `w : ℕ`
with `x + 2 * w < y`, `sumRep A (x + y)` is at least `2 * (inwardHits A w x y).card + 2 + 2 * (shiftHits A x x y).card`. -/
lemma two_mul_inwardHits_add_two_add_two_mul_shiftHits_le_sumRep {A : Set ℕ} {w x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hw : x + 2 * w < y) :
    2 * (inwardHits A w x y).card + 2 + 2 * (shiftHits A x x y).card ≤ sumRep A (x + y) := by
  have hlt : x < y := by omega
  rw [sumRep_eq_inner_add_two_add_outer hx hy hlt]
  have hin := two_mul_card_inwardHits_le_preLevel (A := A) hw
  dsimp [preLevel] at hin
  omega

lemma shiftHits_mono {A : Set ℕ} {w₁ w₂ x y : ℕ} (hw : w₁ ≤ w₂) (hw₂ : w₂ ≤ x) :
    shiftHits A w₁ x y ⊆ shiftHits A w₂ x y := by
  intro d hd
  rw [mem_shiftHits (le_trans hw hw₂)] at hd
  rw [mem_shiftHits hw₂]
  exact ⟨⟨hd.1.1, le_trans hd.1.2 hw⟩, hd.2⟩

/-- Symmetric Window Inward-Outward Representation Bound: for any `x, y ∈ A` and `w ≤ x`
with `x + 2 * w < y`, `2 * (inwardHits A w x y).card + 2 + 2 * (shiftHits A w x y).card ≤ sumRep A (x + y)`. -/
lemma two_mul_inwardHits_add_two_add_two_mul_shiftHits_w_le_sumRep {A : Set ℕ} {w x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hwx : w ≤ x) (hw : x + 2 * w < y) :
    2 * (inwardHits A w x y).card + 2 + 2 * (shiftHits A w x y).card ≤ sumRep A (x + y) := by
  have hsub := Finset.card_le_card (shiftHits_mono (A := A) (x := x) (y := y) hwx ( le_rfl ))
  have hmain := two_mul_inwardHits_add_two_add_two_mul_shiftHits_le_sumRep hx hy hw
  omega

/-- Any single element `x ∈ B` gives `1 ≤ sumRep B (x + x)` via the diagonal pair `(x, x)`. -/
lemma one_le_sumRep_self {B : Set ℕ} {x : ℕ} (hx : x ∈ B) :
    1 ≤ sumRep B (x + x) := by
  rw [sumRep_def]
  refine Finset.card_pos.mpr ⟨(x, x), ?_⟩
  exact Finset.mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr rfl, hx, hx⟩

/-- Single-Element Cube Bound: if `iterShiftParity A drs` contains even a single element `x`,
then `2 ^ drs.length ≤ K` for any uniform upper bound `K` on `sumRep A`. -/
lemma pow_length_le_of_mem_iterShiftParity {A : Set ℕ} {K : ℕ} (hK : ∀ n, sumRep A n ≤ K)
    {drs : List (ℕ × ℕ)} (hdrs : ∀ dr ∈ drs, 1 ≤ dr.1) {x : ℕ} (hx : x ∈ iterShiftParity A drs) :
    2 ^ drs.length ≤ K := by
  have h1 := one_le_sumRep_self hx
  have h2 := sumRep_iterShiftParity_le hK hdrs (x + x)
  calc 2 ^ drs.length = 2 ^ drs.length * 1 := ( mul_one _ ).symm
    _ ≤ 2 ^ drs.length * sumRep (iterShiftParity A drs) (x + x) :=
        Nat.mul_le_mul_left (2 ^ drs.length) h1
    _ ≤ K := h2

/-- Two-Element Cube Bound: if `iterShiftParity A drs` contains two distinct elements `x ≠ y`,
then `2 ^ (drs.length + 1) ≤ K` for any uniform upper bound `K` on `sumRep A`. -/
lemma pow_succ_length_le_of_ne_mem_iterShiftParity {A : Set ℕ} {K : ℕ} (hK : ∀ n, sumRep A n ≤ K)
    {drs : List (ℕ × ℕ)} (hdrs : ∀ dr ∈ drs, 1 ≤ dr.1) {x y : ℕ}
    (hx : x ∈ iterShiftParity A drs) (hy : y ∈ iterShiftParity A drs) (hxy : x ≠ y) :
    2 ^ (drs.length + 1) ≤ K := by
  have h1 := two_le_sumRep_of_ne hx hy hxy
  have h2 := sumRep_iterShiftParity_le hK hdrs (x + y)
  calc 2 ^ (drs.length + 1) = 2 ^ drs.length * 2 := by ring
    _ ≤ 2 ^ drs.length * sumRep (iterShiftParity A drs) (x + y) :=
        Nat.mul_le_mul_left (2 ^ drs.length) h1
    _ ≤ K := h2

/-- Parity Pigeonhole Promotion: if a finite subset `S ⊆ setShift (iterShiftParity A drs) d`
(`1 ≤ d`) has `3 ≤ S.card`, then at least two distinct elements of `S` share the same parity
`(x / d) % 2 = r`, yielding `2 ^ (drs.length + 2) ≤ K`. -/
lemma pow_add_two_le_of_three_le_card_setShift {A : Set ℕ} {K : ℕ} (hK : ∀ n, sumRep A n ≤ K)
    {drs : List (ℕ × ℕ)} (hdrs : ∀ dr ∈ drs, 1 ≤ dr.1) {d : ℕ} (hd : 1 ≤ d)
    {S : Finset ℕ} (hS : ↑S ⊆ setShift (iterShiftParity A drs) d) (hcard : 3 ≤ S.card) :
    2 ^ (drs.length + 2) ≤ K := by
  let S₀ := S.filter (fun x => (x / d) % 2 = 0)
  let S₁ := S.filter (fun x => (x / d) % 2 ≠ 0)
  have hpart : S₀.card + S₁.card = S.card :=
    Finset.card_filter_add_card_filter_not (fun x => (x / d) % 2 = 0)
  have hdrs0 : ∀ dr ∈ (d, 0) :: drs, 1 ≤ dr.1 := by
    intro dr hdr
    rcases List.mem_cons.mp hdr with rfl | hmem
    · exact hd
    · exact hdrs dr hmem
  have hdrs1 : ∀ dr ∈ (d, 1) :: drs, 1 ≤ dr.1 := by
    intro dr hdr
    rcases List.mem_cons.mp hdr with rfl | hmem
    · exact hd
    · exact hdrs dr hmem
  rcases le_or_gt 2 S₀.card with h0 | h0
  · rcases Finset.one_lt_card.mp h0 with ⟨x, hx, y, hy, hxy⟩
    rw [Finset.mem_filter] at hx hy
    have hx_mem : x ∈ iterShiftParity A ((d, 0) :: drs) := ⟨hS hx.1, hx.2⟩
    have hy_mem : y ∈ iterShiftParity A ((d, 0) :: drs) := ⟨hS hy.1, hy.2⟩
    exact pow_succ_length_le_of_ne_mem_iterShiftParity hK hdrs0 hx_mem hy_mem hxy
  · have h1 : 2 ≤ S₁.card := by omega
    rcases Finset.one_lt_card.mp h1 with ⟨x, hx, y, hy, hxy⟩
    rw [Finset.mem_filter] at hx hy
    have hx_mod : (x / d) % 2 = 1 := by omega
    have hy_mod : (y / d) % 2 = 1 := by omega
    have hx_mem : x ∈ iterShiftParity A ((d, 1) :: drs) := ⟨hS hx.1, hx_mod⟩
    have hy_mem : y ∈ iterShiftParity A ((d, 1) :: drs) := ⟨hS hy.1, hy_mod⟩
    exact pow_succ_length_le_of_ne_mem_iterShiftParity hK hdrs1 hx_mem hy_mem hxy

/-- General Parity Pigeonhole Step: if a finite subset `S ⊆ setShift (iterShiftParity A drs) d`
satisfies `2 * m ≤ S.card + 1`, then there exists `r ∈ {0, 1}` and a subset `S' ⊆ S` of size
`m ≤ S'.card` with `↑S' ⊆ iterShiftParity A ((d, r) :: drs)`. -/
lemma exists_finset_iterShiftParity_cons {A : Set ℕ} {drs : List (ℕ × ℕ)} {d m : ℕ}
    {S : Finset ℕ} (hS : ↑S ⊆ setShift (iterShiftParity A drs) d) (hcard : 2 * m ≤ S.card + 1) :
    ∃ r : ℕ, ∃ S' : Finset ℕ, ↑S' ⊆ iterShiftParity A ((d, r) :: drs) ∧ m ≤ S'.card := by
  let S₀ := S.filter (fun x => (x / d) % 2 = 0)
  let S₁ := S.filter (fun x => (x / d) % 2 ≠ 0)
  have hpart : S₀.card + S₁.card = S.card :=
    Finset.card_filter_add_card_filter_not (fun x => (x / d) % 2 = 0)
  rcases le_or_gt m S₀.card with h0 | h0
  · refine ⟨0, S₀, ?_, h0⟩
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    exact ⟨hS hx.1, hx.2⟩
  · refine ⟨1, S₁, ?_, by omega⟩
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    have hx_mod : (x / d) % 2 = 1 := by
      have := hx.2
      omega
    exact ⟨hS hx.1, hx_mod⟩

lemma coe_shiftSet_subset_setShift {B : Set ℕ} {S : Finset ℕ} (hS : ↑S ⊆ B) (d : ℕ) :
    ↑(shiftSet S d) ⊆ setShift B d := by
  intro x hx
  rw [Finset.mem_coe, mem_shiftSet] at hx
  exact ⟨hS hx.1, hS hx.2⟩

/-- Finset Difference Fiber Promotion: if `↑S ⊆ iterShiftParity A drs` and `3 ≤ (shiftSet S d).card`
for some `1 ≤ d`, then `2 ^ (drs.length + 2) ≤ K`. -/
lemma pow_add_two_le_of_three_le_card_shiftSet {A : Set ℕ} {K : ℕ} (hK : ∀ n, sumRep A n ≤ K)
    {drs : List (ℕ × ℕ)} (hdrs : ∀ dr ∈ drs, 1 ≤ dr.1) {d : ℕ} (hd : 1 ≤ d)
    {S : Finset ℕ} (hS : ↑S ⊆ iterShiftParity A drs) (hcard : 3 ≤ (shiftSet S d).card) :
    2 ^ (drs.length + 2) ≤ K :=
  pow_add_two_le_of_three_le_card_setShift hK hdrs hd (coe_shiftSet_subset_setShift hS d) hcard

lemma exists_finset_iterShiftParity_of_shiftSet {A : Set ℕ} {drs : List (ℕ × ℕ)} {d m : ℕ}
    {S : Finset ℕ} (hS : ↑S ⊆ iterShiftParity A drs) (hcard : 2 * m ≤ (shiftSet S d).card + 1) :
    ∃ r : ℕ, ∃ S' : Finset ℕ, ↑S' ⊆ iterShiftParity A ((d, r) :: drs) ∧ m ≤ S'.card :=
  exists_finset_iterShiftParity_cons (coe_shiftSet_subset_setShift hS d) hcard

/-- Arbitrarily Large First-Level Parity-Filtered Difference Fibers: for any `m : ℕ`, there exist
`d ≥ 1`, `r ∈ {0, 1}`, and a finite subset `S' ⊆ iterShiftParity A [(d, r)]` with `m ≤ S'.card`. -/
lemma exists_finset_iterShiftParity_singleton {A : Set ℕ} {n₀ K : ℕ}
    (hn₀ : ∀ n ≥ n₀, 1 ≤ sumRep A n) (hK : ∀ n, sumRep A n ≤ K) (m : ℕ) :
    ∃ d r : ℕ, 1 ≤ d ∧ ∃ S' : Finset ℕ, ↑S' ⊆ iterShiftParity A [(d, r)] ∧ m ≤ S'.card := by
  rcases exists_shiftSet_card_ge hn₀ hK (2 * m) with ⟨N, d, hd, hcard⟩
  have hS : ↑(A_Icc A 0 N) ⊆ iterShiftParity A [] := by
    intro x hx
    rw [Finset.mem_coe, mem_A_Icc] at hx
    exact hx.2
  rcases exists_finset_iterShiftParity_of_shiftSet (m := m) (d := d) hS (by omega) with
    ⟨r, S', hS', hm⟩
  exact ⟨d, r, hd, S', hS', hm⟩

/-- Pair-to-Cube Promotion: any two elements `x < y` in `iterShiftParity A drs` automatically
promote `x` into the next-level cube `iterShiftParity A ((y - x, (x / (y - x)) % 2) :: drs)`. -/
lemma mem_iterShiftParity_cons_of_lt {A : Set ℕ} {drs : List (ℕ × ℕ)} {x y : ℕ}
    (hx : x ∈ iterShiftParity A drs) (hy : y ∈ iterShiftParity A drs) (hxy : x < y) :
    x ∈ iterShiftParity A ((y - x, (x / (y - x)) % 2) :: drs) := by
  refine ⟨⟨hx, ?_⟩, rfl⟩
  have hsum : x + (y - x) = y := by omega
  rw [hsum]
  exact hy

/-- Second-Level Cube Promotion (`8 ≤ K`): if a first-level parity-filtered difference fiber
`S ⊆ iterShiftParity A [(d₁, r₁)]` (`1 ≤ d₁`) has `3 ≤ (shiftSet S d₂).card` for some `1 ≤ d₂`,
then `8 ≤ K`. -/
lemma eight_le_of_three_le_card_shiftSet_singleton {A : Set ℕ} {K d₁ r₁ d₂ : ℕ}
    (hK : ∀ n, sumRep A n ≤ K) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {S : Finset ℕ} (hS : ↑S ⊆ iterShiftParity A [(d₁, r₁)]) (hcard : 3 ≤ (shiftSet S d₂).card) :
    8 ≤ K := by
  have hdrs : ∀ dr ∈ [(d₁, r₁)], 1 ≤ dr.1 := by
    intro dr hdr
    rcases List.mem_singleton.mp hdr with rfl
    exact hd₁
  exact pow_add_two_le_of_three_le_card_shiftSet hK hdrs hd₂ hS hcard

/-- Quantitative Sub-Interval Density Promotion: for any `S ⊆ iterShiftParity A drs` contained in
`[M + 1, M + Q * L]` (`1 ≤ L`), if `Q * (S.card + 4 * L) < S.card ^ 2`, then some difference
`d ∈ [1, L]` has `3 ≤ (shiftSet S d).card`, forcing `2 ^ (drs.length + 2) ≤ K`. -/
lemma pow_add_two_le_of_card_sq_gt {A : Set ℕ} {K M Q L : ℕ}
    (hK : ∀ n, sumRep A n ≤ K) {drs : List (ℕ × ℕ)} (hdrs : ∀ dr ∈ drs, 1 ≤ dr.1)
    (hL : 1 ≤ L) {S : Finset ℕ} (hS : ↑S ⊆ iterShiftParity A drs)
    (hrange : ∀ x ∈ S, M + 1 ≤ x ∧ x ≤ M + Q * L)
    (hdense : Q * (S.card + 4 * L) < S.card ^ 2) :
    2 ^ (drs.length + 2) ≤ K := by
  have hsq := card_sq_le_mul_card_add_two_mul_diffPairs hL hrange
  have hdiff : 2 * L < (diffPairs S L).card := by nlinarith
  have hsum := le_trans (by omega : 2 * L + 1 ≤ (diffPairs S L).card)
    (card_diffPairs_le_sum_shiftSet S L)
  have hex : ∃ d ∈ Finset.Icc 1 L, 3 ≤ (shiftSet S d).card := by
    by_contra! hall
    have hstep : ∀ d ∈ Finset.Icc 1 L, (shiftSet S d).card ≤ 2 := by
      intro d hd
      have := hall d hd
      omega
    have h2 := Finset.sum_le_sum hstep
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul] at h2
    have : L + 1 - 1 = L := by omega
    rw [this] at h2
    omega
  rcases hex with ⟨d, hd, hcard⟩
  rw [Finset.mem_Icc] at hd
  exact pow_add_two_le_of_three_le_card_shiftSet hK hdrs hd.1 hS hcard

/-- Quantitative Sub-Interval Multi-Element Promotion: for any `S ⊆ iterShiftParity A drs`
contained in `[M + 1, M + Q * L]` (`1 ≤ L`, `1 ≤ m`), if
`Q * (S.card + 4 * (m - 1) * L) < S.card ^ 2`, then there exist `d ∈ [1, L]`, `r ∈ {0, 1}`, and
`S' ⊆ iterShiftParity A ((d, r) :: drs)` with `m ≤ S'.card`. -/
lemma exists_finset_iterShiftParity_of_card_sq_gt {A : Set ℕ} {M Q L m : ℕ}
    {drs : List (ℕ × ℕ)} (hL : 1 ≤ L) (hm : 1 ≤ m) {S : Finset ℕ}
    (hS : ↑S ⊆ iterShiftParity A drs)
    (hrange : ∀ x ∈ S, M + 1 ≤ x ∧ x ≤ M + Q * L)
    (hdense : Q * (S.card + 4 * (m - 1) * L) < S.card ^ 2) :
    ∃ d r : ℕ, 1 ≤ d ∧ d ≤ L ∧
      ∃ S' : Finset ℕ, ↑S' ⊆ iterShiftParity A ((d, r) :: drs) ∧ m ≤ S'.card := by
  have hsq := card_sq_le_mul_card_add_two_mul_diffPairs hL hrange
  have hdiff : 2 * (m - 1) * L < (diffPairs S L).card := by nlinarith
  have hsum := le_trans (by omega : 2 * (m - 1) * L + 1 ≤ (diffPairs S L).card)
    (card_diffPairs_le_sum_shiftSet S L)
  have hex : ∃ d ∈ Finset.Icc 1 L, 2 * m ≤ (shiftSet S d).card + 1 := by
    by_contra! hall
    have hstep : ∀ d ∈ Finset.Icc 1 L, (shiftSet S d).card ≤ 2 * (m - 1) := by
      intro d hd
      have := hall d hd
      omega
    have h2 := Finset.sum_le_sum hstep
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul] at h2
    have : L + 1 - 1 = L := by omega
    rw [this] at h2
    nlinarith
  rcases hex with ⟨d, hd, hcard⟩
  rw [Finset.mem_Icc] at hd
  rcases exists_finset_iterShiftParity_of_shiftSet hS hcard with ⟨r, S', hS', hm'⟩
  exact ⟨d, r, hd.1, hd.2, S', hS', hm'⟩

end Erdos28
