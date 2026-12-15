import Submission.TriDefs

/-!
# Normalizing triangular products

The two cumulative products in a pattern are normalized by the same weights.
The remaining scalar factor can be chosen independently of both paths, using
one common multiple for all bounded coefficients and directions.
-/

namespace Erdos172.Tri
open Grid Finset

variable {n C : ℕ}

/-- Pad each prefix product with ones up to `n` and reverse the products.
The factor at `j` occurs once for each index of `A` at least `j`. -/
private lemma prod_run (m : ℕ → ℕ) {A : Finset ℕ} (hA : A ⊆ range n) :
    (∏ i ∈ A, (run m i : ℤ)) = ∏ j ∈ range n, (m j : ℤ) ^ countFrom j A := by
  calc
    _ = ∏ i ∈ A, ∏ j ∈ range n, if j ≤ i then (m j : ℤ) else 1 := by
      refine prod_congr rfl fun i hi ↦ ?_
      have h : (range n).filter (· ≤ i) = range (i + 1) := by
        ext j
        simp only [mem_filter, mem_range, Nat.lt_succ_iff]
        exact and_iff_right_of_imp fun hji ↦ hji.trans_lt (mem_range.mp (hA hi))
      rw [run, Nat.cast_prod, ← prod_filter, h]
    _ = ∏ j ∈ range n, ∏ i ∈ A, if j ≤ i then (m j : ℤ) else 1 := prod_comm
    _ = _ := by
      refine prod_congr rfl fun j _ ↦ ?_
      rw [← prod_filter, prod_const, countFrom]

/-- Adding exponents, rather than dividing products, also works at zero. -/
private lemma prod_run_scale (m : ℕ → ℕ) (x : Dir n C) :
    (∏ i ∈ x.A, (run m i : ℤ)) * scale n weight m x = ∏ i ∈ x.B, (run m i : ℤ) := by
  rw [prod_run m x.ha, prod_run m x.hb.1, scale, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [← pow_add, count_weight]

/-- Separate the constant and coefficient factors from the two paths. -/
private lemma prod_pattern (D : ℕ) (k t m : ℕ → ℕ) (A : Finset ℕ) :
    (∏ i ∈ A, pattern D (grow k t) m i) =
      (D : ℤ) ^ A.card * (∏ i ∈ A, (k i : ℤ)) *
        (∏ i ∈ A, (run t i : ℤ)) * (∏ i ∈ A, (run m i : ℤ)) := by
  simp only [pattern, grow, Nat.cast_mul, prod_mul_distrib, prod_const, mul_assoc]

/-- Reserve one factor of `D` to clear `c` and the product of the `k i` on `A`,
while keeping the multiplier divisible by `L`. The size gap pays for this
factor as well as the explicit `D` in the normalization identity. -/
private lemma scalar_factor {D L H : ℕ} {k : ℕ → ℕ} (hH : 0 < H)
    (hD : L * (C * H ^ n).factorial ∣ D) (hk : ∀ i < n, 0 < k i ∧ k i ≤ H)
    (x : Dir n C) :
    ∃ s : ℕ, L ∣ s ∧ x.c * D ^ (x.A.card + 1) * (∏ i ∈ x.A, k i) * s =
      D ^ x.B.card * (∏ i ∈ x.B, k i) := by
  let K := ∏ i ∈ x.A, k i
  have hkA : ∀ i ∈ x.A, 0 < k i ∧ k i ≤ H := fun i hi ↦ hk i (mem_range.mp (x.ha hi))
  have hpos : 0 < K := prod_pos fun i hi ↦ (hkA i hi).1
  have hle : K ≤ H ^ n := calc
    K ≤ ∏ _i ∈ x.A, H := prod_le_prod' fun i hi ↦ (hkA i hi).2
    _ = H ^ x.A.card := prod_const H
    _ ≤ H ^ n := Nat.pow_le_pow_right hH ((card_le_card x.ha).trans (card_range n).le)
  have hdiv : x.c * K ∣ (C * H ^ n).factorial :=
    Nat.dvd_factorial (Nat.mul_pos x.hp hpos) (Nat.mul_le_mul x.hc hle)
  obtain ⟨d, hd⟩ := (Nat.mul_dvd_mul_left L hdiv).trans hD
  let e := x.B.card - (x.A.card + 2)
  refine ⟨L * (d * D ^ e * ∏ i ∈ x.B, k i), Nat.dvd_mul_right .., ?_⟩
  calc
    _ = D ^ (x.A.card + 1) * (L * (x.c * K) * d) * D ^ e * (∏ i ∈ x.B, k i) := by ring
    _ = _ := by rw [← hd, ← pow_succ, ← pow_add, Nat.add_sub_of_le x.hb.2.1]

theorem normalize (n C L H : ℕ) (hL : 0 < L) (hH : 0 < H) :
    ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ D : ℕ, 0 < D → D₀ ∣ D →
    ∀ k : ℕ → ℕ, (∀ i < n, 0 < k i ∧ k i ≤ H) →
      ∃ s : Dir n C → ℤ, (∀ x, (L:ℤ) ∣ s x) ∧
        ∀ (x : Dir n C) (t m : ℕ → ℕ),
          coeff (pattern D (grow k t) m) x.A x.c * (D:ℤ) *
            (s x * scale n weight m x * scale n weight t x) =
          ∏ b ∈ x.B, pattern D (grow k t) m b := by
  refine ⟨L * (C * H ^ n).factorial, Nat.mul_pos hL (Nat.factorial_pos _), ?_⟩
  intro D _ hD k hk
  choose s hs hscalar using scalar_factor hH hD hk
  refine ⟨fun x ↦ (s x : ℤ), fun x ↦ Nat.cast_dvd_cast (hs x), ?_⟩
  intro x t m
  have h := congrArg (Nat.cast : ℕ → ℤ) (hscalar x)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, pow_succ] at h
  rw [coeff, prod_pattern, prod_pattern, ← h, ← prod_run_scale m x, ← prod_run_scale t x]
  ring

end Erdos172.Tri
