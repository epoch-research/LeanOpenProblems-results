import Submission.Proof.SharpDefs

/-! # Quadratic upper bound on a coprime row

Expand the product of two sieve tests on the union of their prime coordinates.
Every monomial counts multiples of a squarefree product on the row, with
absolute error at most one. Thus the error is additive in the absolute
coefficients, while in the main term distinct tests are orthogonal.
-/

namespace Erdos970.Research.Brun.Sharp
open Finset
noncomputable section

/-- Requiring all primes of `E` to hit a point restricts the row modulus. -/
private theorem hit_row {E : Finset ℕ} {d : ℕ} (hE : ∀ p ∈ E, p.Prime)
    (hc : ∀ p ∈ E, d.Coprime p) (a : ℤ) (m : ℕ) :
    liv ∅ (d * denom E) a m =
      (liv ∅ d a m).filter (fun x => ∀ p ∈ E, p ∣ x.natAbs) := by
  ext x
  simp only [liv, mem_filter, notMem_empty, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨hx, hm⟩
    have hprod : denom E ∣ x.natAbs := (dvd_mul_left _ _).trans hm
    exact ⟨⟨hx, (dvd_mul_right _ _).trans hm⟩, fun p hp =>
      (dvd_prod_of_mem id hp).trans hprod⟩
  · rintro ⟨⟨hx, hdx⟩, hh⟩
    have hcop : d.Coprime (denom E) := Nat.Coprime.prod_right hc
    exact ⟨hx, hcop.mul_dvd_of_dvd_of_dvd hdx
      (prod_primes_dvd x.natAbs (fun p hp => (hE p hp).prime) hh)⟩

/-- The absolute error for each hit monomial, including the empty one. -/
private theorem hit_error {E : Finset ℕ} {d : ℕ} (hE : ∀ p ∈ E, p.Prime)
    (hd : 0 < d) (a : ℤ) (m : ℕ) :
    |((liv ∅ (d * denom E) a m).card : ℝ) -
        (m : ℝ) / d * ∏ p ∈ E, (p : ℝ)⁻¹| ≤ 1 := by
  have hpos : 0 < denom E := prod_pos fun p hp => (hE p hp).pos
  have h := approx_empty (d * denom E) (Nat.mul_pos hd hpos) (by simp) a m
  simpa [vol, denom, div_eq_mul_inv, prod_inv_distrib, mul_assoc, mul_comm, mul_left_comm] using h

/-- Moment bound for a product of `1 + c p * I[p ∣ x]` with arbitrary signed
coefficients. No absolute value is taken in the main term. -/
private theorem product_moment {U : Finset ℕ} {d : ℕ} (hU : ∀ p ∈ U, p.Prime)
    (hd : 0 < d) (hc : ∀ p ∈ U, d.Coprime p) (a : ℤ) (m : ℕ) (c : ℕ → ℝ) :
    (∑ x ∈ liv ∅ d a m, ∏ p ∈ U, (1 + if p ∣ x.natAbs then c p else 0)) ≤
      (m : ℝ) / d * (∏ p ∈ U, (1 + c p * (p : ℝ)⁻¹)) + ∏ p ∈ U, (1 + |c p|) := by
  classical
  calc
    _ = ∑ E ∈ U.powerset, (∏ p ∈ E, c p) * ((liv ∅ (d * denom E) a m).card : ℝ) := by
      simp_rw [prod_one_add, prod_ite_zero]
      rw [sum_comm]
      refine sum_congr rfl fun E hE => ?_
      have hsub := mem_powerset.mp hE
      rw [hit_row (fun p hp => hU p (hsub hp)) (fun p hp => hc p (hsub hp)),
        natCast_card_filter, mul_sum]
      simp only [mul_ite, mul_one, mul_zero]
    _ ≤ ∑ E ∈ U.powerset, ((m : ℝ) / d * (∏ p ∈ E, (c p * (p : ℝ)⁻¹)) +
          ∏ p ∈ E, |c p|) := by
      refine sum_le_sum fun E hE => ?_
      have hsub := mem_powerset.mp hE
      let C := ∏ p ∈ E, c p
      let N : ℝ := (liv ∅ (d * denom E) a m).card
      let M := (m : ℝ) / d * ∏ p ∈ E, (p : ℝ)⁻¹
      have herr : |N - M| ≤ 1 := hit_error (fun p hp => hU p (hsub hp)) hd a m
      have h : C * (N - M) ≤ |C| := calc
        _ ≤ |C * (N - M)| := le_abs_self _
        _ = |C| * |N - M| := abs_mul ..
        _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left herr (abs_nonneg _)
        _ = |C| := mul_one _
      rw [prod_mul_distrib, ← abs_prod]
      calc
        C * N ≤ C * M + |C| := by linarith only [h]
        _ = _ := by dsimp only [C, M]; ring
    _ = _ := by simp only [prod_one_add, sum_add_distrib, mul_sum]

private def test (A : Finset ℕ) (x : ℤ) : ℝ :=
  ∏ p ∈ A, if p ∣ x.natAbs then 1 - (p : ℝ) else 1

private def coeff (A B : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ A ∧ p ∈ B then (p : ℝ) * ((p : ℝ) - 2) else -(p : ℝ)

private def amplitude (A : Finset ℕ) : ℝ := ∏ p ∈ A, (1 + (p : ℝ))

/-- Write two products on the same set of coordinates, padding by units. -/
private theorem pad_pair (A B : Finset ℕ) (f g : ℕ → ℝ) :
    (∏ p ∈ A, f p) * (∏ p ∈ B, g p) =
      ∏ p ∈ A ∪ B, (if p ∈ A then f p else 1) * (if p ∈ B then g p else 1) := by
  simp only [prod_mul_distrib, prod_ite_mem, inter_eq_right.mpr subset_union_left,
    inter_eq_right.mpr subset_union_right]

private theorem pair_value (A B : Finset ℕ) (x : ℤ) :
    test A x * test B x = ∏ p ∈ A ∪ B, (1 + if p ∣ x.natAbs then coeff A B p else 0) := by
  unfold test
  rw [pad_pair]
  refine prod_congr rfl fun p hp => ?_
  by_cases hh : p ∣ x.natAbs
  · by_cases ha : p ∈ A
    · by_cases hb : p ∈ B <;> simp [coeff, ha, hb, hh] <;> ring
    · have hb := (mem_union.mp hp).resolve_left ha
      simp [coeff, ha, hb, hh, sub_eq_add_neg]
  · simp [hh]

/-- The main term vanishes on a mismatched coordinate. On the diagonal
its Euler product is exactly the inverse of the sieve weight. -/
private theorem pair_mean (A B : Finset ℕ) (hU : ∀ p ∈ A ∪ B, p.Prime) :
    (∏ p ∈ A ∪ B, (1 + coeff A B p * (p : ℝ)⁻¹)) =
      if B = A then (wt A)⁻¹ else 0 := by
  classical
  by_cases h : B = A
  · subst B
    rw [if_pos rfl, union_self, wt, prod_inv_distrib, inv_inv]
    refine prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hU p (mem_union_left _ hp)).ne_zero
    simp only [coeff, hp, and_self, if_true]
    field_simp
    ring
  · rw [if_neg h]
    obtain ⟨p, hdiff⟩ := not_forall.mp (Finset.ext_iff.not.mp h)
    have hmem : p ∈ A ∪ B := mem_union.mpr (by tauto)
    have hnot : ¬ (p ∈ A ∧ p ∈ B) := by tauto
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hU p hmem).ne_zero
    exact prod_eq_zero hmem (by simp [coeff, hnot, hp0])

/-- The coefficient majorant factors into separate costs for the two tests. -/
private theorem pair_error (A B : Finset ℕ) (hU : ∀ p ∈ A ∪ B, p.Prime) :
    (∏ p ∈ A ∪ B, (1 + |coeff A B p|)) ≤ amplitude A * amplitude B := by
  unfold amplitude
  rw [pad_pair]
  refine prod_le_prod (fun p _ => by positivity) fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hU p hp).two_le
  have hpos := mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sub_nonneg.mpr hp2)
  by_cases ha : p ∈ A
  · by_cases hb : p ∈ B
    · simp only [coeff, ha, hb, and_self, if_true, abs_of_nonneg hpos]
      nlinarith
    · simp [coeff, ha, hb]
  · have hb := (mem_union.mp hp).resolve_left ha
    simp [coeff, ha, hb]

/-- The weighted pair contributes a main term only on the diagonal. -/
private theorem weighted_pair (A B : Finset ℕ) {d : ℕ} (hU : ∀ p ∈ A ∪ B, p.Prime)
    (hd : 0 < d) (hc : ∀ p ∈ A ∪ B, d.Coprime p) (a : ℤ) (m : ℕ) :
    (∑ x ∈ liv ∅ d a m, (wt A * test A x) * (wt B * test B x)) ≤
      (if B = A then (m : ℝ) / d * wt A else 0) +
        (wt A * amplitude A) * (wt B * amplitude B) := by
  have hh := product_moment hU hd hc a m (coeff A B)
  simp_rw [← pair_value] at hh
  rw [pair_mean A B hU] at hh
  have hbound := hh.trans (add_le_add le_rfl (pair_error A B hU))
  have hA : 0 < wt A := wt_pos fun p hp => hU p (mem_union_left _ hp)
  have hB : 0 < wt B := wt_pos fun p hp => hU p (mem_union_right _ hp)
  calc
    _ = (wt A * wt B) * ∑ x ∈ liv ∅ d a m, test A x * test B x := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ (wt A * wt B) * ((m : ℝ) / d * (if B = A then (wt A)⁻¹ else 0) +
          amplitude A * amplitude B) := mul_le_mul_of_nonneg_left hbound (mul_nonneg hA.le hB.le)
    _ = _ := by
      rw [mul_add]
      congr 1
      · by_cases h : B = A
        · subst B
          simp only [if_true]
          calc
            _ = (m : ℝ) / d * wt A * (wt A * (wt A)⁻¹) := by ring
            _ = _ := by rw [mul_inv_cancel₀ hA.ne', mul_one]
        · simp [h]
      · ring

/-- Mean square of the unnormalized sieve score on the entire unsifted row. -/
theorem raw_score_square {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (Q d : ℕ) (hd : 0 < d)
    (hc : ∀ p ∈ s, d.Coprime p) (a : ℤ) (m : ℕ) :
    (∑ x ∈ liv ∅ d a m, (∑ A ∈ family s Q,
      wt A * ∏ p ∈ A, (if p ∣ x.natAbs then 1 - (p : ℝ) else 1)) ^ 2) ≤
      (m : ℝ) / d * mass s Q + (cost s Q) ^ 2 := by
  classical
  let F := family s Q
  let W (x : ℤ) := ∑ A ∈ F, wt A * test A x
  have hsub {A : Finset ℕ} (hA : A ∈ F) : A ⊆ s := (mem_family.mp hA).1
  have diag : (∑ A ∈ F, ∑ B ∈ F, if B = A then (m : ℝ) / d * wt A else 0) =
      (m : ℝ) / d * mass s Q := by
    rw [mass, mul_sum]
    exact sum_congr rfl fun A hA => by simp [F, hA]
  have boundary : (∑ A ∈ F, ∑ B ∈ F, (wt A * amplitude A) * (wt B * amplitude B)) =
      (cost s Q)^2 := by
    change _ = (∑ A ∈ F, wt A * amplitude A)^2
    rw [sq, sum_mul]
    simp only [mul_sum]
  calc
    (∑ x ∈ liv ∅ d a m, W x ^ 2) = ∑ A ∈ F, ∑ B ∈ F, ∑ x ∈ liv ∅ d a m,
        (wt A * test A x) * (wt B * test B x) := by
      simp only [W, sq, sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ A ∈ F, ∑ B ∈ F, ((if B = A then (m : ℝ) / d * wt A else 0) +
          (wt A * amplitude A) * (wt B * amplitude B)) := by
      refine sum_le_sum fun A hA => sum_le_sum fun B hB => ?_
      have hu : A ∪ B ⊆ s := union_subset (hsub hA) (hsub hB)
      exact weighted_pair A B (fun p hp => hs p (hu hp)) hd (fun p hp => hc p (hu hp)) a m
    _ = _ := by simp only [sum_add_distrib, diag, boundary]

/-- The row sieve in mean square, with boundary error additive in the squared cost. -/
theorem row_square {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (Q d : ℕ) (hd : 0 < d)
    (hc : ∀ p ∈ s, d.Coprime p) (a : ℤ) (m : ℕ) :
    ((liv s d a m).card : ℝ) * (mass s Q)^2 ≤ (m : ℝ)/d * mass s Q + (cost s Q)^2 := by
  classical
  let F := family s Q
  let W (x : ℤ) := ∑ A ∈ F, wt A * test A x
  have hsub {A : Finset ℕ} (hA : A ∈ F) : A ⊆ s := (mem_family.mp hA).1
  have hgood (x : ℤ) (hx : x ∈ liv s d a m) : W x = mass s Q := by
    refine sum_congr rfl fun A hA => ?_
    have hv : test A x = 1 := by
      refine prod_eq_one fun p hp => ?_
      exact if_neg ((mem_filter.mp hx).2.2 p (hsub hA hp))
    rw [hv, mul_one]
  have hbase : liv s d a m ⊆ liv ∅ d a m := by
    intro x hx
    obtain ⟨hi, hdx, _⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hi, hdx, by simp⟩
  calc
    _ = ∑ x ∈ liv s d a m, W x ^ 2 := by
      rw [sum_congr rfl (fun x hx => congrArg (· ^ 2) (hgood x hx))]
      simp
    _ ≤ ∑ x ∈ liv ∅ d a m, W x ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hbase (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := raw_score_square hs Q d hd hc a m

end
end Erdos970.Research.Brun.Sharp
