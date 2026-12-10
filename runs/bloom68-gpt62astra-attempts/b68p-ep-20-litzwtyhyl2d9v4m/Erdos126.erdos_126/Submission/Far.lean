import Submission.Height
import Submission.Global
import Submission.Local

/-! Bounding the far neighbors of one element by prime-indexed tag classes. -/

namespace Erdos126

private theorem sum_delta_log_le (S : Finset ℕ) :
    ∑ p ∈ S, (delta p : ℝ) * Real.log p ≤ Real.log 2 := by
  classical
  calc
    ∑ p ∈ S, (delta p : ℝ) * Real.log p =
        ∑ p ∈ S, if p = 2 then Real.log p else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p = 2 <;> simp [delta, hp]
    _ ≤ Real.log 2 := by
      by_cases h : 2 ∈ S <;> simp [h, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

/-- Subtracting the total `delta` contribution leaves at least `H / 4` to distribute. -/
private theorem exists_prime_of_far {S : Finset ℕ} {x y : ℕ} {H : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hS : (rs x y).primeFactors ⊆ S) (hSn : S.Nonempty)
    (hfar : H / 2 ≤ ht x y) :
    ∃ p ∈ S, H / (4 * (S.card : ℝ)) ≤
      (((rs x y).factorization p : ℝ) - (delta p : ℝ)) * Real.log p := by
  classical
  apply Finset.exists_le_of_sum_le (f := fun _ : ℕ => H / (4 * (S.card : ℝ))) hSn
  calc
    ∑ _p ∈ S, H / (4 * (S.card : ℝ)) = H / 4 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSn.card_pos.ne'
      field_simp [hcard]
    _ ≤ Real.log (rs x y) - ∑ p ∈ S, (delta p : ℝ) * Real.log p := by
      linarith [log_rs_lower hx hy, sum_delta_log_le S]
    _ = _ := by simp only [sub_mul, Finset.sum_sub_distrib, ← sum_mass_eq hS, mass]

open Classical in
/-- If every qualifying single-tag class has size at most `M`, then `a` has at most
`S.card * M` far neighbors. -/
theorem far_card_le {A S : Finset ℕ} {a : ℕ} {H : ℝ} {M : ℕ}
    (ha : a ∈ A) (hpos : ∀ x ∈ A, 0 < x) (hprime : ∀ p ∈ S, p.Prime)
    (hSn : S.Nonempty) (hH : 0 < H)
    (hS : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (rs x y).primeFactors ⊆ S)
    (hc : ∀ p ∈ S, ∀ e : ℕ, delta p < e →
      H / (4 * (S.card : ℝ)) ≤ ((e : ℝ) - (delta p : ℝ)) * Real.log p →
      ∀ B : Finset ℕ, B ⊆ A → (∀ x ∈ B, ∀ y ∈ B, tag p e x = tag p e y) → B.card ≤ M) :
    (A.filter (fun b => H / 2 ≤ ht a b)).card ≤ S.card * M := by
  classical
  let T := H / (4 * (S.card : ℝ))
  have hT : 0 < T := div_pos hH (mul_pos (by norm_num) (Nat.cast_pos.mpr hSn.card_pos))
  let B (p : ℕ) := A.filter fun b =>
    T ≤ (((rs b a).factorization p : ℝ) - (delta p : ℝ)) * Real.log p
  have hcover : A.filter (fun b => H / 2 ≤ ht a b) ⊆ S.biUnion B := by
    intro b hb
    obtain ⟨hbA, hfar⟩ := Finset.mem_filter.mp hb
    have hne : b ≠ a := by
      intro h
      rw [h, ht_self (hpos a ha)] at hfar
      linarith
    rw [ht_comm a b] at hfar
    obtain ⟨p, hp, hweight⟩ :=
      exists_prime_of_far (hpos b hbA) (hpos a ha) (hS b hbA a ha hne) hSn hfar
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hbA, hweight⟩⟩
  refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le_card_mul S B M ?_)
  intro p hp
  rcases (B p).eq_empty_or_nonempty with hB | hB
  · simp [hB]
  -- At the minimum valuation all members still contribute and have the tag opposite to `a`.
  obtain ⟨b, hb, hmin⟩ := (B p).exists_min_image (fun x => (rs x a).factorization p) hB
  let e := (rs b a).factorization p
  have heT : T ≤ ((e : ℝ) - (delta p : ℝ)) * Real.log p := (Finset.mem_filter.mp hb).2
  have he : delta p < e := Nat.cast_lt.mp <| sub_pos.mp <|
    pos_of_mul_pos_left (hT.trans_le heT) (Real.log_natCast_nonneg p)
  have htag (x : ℕ) (hx : x ∈ B p) : tag p e x = opp (tag p e a) :=
    (rs_level (hprime p hp) (lt_of_le_of_lt (Nat.zero_le _) he)
      (hpos x (Finset.mem_filter.mp hx).1) (hpos a ha)).mp (hmin x hx)
  exact hc p hp e he heT (B p) (Finset.filter_subset _ _) fun x hx y hy =>
    (htag x hx).trans (htag y hy).symm

end Erdos126
