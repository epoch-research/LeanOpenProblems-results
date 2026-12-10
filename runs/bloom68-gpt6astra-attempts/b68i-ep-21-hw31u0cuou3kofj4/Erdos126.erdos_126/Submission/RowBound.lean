import Submission.Energy

/-! Elementary threshold bounds for a row of logarithmic gcd distances.

The heavy terms for one prime lie in a single opposite residue class: choose
one with minimum valuation of the sum with the row's center. The signed-residue
class bound controls their cardinality, and a uniform logarithmic cutoff
controls their weights. No gcd-normalization assumption is used.
-/

namespace Erdos126

/-- Every individual excess weight is bounded by the logarithmic height budget. -/
lemma excess_log_le_log_two_mul {p a b H : ℕ} (hp : p.Prime)
    (ha : 0 < a) (haH : a ≤ H) (hbH : b ≤ H) :
    (excess p a b : ℝ) * Real.log (p : ℝ) ≤ Real.log ((2 * H : ℕ) : ℝ) := by
  have hval : excess p a b ≤ Nat.log p (2 * H) := by
    exact (Nat.sub_le _ _).trans
      (padicValNat_le_energy_cutoff hp (by omega) (by omega))
  calc
    (excess p a b : ℝ) * Real.log (p : ℝ) ≤
        (Nat.log p (2 * H) : ℝ) * Real.log (p : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
      exact_mod_cast hval
    _ ≤ Real.log ((2 * H : ℕ) : ℝ) :=
      energy_cutoff_log_le hp (ha.trans_le haH)

/-- There are at most `|S| * q` terms above the threshold `log (2H) / q`
for any one prime. A minimum-valuation heavy term determines the common
opposite residue class, with the exact correction `v_p(2a)`. -/
lemma card_heavy_excess_le_threshold {A S : Finset ℕ} {H a p : ℕ} {q : ℝ}
    (hpos : ∀ b ∈ A, 0 < b) (hS : ∀ p ∈ S, p.Prime)
    (hs : SumSupported A S) (hH : ∀ b ∈ A, b ≤ H) (hHpos : 0 < H)
    (ha : a ∈ A) (hp : p ∈ S) (hq : 0 < q) :
    (({b ∈ A.erase a |
      Real.log ((2 * H : ℕ) : ℝ) / q < (excess p a b : ℝ) * Real.log (p : ℝ)}).card : ℝ) ≤
      (S.card : ℝ) * q := by
  classical
  let L : ℝ := Real.log ((2 * H : ℕ) : ℝ)
  let C : Finset ℕ := {b ∈ A.erase a | L / q < (excess p a b : ℝ) * Real.log (p : ℝ)}
  change (C.card : ℝ) ≤ (S.card : ℝ) * q
  have hL : 0 < L := by
    apply Real.log_pos
    exact_mod_cast (show 1 < 2 * H by omega)
  have hCA : C ⊆ A := by
    intro b hb
    exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1
  by_cases hC : C.Nonempty
  · obtain ⟨b₀, hb₀, hmin⟩ := C.exists_min_image (fun b => padicValNat p (a + b)) hC
    let e : ℕ := padicValNat p (a + b₀)
    have hweight : L / q <
        ((e - padicValNat p (2 * a) : ℕ) : ℝ) * Real.log (p : ℝ) :=
      (Finset.mem_filter.mp hb₀).2
    have hte : padicValNat p (2 * a) < e := by
      by_contra hnot
      have hz : e - padicValNat p (2 * a) = 0 := by omega
      rw [hz, Nat.cast_zero, zero_mul] at hweight
      exact (not_lt_of_ge (div_pos hL hq).le) hweight
    have hab₀ : 0 < a + b₀ := by have := hpos a ha; omega
    have he : p ^ e ≤ 2 * H := by
      calc
        p ^ e ≤ a + b₀ := Nat.le_of_dvd hab₀ pow_padicValNat_dvd
        _ ≤ 2 * H := by have := hH a ha; have := hH b₀ (hCA hb₀); omega
    have hclass : ∀ b ∈ C, p ^ e ∣ a + b := by
      intro b hb
      exact (pow_dvd_pow p (hmin b hb)).trans pow_padicValNat_dvd
    have henergy := signed_residue_class_bound hpos hS hs hH hHpos
      hCA hp (hpos a ha) he hte hclass
    have hsmall : (C.card : ℝ) * (L / q) ≤ (S.card : ℝ) * L := by
      calc
        (C.card : ℝ) * (L / q) ≤
            (C.card : ℝ) *
              (((e - padicValNat p (2 * a) : ℕ) : ℝ) * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hweight.le (Nat.cast_nonneg _)
        _ = (C.card : ℝ) * ((e - padicValNat p (2 * a) : ℕ) : ℝ) *
            Real.log (p : ℝ) := by ring
        _ ≤ (S.card : ℝ) * L := henergy
    apply (mul_le_mul_iff_left₀ hL).mp
    calc
      (C.card : ℝ) * L ≤ ((S.card : ℝ) * L) * q := by
        apply (div_le_iff₀ hq).mp
        simpa only [mul_div_assoc] using hsmall
      _ = ((S.card : ℝ) * q) * L := by ring
  · have hCe : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    rw [hCe, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hq.le

/-- Heavy/light decomposition for a single prime in a row. Light terms cost
at most `log (2H) / q` each, and the at most `|S| * q` heavy terms cost at
most `log (2H)` each. -/
lemma sum_excess_log_le_threshold {A S : Finset ℕ} {H a p : ℕ} {q : ℝ}
    (hpos : ∀ b ∈ A, 0 < b) (hS : ∀ p ∈ S, p.Prime)
    (hs : SumSupported A S) (hH : ∀ b ∈ A, b ≤ H) (hHpos : 0 < H)
    (ha : a ∈ A) (hp : p ∈ S) (hq : 0 < q) :
    (∑ b ∈ A.erase a, (excess p a b : ℝ) * Real.log (p : ℝ)) ≤
      ((A.erase a).card : ℝ) * Real.log ((2 * H : ℕ) : ℝ) / q +
        (S.card : ℝ) * q * Real.log ((2 * H : ℕ) : ℝ) := by
  classical
  let L : ℝ := Real.log ((2 * H : ℕ) : ℝ)
  let C : Finset ℕ := {b ∈ A.erase a | L / q < (excess p a b : ℝ) * Real.log (p : ℝ)}
  let D : Finset ℕ := {b ∈ A.erase a | ¬ L / q < (excess p a b : ℝ) * Real.log (p : ℝ)}
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hCcard : (C.card : ℝ) ≤ (S.card : ℝ) * q :=
    card_heavy_excess_le_threshold hpos hS hs hH hHpos ha hp hq
  have hCsum : (∑ b ∈ C, (excess p a b : ℝ) * Real.log (p : ℝ)) ≤
      (S.card : ℝ) * q * L := by
    calc
      (∑ b ∈ C, (excess p a b : ℝ) * Real.log (p : ℝ)) ≤ ∑ _b ∈ C, L := by
        apply Finset.sum_le_sum
        intro b hb
        exact excess_log_le_log_two_mul (hS p hp) (hpos a ha) (hH a ha)
          (hH b (Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1))
      _ = (C.card : ℝ) * L := by simp
      _ ≤ (S.card : ℝ) * q * L := mul_le_mul_of_nonneg_right hCcard hL
  have hDcard : (D.card : ℝ) ≤ ((A.erase a).card : ℝ) := by
    exact_mod_cast (Finset.card_filter_le (A.erase a)
      (fun b => ¬ L / q < (excess p a b : ℝ) * Real.log (p : ℝ)))
  have hDsum : (∑ b ∈ D, (excess p a b : ℝ) * Real.log (p : ℝ)) ≤
      ((A.erase a).card : ℝ) * L / q := by
    calc
      (∑ b ∈ D, (excess p a b : ℝ) * Real.log (p : ℝ)) ≤ ∑ _b ∈ D, L / q := by
        apply Finset.sum_le_sum
        intro b hb
        exact le_of_not_gt (Finset.mem_filter.mp hb).2
      _ = (D.card : ℝ) * (L / q) := by simp
      _ ≤ ((A.erase a).card : ℝ) * (L / q) :=
        mul_le_mul_of_nonneg_right hDcard (div_nonneg hL hq.le)
      _ = ((A.erase a).card : ℝ) * L / q := by rw [mul_div_assoc]
  calc
    (∑ b ∈ A.erase a, (excess p a b : ℝ) * Real.log (p : ℝ)) =
        (∑ b ∈ C, (excess p a b : ℝ) * Real.log (p : ℝ)) +
          ∑ b ∈ D, (excess p a b : ℝ) * Real.log (p : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not (A.erase a)
        (fun b => L / q < (excess p a b : ℝ) * Real.log (p : ℝ))
        (fun b => (excess p a b : ℝ) * Real.log (p : ℝ))).symm
    _ ≤ (S.card : ℝ) * q * L + ((A.erase a).card : ℝ) * L / q :=
      add_le_add hCsum hDsum
    _ = ((A.erase a).card : ℝ) * L / q + (S.card : ℝ) * q * L := add_comm _ _

/-- The row bound for logarithmic gcd distances, with an arbitrary positive
real threshold parameter. Here `L = log (2H)`, `k = |S|`, and
`N = |A \\ {a}|`; no primitive-set assumption is required. -/
lemma sum_log_gcd_distance_le_threshold {A S : Finset ℕ} {H a : ℕ} {q : ℝ}
    (hpos : ∀ b ∈ A, 0 < b) (hS : ∀ p ∈ S, p.Prime)
    (hs : SumSupported A S) (hH : ∀ b ∈ A, b ≤ H) (hHpos : 0 < H)
    (ha : a ∈ A) (hq : 0 < q) :
    (∑ b ∈ A.erase a, Real.log ((max a b / Nat.gcd a b : ℕ) : ℝ)) ≤
      2 * ((S.card : ℝ) * ((A.erase a).card : ℝ) *
        Real.log ((2 * H : ℕ) : ℝ) / q +
        (S.card : ℝ) ^ 2 * q * Real.log ((2 * H : ℕ) : ℝ)) := by
  calc
    (∑ b ∈ A.erase a, Real.log ((max a b / Nat.gcd a b : ℕ) : ℝ)) ≤
        ∑ b ∈ A.erase a, 2 * ∑ p ∈ S, (excess p a b : ℝ) * Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro b hb
      have hbA : b ∈ A := Finset.mem_of_mem_erase hb
      have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
      exact log_gcd_distance_le_excess (hpos a ha) (hpos b hbA) hab
        (hs a ha b hbA hab) hS
    _ = 2 * ∑ p ∈ S, ∑ b ∈ A.erase a,
        (excess p a b : ℝ) * Real.log (p : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ _p ∈ S,
        (((A.erase a).card : ℝ) * Real.log ((2 * H : ℕ) : ℝ) / q +
          (S.card : ℝ) * q * Real.log ((2 * H : ℕ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun p hp =>
        sum_excess_log_le_threshold hpos hS hs hH hHpos ha hp hq
    _ = 2 * ((S.card : ℝ) * ((A.erase a).card : ℝ) *
        Real.log ((2 * H : ℕ) : ℝ) / q +
        (S.card : ℝ) ^ 2 * q * Real.log ((2 * H : ℕ) : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

end Erdos126
