import Submission.Tiers

/-!
# Uniform averages along a progression

We count the additional primes in a window by their shifts, so that uniform
bounds for three distinct shifts suffice for the triple moment.
-/

open Finset Real

namespace Erdos5

/-- The equally weighted sample of `M` rows starting at `u` with step `W`. -/
noncomputable def progression (u W M : ℕ) : Sample where
  rows := (range M).image (fun m => u + W*m)
  w := fun _ => 1 / (M : ℝ)
  nonneg := fun _ _ => by positivity

theorem progression_avg {u W M : ℕ} (hW : 0 < W) (f : ℕ → ℝ) :
    (progression u W M).avg f = (∑ m ∈ range M, f (u + W*m)) / M := by
  have hinj : Set.InjOn (fun m : ℕ => u + W*m) (range M) := by
    intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hW (Nat.add_left_cancel h)
  simp only [Sample.avg, progression, sum_image hinj, ← mul_sum]
  rw [one_div, div_eq_mul_inv, mul_comm]

theorem progression_prob {u W M : ℕ} (hW : 0 < W) (hM : 0 < M) :
    (progression u W M).avg (fun _ => 1) = 1 := by
  rw [progression_avg hW, sum_const, card_range, nsmul_eq_mul, mul_one, div_self (by positivity)]

/-- For each prime pair, erase its two shifts before counting the third prime.
The subtraction takes place in `ℕ`, even for rows containing fewer than two primes. -/
private lemma row_triples {n L : ℕ} {A B V : Finset ℕ}
    (ha : A ⊆ V) (hb : B ⊆ V) (hv : V ⊆ Icc 0 L) (hab : Disjoint A B)
    (hlive : ∀ c ≤ L, (n + c).Prime → c ∈ V) :
    (blockCount A n : ℝ) * (blockCount B n : ℝ) * ((blockCount (Icc 0 L) n - 2 : ℕ) : ℝ) =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ (V.erase a).erase b,
        if (n + a).Prime ∧ (n + b).Prime ∧ (n + c).Prime then (1 : ℝ) else 0 := by
  have he : (Icc 0 L).filter (fun c => (n + c).Prime) = V.filter (fun c => (n + c).Prime) := by
    ext c
    simp only [mem_filter]
    exact ⟨fun h => ⟨hlive c (mem_Icc.mp h.1).2 h.2, h.2⟩, fun h => ⟨hv h.1, h.2⟩⟩
  unfold blockCount
  rw [he, mul_assoc, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun a haA => ?_
  by_cases pa : (n + a).Prime
  · rw [if_pos pa, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun b hbB => ?_
    by_cases pb : (n + b).Prime
    · have hba : b ≠ a := fun h => disjoint_left.mp hab haA (h ▸ hbB)
      have haV : a ∈ V.filter (fun c => (n + c).Prime) := mem_filter.mpr ⟨ha haA, pa⟩
      have hbV : b ∈ (V.filter (fun c => (n + c).Prime)).erase a :=
        mem_erase.mpr ⟨hba, mem_filter.mpr ⟨hb hbB, pb⟩⟩
      simp [pa, pb, filter_erase, card_erase_of_mem hbV, card_erase_of_mem haV, Nat.sub_sub]
    · simp [pb]
  · simp [pa]

/-- A bound for every distinct triple of shifts bounds the triple moment of the sample. -/
theorem progression_triples {u W M L : ℕ} {A B V : Finset ℕ} {D : ℝ}
    (hW : 0 < W) (hM : 0 < M) (hD : 0 ≤ D)
    (ha : A ⊆ V) (hb : B ⊆ V) (hv : V ⊆ Icc 0 L) (hab : Disjoint A B)
    (hlive : ∀ m < M, ∀ c ≤ L, (u + W*m + c).Prime → c ∈ V)
    (hub : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ V, c ≠ a → c ≠ b →
      (((range M).filter (fun m => (u + W*m + a).Prime ∧ (u + W*m + b).Prime ∧
        (u + W*m + c).Prime)).card : ℝ) ≤ D * M) :
    (progression u W M).avg (fun n => (blockCount A n : ℝ) * (blockCount B n : ℝ) *
      ((blockCount (Icc 0 L) n - 2 : ℕ) : ℝ)) ≤ (A.card : ℝ) * B.card * V.card * D := by
  rw [progression_avg hW, div_le_iff₀ (by positivity)]
  calc
    _ = ∑ m ∈ range M, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ (V.erase a).erase b,
        if (u + W*m + a).Prime ∧ (u + W*m + b).Prime ∧ (u + W*m + c).Prime
          then (1 : ℝ) else 0 := by
      exact sum_congr rfl fun m hm => row_triples ha hb hv hab (hlive m (mem_range.mp hm))
    _ ≤ ∑ _ ∈ A, ∑ _ ∈ B, ∑ _ ∈ V, D * M := by
      rw [Finset.sum_comm]
      refine sum_le_sum fun a haA => ?_
      rw [Finset.sum_comm]
      refine sum_le_sum fun b hbB => ?_
      rw [Finset.sum_comm]
      have hsub : (V.erase a).erase b ⊆ V := (erase_subset _ _).trans (erase_subset _ _)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      refine sum_le_sum fun c hc => ?_
      obtain ⟨hcb, hc⟩ := mem_erase.mp hc
      obtain ⟨hca, hc⟩ := mem_erase.mp hc
      rw [sum_boole]
      exact hub a haA b hbB c hc hca hcb
    _ = _ := by simp only [sum_const, nsmul_eq_mul, mul_assoc]

end Erdos5
