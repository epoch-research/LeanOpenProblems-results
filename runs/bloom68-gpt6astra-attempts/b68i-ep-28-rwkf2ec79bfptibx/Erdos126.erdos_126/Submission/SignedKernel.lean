import Submission.Kernel

/-!
# Signed ultrametric kernels

Threshold equivalence classes express the absolute kernel as a sum of Gram
matrices. A coherent sign choice recovers the original signed kernel.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Erdos126Aux

/-- A bounded natural-valued ultrametric similarity is a sum of partition Gram matrices. -/
private theorem nat_ultrametric_energy_nonneg {V : Type*} [Fintype V]
    (K : V → V → ℕ) (h : ℕ)
    (hsymm : ∀ i j, K i j = K j i)
    (hdiag : ∀ i, K i i = h)
    (hbound : ∀ i j, K i j ≤ h)
    (htri : ∀ x i j, min (K x i) (K x j) ≤ K i j)
    (u : V → ℝ) :
    0 ≤ PolynomialBoundAudit.energy (fun i j => (K i j : ℝ)) u := by
  classical
  let M : ℕ → V → V → ℝ := fun k i j => if k < K i j then 1 else 0
  have hsum (i j : V) :
      (K i j : ℝ) = ∑ k ∈ Finset.range h, M k i j := by
    dsimp [M]
    rw [Finset.sum_boole]
    have hf : (Finset.range h).filter (fun k => k < K i j) = Finset.range (K i j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hk => hk.2, fun hk => ⟨lt_of_lt_of_le hk (hbound i j), hk⟩⟩
    rw [hf, Finset.card_range]
  have hlevel (k : ℕ) (hk : k ∈ Finset.range h) :
      0 ≤ PolynomialBoundAudit.energy (M k) u := by
    let s : Setoid V :=
      { r := fun i j => k < K i j
        iseqv :=
          { refl := fun i => by simpa only [hdiag] using Finset.mem_range.mp hk
            symm := fun {i j} hij => by simpa only [hsymm j i] using hij
            trans := fun {i j l} hij hjl => by
              have hji : k < K j i := by simpa only [hsymm j i] using hij
              exact (lt_min hji hjl).trans_le (htri j i l) } }
    have heq (i j : V) : Quotient.mk s i = Quotient.mk s j ↔ k < K i j :=
      ⟨Quotient.exact, fun hij => Quotient.sound (s := s) hij⟩
    simpa only [heq, M] using
      (PolynomialBoundAudit.partition_gram_nonneg (Quotient.mk s) u)
  calc
    PolynomialBoundAudit.energy (fun i j => (K i j : ℝ)) u =
        ∑ k ∈ Finset.range h, PolynomialBoundAudit.energy (M k) u := by
      simp only [PolynomialBoundAudit.energy, hsum, Finset.mul_sum, Finset.sum_mul]
      calc
        (∑ i, ∑ j, ∑ k ∈ Finset.range h, u i * M k i j * u j) =
            ∑ i, ∑ k ∈ Finset.range h, ∑ j, u i * M k i j * u j := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]
    _ ≥ 0 := Finset.sum_nonneg hlevel

/-- Coherent signs and positivity of the absolute kernel of a signed ultrametric. -/
theorem signed_ultrametric_data {V : Type*} [Fintype V]
    (g : V → V → ℤ) (h : ℕ)
    (hsymm : ∀ i j, g i j = g j i)
    (hdiag : ∀ i, g i i = (h : ℤ))
    (hbound : ∀ i j, |g i j| ≤ (h : ℤ))
    (htri : ∀ x i j, g x i ≠ 0 → g x j ≠ 0 →
      min |g x i| |g x j| ≤ |g i j| ∧
      (0 < g i j ↔ (0 < g x i ↔ 0 < g x j))) :
    ∃ d : V → ℝ, (∀ i, (d i)^2 = 1) ∧
      (∀ i j, (g i j : ℝ) = d i * d j * (|g i j| : ℝ)) ∧
      (∀ u : V → ℝ,
        0 ≤ PolynomialBoundAudit.energy (fun i j => (|g i j| : ℝ)) u) := by
  classical
  by_cases hz : h = 0
  · have hg : ∀ i j, g i j = 0 := by
      intro i j
      have hb := hbound i j
      rw [hz, Nat.cast_zero] at hb
      exact abs_nonpos_iff.mp hb
    refine ⟨fun _ => 1, ?_, ?_, ?_⟩
    · intro i
      norm_num
    · intro i j
      simp [hg]
    · intro u
      simp [hg, PolynomialBoundAudit.energy]
  have habstri (x i j : V) : min |g x i| |g x j| ≤ |g i j| := by
    by_cases hi : g x i = 0
    · simp [hi, abs_nonneg]
    by_cases hj : g x j = 0
    · simp [hj, abs_nonneg]
    exact (htri x i j hi hj).1
  have hpsd (u : V → ℝ) :
      0 ≤ PolynomialBoundAudit.energy (fun i j => (|g i j| : ℝ)) u := by
    have hb (i j : V) : (g i j).natAbs ≤ h := by
      exact_mod_cast (show ((g i j).natAbs : ℤ) ≤ (h : ℤ) by
        simpa only [Int.natCast_natAbs] using hbound i j)
    have ht (x i j : V) : min (g x i).natAbs (g x j).natAbs ≤ (g i j).natAbs := by
      exact_mod_cast (show min ((g x i).natAbs : ℤ) ((g x j).natAbs : ℤ) ≤
          ((g i j).natAbs : ℤ) by simpa only [Int.natCast_natAbs] using habstri x i j)
    have hp := nat_ultrametric_energy_nonneg (fun i j => (g i j).natAbs) h
      (fun i j => by rw [hsymm i j]) (fun i => by simp [hdiag]) hb ht u
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hp
  let s : Setoid V :=
    { r := fun i j => g i j ≠ 0
      iseqv :=
        { refl := fun i => by rw [hdiag]; exact_mod_cast hz
          symm := fun {i j} hij => by simpa only [hsymm j i] using hij
          trans := fun {i j k} hij hjk => by
            have hji : g j i ≠ 0 := by simpa only [hsymm j i] using hij
            exact abs_pos.mp ((lt_min (abs_pos.mpr hji) (abs_pos.mpr hjk)).trans_le
              (htri j i k hji hjk).1) } }
  let r : V → V := fun i => (Quotient.mk s i).out
  have hr (i : V) : g (r i) i ≠ 0 := Quotient.mk_out i
  let d : V → ℝ := fun i => if 0 < g (r i) i then 1 else -1
  refine ⟨d, ?_, ?_, hpsd⟩
  · intro i
    dsimp [d]
    split_ifs <;> norm_num
  · intro i j
    by_cases hij : g i j = 0
    · simp [hij]
    have hre : r j = r i := congrArg Quotient.out (Quotient.sound (s.symm hij))
    have hrj : g (r i) j ≠ 0 := by simpa only [hre] using hr j
    have hc := (htri (r i) i j (hr i) hrj).2
    dsimp only [d]
    rw [hre]
    by_cases hi : 0 < g (r i) i <;> by_cases hj : 0 < g (r i) j <;>
      simp only [hi, hj, if_true, if_false]
    · have hp : 0 < g i j := hc.mpr (by simp [hi, hj])
      rw [abs_of_pos (show (0 : ℝ) < g i j by exact_mod_cast hp)]
      ring
    · have hn : g i j ≤ 0 := le_of_not_gt (fun hp => hj ((hc.mp hp).mp hi))
      rw [abs_of_nonpos (show (g i j : ℝ) ≤ 0 by exact_mod_cast hn)]
      ring
    · have hn : g i j ≤ 0 := le_of_not_gt (fun hp => hi ((hc.mp hp).mpr hj))
      rw [abs_of_nonpos (show (g i j : ℝ) ≤ 0 by exact_mod_cast hn)]
      ring
    · have hp : 0 < g i j := hc.mpr (by simp [hi, hj])
      rw [abs_of_pos (show (0 : ℝ) < g i j by exact_mod_cast hp)]
      ring

end Erdos126Aux
