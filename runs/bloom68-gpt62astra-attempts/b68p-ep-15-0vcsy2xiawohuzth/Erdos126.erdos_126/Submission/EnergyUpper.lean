import Submission.Common
import Submission.UpperCount

/-! An upper bound on the energy of a set of bounded pairwise height. -/

namespace Erdos126Aux

open Finset EnergyUpper

/-- Every element is active on just `L` consecutive levels, at most `L` of
which are in the truncation `range K`. -/
private theorem sum_card_active_le (p L K : ℕ) (B : Finset ℕ) :
    ∑ k ∈ range K, ((active p L k B).card : ℝ) ≤ (B.card : ℝ) * L := by
  simp only [active, ← sum_boole]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ B, (L : ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_boole]
      have hsub : ((range K).filter fun k => k ∈ Ico (x.factorization p) (x.factorization p + L)) ⊆
          Ico (x.factorization p) (x.factorization p + L) := fun _ hk => (mem_filter.mp hk).2
      have hc := card_le_card hsub
      simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at hc
      exact_mod_cast hc
    _ = _ := by simp [nsmul_eq_mul]

/-- The total weighted excess on distinct ordered pairs is at most the size of
`B` times the logarithm of twice the height bound. -/
theorem energy_le {p H : ℕ} {B : Finset ℕ} (hp : p.Prime) (hH : 0 < H)
    (hb : ∀ x ∈ B, 0 < x) (hbound : ∀ x ∈ B, ∀ y ∈ B, ht x y ≤ H) :
    energy p B ≤ (B.card : ℝ) * Real.log (2 * (H : ℝ)) := by
  let L := Nat.log p (2 * H)
  let K := B.offDiag.sup fun xy =>
    max ((xy.1 + xy.2).factorization p) ((Nat.dist xy.1 xy.2).factorization p)
  have hlev (xy : ℕ × ℕ) (hxy : xy ∈ B.offDiag) :
      excess p xy.1 xy.2 = ∑ k ∈ range K, level (p ^ (k + 1)) xy := by
    have hK : max ((xy.1 + xy.2).factorization p) ((Nat.dist xy.1 xy.2).factorization p) ≤ K :=
      le_sup (f := fun z => max ((z.1 + z.2).factorization p) ((Nat.dist z.1 z.2).factorization p)) hxy
    obtain ⟨hx, _, hne⟩ := mem_offDiag.mp hxy
    exact excess_eq_sum_levels hp (hb _ hx) hne ((le_max_left ..).trans hK) ((le_max_right ..).trans hK)
  have hpair : ∑ xy ∈ B.offDiag, excess p xy.1 xy.2 ≤ (B.card : ℝ) * L := calc
    _ = ∑ xy ∈ B.offDiag, ∑ k ∈ range K, level (p ^ (k + 1)) xy := sum_congr rfl hlev
    _ = ∑ k ∈ range K, ∑ xy ∈ B.offDiag, level (p ^ (k + 1)) xy := sum_comm
    _ ≤ ∑ k ∈ range K, ((active p L k B).card : ℝ) := by
      refine sum_le_sum fun k _ => ?_
      have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      exact (sum_level_le_active hp hb hbound k).trans (sum_level_le_card _ _)
    _ ≤ _ := sum_card_active_le p L K B
  have hnat : p ^ L ≤ 2 * H := Nat.pow_log_le_self p (by omega)
  have hpow : (p : ℝ) ^ L ≤ 2 * (H : ℝ) := by exact_mod_cast hnat
  have hlog := Real.le_log_of_pow_le (by exact_mod_cast hp.pos) hpow
  calc
    energy p B ≤ (B.card : ℝ) * L * Real.log p :=
      mul_le_mul_of_nonneg_right hpair (Real.log_nonneg (by exact_mod_cast hp.one_le))
    _ = (B.card : ℝ) * (L * Real.log p) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

end Erdos126Aux
