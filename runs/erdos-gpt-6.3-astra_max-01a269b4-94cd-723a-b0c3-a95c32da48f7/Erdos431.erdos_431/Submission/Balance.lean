import Submission.PrimeWeights

/-!
# The critical size and balance inequalities for a decomposition

Fix a cutoff `Q`.  If there are at least `Q` elements in each sample,
and the sums exceed `Q`, both distributions must be close to half
systems in the weighted mean-square sense below, with cost controlled
by `log (X / Q²)` up to constants.
-/

namespace Erdos431

open Finset Real

noncomputable section

def imbalance (U : Finset ℕ) (p : ℕ) : ℝ := (2 * (#(residues U p) : ℝ) / p - 1)^2

private theorem defect_ineq {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b ≤ p) :
    (2 * a / p - 1)^2 + (2 * b / p - 1)^2 ≤
      ((a - b)^2 + (p - (a + b)) * (a + b)) / (a * b) := by
  have hp : 0 < p := by linarith
  calc
    _ ≤ (2 * a / p - 1)^2 * (p / a) + (2 * b / p - 1)^2 * (p / b) +
        4 * (p - (a + b)) / p := by
      refine le_add_of_le_of_nonneg (add_le_add ?_ ?_) (by have := sub_nonneg.mpr h; positivity)
      · exact le_mul_of_one_le_right (sq_nonneg _) ((one_le_div ha).mpr (by linarith))
      · exact le_mul_of_one_le_right (sq_nonneg _) ((one_le_div hb).mpr (by linarith))
    _ = _ := by field_simp; ring

theorem imbalance_le {U V : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hu : U.Nonempty) (hv : V.Nonempty) (h : ∀ u ∈ U, ∀ v ∈ V, ¬ p ∣ u + v) :
    imbalance U p + imbalance V p ≤ defect U V p :=
  defect_ineq (Nat.cast_pos.mpr (residues_pos hu p)) (Nat.cast_pos.mpr (residues_pos hv p))
    (by exact_mod_cast joint_residues hp h)

variable {X Q k : ℕ} {A B : Set ℕ}

/-- A quantitative near-equality condition in the larger sieve. -/
theorem Decomposition.balance (h : Decomposition A B k) (hX : 0 < X) (hq : 0 < Q)
    (U V : Finset ℕ) (hu : Q ≤ #U) (hv : Q ≤ #V)
    (hU : ∀ u ∈ U, u ∈ A ∧ u ≤ X) (hV : ∀ v ∈ V, v ∈ B ∧ v ≤ X)
    (hmin : ∀ u ∈ U, ∀ v ∈ V, k ≤ u + v ∧ Q < u + v) :
    4 * log Q + ∑ p ∈ Q.primesLE, log p / p * (imbalance U p + imbalance V p) ≤
      2 * log X + 12 + 2 * log 4 := by
  have hu' := card_pos.mp (hq.trans_le hu)
  have hv' := card_pos.mp (hq.trans_le hv)
  have hq' : 0 < (Q : ℝ) := Nat.cast_pos.mpr hq
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hdiag : log 4 * Q * (1 / #U + 1 / #V) ≤ 2 * log 4 := by
    calc
      _ ≤ log 4 * Q * (1 / Q + 1 / Q) :=
        mul_le_mul_of_nonneg_left (add_le_add (one_div_le_one_div_of_le hq' (by exact_mod_cast hu))
          (one_div_le_one_div_of_le hq' (by exact_mod_cast hv))) (by positivity)
      _ = _ := by field_simp; ring
  have hle : ∑ p ∈ Q.primesLE, log p / p * (imbalance U p + imbalance V p) ≤
      ∑ p ∈ Q.primesLE, log p / p * defect U V p := by
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hpQ, hp⟩ := Nat.mem_primesLE.mp hp
    have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hp.one_le)
    refine mul_le_mul_of_nonneg_left (imbalance_le hp hu' hv' ?_) (by positivity)
    exact fun u huu v hvv ↦ h.avoid (hU u huu).1 (hV v hvv).1 hp.one_lt (hmin u huu v hvv).1
      (hpQ.trans_lt (hmin u huu v hvv).2)
  have hj := joint_sieve hX U V hu' hv' (fun u h ↦ (hU u h).2) (fun v h ↦ (hV v h).2) Q
  simp only [mul_add (log _ / _) 4, sum_add_distrib, ← sum_mul] at hj
  linarith only [hj, hdiag, hle, prime_weight_lower hq]

theorem Decomposition.size (h : Decomposition A B k) (hX : 0 < X) (hq : 0 < Q)
    (U V : Finset ℕ) (hu : Q ≤ #U) (hv : Q ≤ #V)
    (hU : ∀ u ∈ U, u ∈ A ∧ u ≤ X) (hV : ∀ v ∈ V, v ∈ B ∧ v ≤ X)
    (hmin : ∀ u ∈ U, ∀ v ∈ V, k ≤ u + v ∧ Q < u + v) :
    (Q : ℝ) ≤ 2 * exp 3 * √X := by
  have he : 0 ≤ ∑ p ∈ Q.primesLE, log p / p * (imbalance U p + imbalance V p) := by
    refine sum_nonneg fun p hp ↦ ?_
    have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    unfold imbalance
    positivity
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_sqrt (by positivity)]
  have he' : log 4 = log 2 + log 2 := by norm_num [← log_mul]
  linarith only [he, he', h.balance hX hq U V hu hv hU hV hmin]

/-- One of the two counting functions is at most of square-root size. -/
theorem Decomposition.min_size (h : Decomposition A B k) (hX : 0 < X) :
    min (#(sectionLe A X) : ℝ) (#(sectionLe B X) : ℝ) ≤ 6 * exp 3 * √X + 3 * k + 2 := by
  let m := min #(sectionLe A X) #(sectionLe B X)
  let q := m / 3
  rw [← Nat.cast_min]
  change (m : ℝ) ≤ _
  have hb : (m : ℝ) ≤ 3 * (q : ℝ) + 2 := by exact_mod_cast (show m ≤ 3 * q + 2 by unfold q; omega)
  by_cases hq : k + 1 ≤ q
  · let V := sectionLe B X \ range (q+1)
    have h1 : q ≤ #(sectionLe A X) := (Nat.div_le_self m 3).trans (min_le_left _ _)
    have h2 : q ≤ #V := by
      refine le_trans ?_ (le_card_sdiff (range (q+1)) (sectionLe B X))
      rw [card_range]
      have hm : m ≤ #(sectionLe B X) := min_le_right _ _
      unfold q at *
      omega
    have hs := h.size hX (by omega : 0 < q) _ V h1 h2
      (fun _ hu ↦ (mem_sectionLe.mp hu).symm)
      (fun _ hv ↦ (mem_sectionLe.mp (mem_sdiff.mp hv).1).symm)
      (fun _ _ _ hv ↦ by have := mt mem_range.mpr (mem_sdiff.mp hv).2; omega)
    linarith only [hs, hb, Nat.cast_nonneg (α := ℝ) k]
  · have hq' : (q : ℝ) ≤ k := by exact_mod_cast (show q ≤ k by omega)
    linarith only [hb, hq', show 0 ≤ exp 3 * √X by positivity]

end
end Erdos431
