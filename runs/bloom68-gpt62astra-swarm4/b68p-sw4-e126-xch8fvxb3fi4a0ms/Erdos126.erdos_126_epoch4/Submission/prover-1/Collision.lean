import FormalConjecturesUtil

/-! # A lower bound for the off-diagonal valuation remainder -/

namespace Erdos126

open Finset

/-- Indicator that a modulus divides a natural number. -/
private def collisionInd (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

private lemma collision_dvd_dist (a b d : ℕ) :
    d ∣ Nat.dist a b ↔ (b : ZMod d) = (a : ZMod d) := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.modEq_iff_dvd' h]

private lemma collision_dvd_sum (a b d : ℕ) :
    d ∣ a + b ↔ (b : ZMod d) = -(a : ZMod d) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_comm, eq_neg_iff_add_eq_zero]

/-- In the full square, opposite residues collide no more often than equal residues. -/
private lemma collision_full (B : Finset ℕ) (d : ℕ) [NeZero d] :
    (∑ e ∈ B ×ˢ B, collisionInd d (e.1 + e.2)) ≤
      ∑ e ∈ B ×ˢ B, collisionInd d (Nat.dist e.1 e.2) := by
  classical
  let f : ℕ → ZMod d := fun x => x
  let c : ZMod d → ℝ := fun r => ((B.filter fun x => f x = r).card : ℝ)
  have count (g : ZMod d → ZMod d) :
      (∑ e ∈ B ×ˢ B, if f e.2 = g (f e.1) then (1 : ℝ) else 0) =
        ∑ r, c r * c (g r) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_boole]
    change ∑ x ∈ B, c (g (f x)) = _
    rw [← Finset.sum_fiberwise' B f (fun r => c (g r))]
    simp [c, nsmul_eq_mul]
  have reindex : (∑ r : ZMod d, c (-r) * c (-r)) = ∑ r, c r * c r :=
    Equiv.sum_comp (Equiv.neg (ZMod d)) (fun r => c r * c r)
  have hs : (∑ r : ZMod d, 2 * (c r * c (-r))) ≤
      ∑ r, (c r * c r + c (-r) * c (-r)) := by
    apply Finset.sum_le_sum
    intro r _
    nlinarith [sq_nonneg (c r - c (-r))]
  rw [Finset.sum_add_distrib, reindex, ← Finset.mul_sum] at hs
  simp only [collisionInd, collision_dvd_sum, collision_dvd_dist]
  rw [count (fun r => -r), count (fun r => r)]
  linarith only [hs]

/-- Removing diagonal pairs from the comparison costs at most one per element. -/
private lemma collision_level (B : Finset ℕ) (d : ℕ) [NeZero d] :
    -(B.card : ℝ) ≤ ∑ e ∈ B.offDiag,
      (collisionInd d (Nat.dist e.1 e.2) - collisionInd d (e.1 + e.2)) := by
  classical
  let K (e : ℕ × ℕ) : ℝ := collisionInd d (Nat.dist e.1 e.2) - collisionInd d (e.1 + e.2)
  have hfull : 0 ≤ ∑ e ∈ B ×ˢ B, K e := by
    simpa only [K, Finset.sum_sub_distrib, sub_nonneg] using collision_full B d
  have hdiag : (∑ e ∈ B.diag, K e) ≤ B.card := by
    calc
      _ ≤ ∑ _e ∈ B.diag, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro e _
        dsimp [K, collisionInd]
        split <;> split <;> norm_num
      _ = B.card := by simp
  rw [← Finset.diag_union_offDiag B, Finset.sum_union (Finset.disjoint_diag_offDiag B)] at hfull
  change -(B.card : ℝ) ≤ ∑ e ∈ B.offDiag, K e
  linarith

/-- The valuation remainder at a fixed prime is bounded below by the accumulated
loss on the diagonal, with one possible loss per element and prime-power level. -/
theorem collision_remainder (B : Finset ℕ) {M q : ℕ} (hM : ∀ b ∈ B, b ≤ M) (hq : q.Prime) :
    -((B.card : ℝ) * Real.log (2 * M : ℕ)) ≤ ∑ e ∈ B.offDiag,
      (((Nat.dist e.1 e.2).factorization q : ℝ) - ((e.1 + e.2).factorization q : ℝ)) * Real.log q := by
  classical
  let L := Nat.log q (2 * M)
  let I := Finset.Ico 1 (L + 1)
  let K (k : ℕ) (e : ℕ × ℕ) :=
    collisionInd (q ^ k) (Nat.dist e.1 e.2) - collisionInd (q ^ k) (e.1 + e.2)
  have hval {n : ℕ} (hn : 0 < n) (hnM : n ≤ 2 * M) :
      (n.factorization q : ℝ) = ∑ k ∈ I, collisionInd (q ^ k) n := by
    have hcut : n < q ^ (L + 1) := hnM.trans_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
    simp only [I, collisionInd, Finset.sum_boole]
    exact_mod_cast Nat.factorization_eq_card_pow_dvd_of_lt hq hn hcut
  have hexpand (e : ℕ × ℕ) (he : e ∈ B.offDiag) :
      ((Nat.dist e.1 e.2).factorization q : ℝ) - ((e.1 + e.2).factorization q : ℝ) =
        ∑ k ∈ I, K k e := by
    rcases Finset.mem_offDiag.mp he with ⟨ha, hb, hab⟩
    have haM := hM _ ha
    have hbM := hM _ hb
    have hdM : Nat.dist e.1 e.2 ≤ 2 * M := by unfold Nat.dist; omega
    rw [hval (Nat.dist_pos_of_ne hab) hdM, hval (n := e.1 + e.2) (by omega) (by omega)]
    exact (Finset.sum_sub_distrib _ _).symm
  have total : (∑ _k ∈ I, -(B.card : ℝ)) ≤ ∑ k ∈ I, ∑ e ∈ B.offDiag, K k e := by
    apply Finset.sum_le_sum
    intro k _
    let _ : NeZero (q ^ k) := ⟨pow_ne_zero _ hq.ne_zero⟩
    exact collision_level B (q ^ k)
  have hlog : (L : ℝ) * Real.log q ≤ Real.log (2 * M : ℕ) := by
    by_cases hzero : 2 * M = 0
    · simp [L, hzero]
    · apply Real.le_log_of_pow_le (by exact_mod_cast hq.pos)
      exact_mod_cast Nat.pow_log_le_self q hzero
  have hI : I.card = L := by simp [I]
  calc
    _ ≤ -((B.card : ℝ) * ((L : ℝ) * Real.log q)) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ = (∑ _k ∈ I, -(B.card : ℝ)) * Real.log q := by
      rw [Finset.sum_const, hI, nsmul_eq_mul]; ring
    _ ≤ (∑ k ∈ I, ∑ e ∈ B.offDiag, K k e) * Real.log q :=
      mul_le_mul_of_nonneg_right total (Real.log_natCast_nonneg q)
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e he => by rw [hexpand e he]

end Erdos126
