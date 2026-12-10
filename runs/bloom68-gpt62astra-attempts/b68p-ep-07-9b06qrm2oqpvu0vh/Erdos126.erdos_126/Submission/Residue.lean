import FormalConjecturesUtil

/-!
# Energy of a finite set at a residue level

Grouping pairs by residue expresses twice the energy as a sum of squares.
-/

namespace Erdos126

open Finset

noncomputable def levelEnergy (B : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ a ∈ B, ∑ b ∈ B,
    ((if a % m = b % m then (1 : ℝ) else 0) - (if m ∣ a + b then (1 : ℝ) else 0))

private theorem dvd_add_iff_cast_eq_neg (m a b : ℕ) :
    m ∣ a + b ↔ (b : ZMod m) = -(a : ZMod m) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_comm, eq_neg_iff_add_eq_zero]

theorem levelEnergy_nonneg (B : Finset ℕ) (m : ℕ) (hm : 0 < m) : 0 ≤ levelEnergy B m := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let c (r : ZMod m) : ℝ := ∑ b ∈ B, if (b : ZMod m) = r then 1 else 0
  have groupBy (f : ZMod m → ℝ) :
      (∑ a ∈ B, f (a : ZMod m)) = ∑ r : ZMod m, c r * f r := by
    simp only [c, sum_mul]
    rw [sum_comm (s := univ) (t := B)]
    exact sum_congr rfl fun a _ ↦ by simp [ite_mul]
  let F (r : ZMod m) := c r * (c r - c (-r))
  have hform : levelEnergy B m = ∑ r : ZMod m, F r := calc
    _ = ∑ a ∈ B, (c a - c (-(a : ZMod m))) := by
      unfold levelEnergy
      refine sum_congr rfl fun a _ ↦ ?_
      have heq (b : ℕ) : a % m = b % m ↔ (b : ZMod m) = a :=
        (ZMod.natCast_eq_natCast_iff' a b m).symm.trans eq_comm
      simp only [c, heq, dvd_add_iff_cast_eq_neg, sum_sub_distrib]
    _ = _ := groupBy fun r ↦ c r - c (-r)
  have hneg : (∑ r : ZMod m, F (-r)) = ∑ r : ZMod m, F r :=
    Equiv.sum_comp (Equiv.neg (ZMod m)) F
  have htwice : levelEnergy B m + levelEnergy B m = ∑ r : ZMod m, (c r - c (-r)) ^ 2 := calc
    _ = (∑ r : ZMod m, F r) + ∑ r : ZMod m, F (-r) := by rw [hform, hneg]
    _ = _ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun r _ ↦ ?_
      simp only [F, neg_neg]
      ring
  have hsq : 0 ≤ ∑ r : ZMod m, (c r - c (-r)) ^ 2 := sum_nonneg fun r _ ↦ sq_nonneg _
  linarith only [htwice, hsq]

theorem levelEnergy_ball (B : Finset ℕ) (m x : ℕ) (hm : 0 < m)
    (hB : ∀ b ∈ B, m ∣ x + b) (hx : ¬m ∣ 2*x) : levelEnergy B m = (B.card : ℝ)^2 := by
  -- The pairwise calculation does not require finiteness of ZMod m.
  clear hm
  have hc (b : ℕ) (hb : b ∈ B) : (b : ZMod m) = -(x : ZMod m) :=
    (dvd_add_iff_cast_eq_neg m x b).mp (hB b hb)
  have hnx : (x : ZMod m) ≠ -(x : ZMod m) := by
    intro h
    apply hx
    rw [two_mul]
    exact (dvd_add_iff_cast_eq_neg m x x).mpr h
  calc
    levelEnergy B m = ∑ _a ∈ B, ∑ _b ∈ B, (1 : ℝ) := by
      unfold levelEnergy
      refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
      have heq : a % m = b % m :=
        (ZMod.natCast_eq_natCast_iff' a b m).mp ((hc a ha).trans (hc b hb).symm)
      have hnd : ¬ m ∣ a + b := by
        intro h
        have h' := (dvd_add_iff_cast_eq_neg m a b).mp h
        rw [hc a ha, hc b hb, neg_neg] at h'
        exact hnx h'.symm
      simp [heq, hnd]
    _ = _ := by simp [pow_two, nsmul_eq_mul]

end Erdos126
