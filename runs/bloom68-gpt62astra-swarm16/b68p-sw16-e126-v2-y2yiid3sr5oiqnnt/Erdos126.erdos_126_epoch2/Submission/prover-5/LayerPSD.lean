import Submission.PolyBase

/-! Positivity of the energy at each congruence layer. -/

noncomputable section
namespace Erdos126.Poly

/-- At a fixed modulus, the difference of the coincidence counts is nonnegative:
it is half the sum of the squares of the differences between opposite class sizes. -/
lemma layer_nonneg (m : ℕ) (hm : 0 < m) (B : Finset ℕ) :
    0 ≤ ∑ x ∈ B, ∑ y ∈ B, lev m x y := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let n (r : ZMod m) : ℝ := ∑ y ∈ B, if (y : ZMod m) = r then (1 : ℝ) else 0
  have hinner (x : ℕ) : ∑ y ∈ B, lev m x y = n x - n (-(x : ZMod m)) := by
    dsimp only [n]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _hy
    have heq : Nat.ModEq m x y ↔ (y : ZMod m) = x :=
      (ZMod.natCast_eq_natCast_iff x y m).symm.trans eq_comm
    have hopp : m ∣ x+y ↔ (y : ZMod m) = -x := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_comm, eq_neg_iff_add_eq_zero]
    simp only [lev, heq, hopp]
  let f (r : ZMod m) : ℝ := n r - n (-r)
  have houter : ∑ x ∈ B, f (x : ZMod m) = ∑ r, n r * f r := by
    simp_rw [n, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  have hsq : ∑ r : ZMod m, (n (-r))^2 = ∑ r : ZMod m, (n r)^2 :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  have hmono : ∑ r : ZMod m, ((n r)^2 - (n (-r))^2) ≤ ∑ r, 2 * (n r * f r) := by
    apply Finset.sum_le_sum
    intro r _
    dsimp only [f]
    nlinarith [sq_nonneg (n r - n (-r))]
  rw [Finset.sum_sub_distrib, hsq, sub_self, ← Finset.mul_sum] at hmono
  simp_rw [hinner]
  change 0 ≤ ∑ x ∈ B, f x
  rw [houter]
  linarith

/-- Expand the energy as a nonnegative linear combination of layer energies. -/
lemma energy_layers (B : Finset ℕ) (p M : ℕ) : energy B p M =
    (∑ i ∈ Finset.range (cut p M), ∑ x ∈ B, ∑ y ∈ B, lev (p^(i+1)) x y) * Real.log p := by
  simp_rw [energy, ker, ← Finset.sum_mul]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]

lemma energy_nonneg (B : Finset ℕ) (p M : ℕ) (hp : p.Prime) : 0 ≤ energy B p M := by
  rw [energy_layers]
  apply mul_nonneg
  · exact Finset.sum_nonneg fun i _ => layer_nonneg _ (pow_pos hp.pos _) B
  · exact Real.log_natCast_nonneg p

end Erdos126.Poly
