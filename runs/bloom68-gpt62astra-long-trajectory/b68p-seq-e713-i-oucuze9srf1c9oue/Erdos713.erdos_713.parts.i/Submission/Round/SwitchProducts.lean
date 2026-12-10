import Submission.Round.SwitchNormalize

/-!
# Approximate products of normalized rows

Use the *completed* column `g` on both sides of the index definition:
`g (idx i j) = σ i (g j)`. Thus `idx i` is actually a permutation, even
on the holes. We test Hamming distance exactly on `g h`, replacing it by
`σ h t` only in the pointwise commutation chain.
-/

namespace Detour713.SwitchStability

open Finset PermRound
open scoped Classical
noncomputable section

variable {m : ℕ}

def productIndex (σ : Fin m → Perms m) (g : Perms m) (i : Fin m) : Perms m :=
  g⁻¹ * σ i * g

theorem chart_productIndex (σ : Fin m → Perms m) (g : Perms m) (i j : Fin m) :
    g (productIndex σ g i j) = σ i (g j) := by
  simp [productIndex, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv]

def productRow (σ idx : Fin m → Perms m) (i : Fin m) :=
  ∑ j, pd (σ i * σ j) (σ (idx i j))

private theorem charge_le_one (P : Prop) : charge P ≤ 1 := by
  by_cases h : P <;> simp [charge, h]

private theorem charge_zero (P : Prop) : charge P = 0 ↔ ¬P := by
  by_cases h : P <;> simp [charge, h]

/-- A failed product test needs a hole at `h`, `j` or the output index,
or one of the three specified failed commutations. -/
private theorem test_le (T : SwitchTable m) (σ : Fin m → Perms m) (g : Perms m) (t : Fin m)
    (hg : ∀ i, (i,t) ∈ T.occupied → g i = σ i t) (i j h : Fin m) :
    let k := productIndex σ g i j
    charge ((σ i * σ j) (g h) ≠ σ k (g h)) ≤
      holeAt T h t + clash σ j h t + holeAt T j t + clash σ i h (g j) +
        holeAt T k t + clash σ k h t := by
  intro k
  by_contra! hlt
  have hu := charge_le_one ((σ i * σ j) (g h) ≠ σ k (g h))
  have clean : holeAt T h t = 0 ∧ clash σ j h t = 0 ∧ holeAt T j t = 0 ∧
      clash σ i h (g j) = 0 ∧ holeAt T k t = 0 ∧ clash σ k h t = 0 := by omega
  simp only [holeAt, clash, charge_zero, not_not] at clean
  obtain ⟨hh, hjh, hj, hih, hk, hkh⟩ := clean
  have eqv : (σ i * σ j) (g h) = σ k (g h) := calc
    _ = σ i (σ j (σ h t)) := by rw [hg h hh]; rfl
    _ = σ i (σ h (g j)) := by rw [hjh, hg j hj]
    _ = σ h (σ i (g j)) := hih
    _ = σ h (g k) := congrArg (σ h) (chart_productIndex σ g i j).symm
    _ = σ k (g h) := by rw [hg k hk, ← hkh, hg h hh]
  simp [eqv, charge] at hlt

/-- Finite version of the commutation-chain estimate. Reindexing on `g`
counts every test column once, and reindexing on `idx i` counts every output
row once for each fixed left factor. -/
theorem chart_products_le (T : SwitchTable m) (σ : Fin m → Perms m) (g : Perms m) (t : Fin m)
    (hg : ∀ i, (i,t) ∈ T.occupied → g i = σ i t) :
    ∑ i, productRow σ (productIndex σ g) i ≤
      commTotal σ + 3*(m*(commColumn σ t + m*colHoles T t)) := by
  let idx := productIndex σ g
  have holes_out (i : Fin m) : ∑ j, holeAt T (idx i j) t = colHoles T t :=
    Equiv.sum_comp (idx i) (fun k ↦ holeAt T k t)
  have comm_out (i : Fin m) : ∑ j, ∑ h, clash σ (idx i j) h t = commColumn σ t :=
    Equiv.sum_comp (idx i) (fun k ↦ ∑ h, clash σ k h t)
  have comm_mid (i : Fin m) : ∑ j, ∑ h, clash σ i h (g j) = ∑ h, pd (σ i * σ h) (σ h * σ i) := by
    rw [sum_comm]; apply sum_congr rfl; intro h _
    rw [pd_sum]; exact Equiv.sum_comp g (fun x ↦ clash σ i h x)
  calc
    _ = ∑ i, ∑ j, ∑ h, charge ((σ i * σ j) (g h) ≠ σ (idx i j) (g h)) := by
      apply sum_congr rfl; intro i _; unfold productRow; apply sum_congr rfl; intro j _
      rw [pd_sum]; exact (Equiv.sum_comp g (fun x ↦ charge ((σ i * σ j) x ≠ σ (idx i j) x))).symm
    _ ≤ ∑ i, ∑ j, ∑ h, (holeAt T h t + clash σ j h t + holeAt T j t + clash σ i h (g j) +
                         holeAt T (idx i j) t + clash σ (idx i j) h t) := by
      apply sum_le_sum; intro i _; apply sum_le_sum; intro j _; apply sum_le_sum; intro h _
      exact test_le T σ g t hg i j h
    _ = m*(m*colHoles T t) + m*commColumn σ t + m*(m*colHoles T t) +
          commTotal σ + m*(m*colHoles T t) + m*commColumn σ t := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
                 ← mul_sum, holes_out, comm_out, comm_mid]
      rfl
    _ ≤ _ := by rw [Nat.mul_add]; omega

/-- One base row and one product chart satisfying both of the aggregate
estimates needed before discarding any rows. -/
theorem exists_products (T : SwitchTable m) (hm : 0 < m) :
    ∃ (a : Fin m) (g : Perms m), let σ := normRow T a
      m*(∑ i, squareErr (σ i)) ≤ T.error ∧
        (∑ i, productRow σ (productIndex σ g) i) ≤ 12*(T.error + m*T.holes) := by
  obtain ⟨a, ha⟩ := exists_base T hm
  let σ := normRow T a
  have hc : commTotal σ ≤ 3*T.error := commTotal_le T ha
  obtain ⟨t, ht⟩ := exists_column T hm σ
  obtain ⟨g, hg⟩ := exists_chart T a t
  exact ⟨a,g,ha,(chart_products_le T σ g t hg).trans (by omega)⟩

end
end Detour713.SwitchStability
