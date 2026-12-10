import Submission.E713.TorsionReflection

/-! # Two original rows turn the buffered reflection test into a torsion gap -/

namespace E713.Torsion
open Finset Round
noncomputable section

variable {K R : Type*} [AddCommGroup K]

/-- Two distinct row indices witness the pair and bound the *original* intersection
by the three specified labels. No comparison of edited rows is involved. -/
def BlockWitness (rows : R → Finset K) (c : K) (p : K × K) :=
  ∃ r s, r ≠ s ∧ ContainsPair (rows r) p ∧ ContainsPair (rows s) p ∧
    ∀ z ∈ rows r, z ∈ rows s → z = p.1 ∨ z = p.2 ∨ z = reflAt c p.1 p.2

private lemma torsion_of_advance {c u v : K}
    (h : advance u v = u ∨ advance u v = v ∨ advance u v = reflAt c u v) :
    (2 : ℕ) • (v-u) = 0 ∨ (3 : ℕ) • v = c := by
  rcases h with h | h | h
  · left; calc
      (2 : ℕ) • (v-u) = advance u v - u := by dsimp [advance]; abel
      _ = 0 := by rw [h, sub_self]
  · have hz : v-u = 0 := calc
      v-u = advance u v - v := by dsimp [advance]; abel
      _ = 0 := by rw [h, sub_self]
    simp [hz]
  · right; calc
      (3 : ℕ) • v = advance u v + u + v := by dsimp [advance]; abel
      _ = c := by rw [h]; dsimp [reflAt]; abel

private def shear : K × K ≃ K × K where
  toFun p := (p.2-p.1, p.2)
  invFun p := (p.2-p.1, p.2)
  left_inv p := by cases p; simp
  right_inv p := by cases p; simp

variable [Fintype K] [Fintype R]

/-- (B2). The failures on the left are in independent `(difference, endpoint)`
coordinates. Count each row separately on the right, even for identical row sets. -/
theorem product_bound (rows : R → Finset K) (c : K) :
    loss (fun d : K => (2 : ℕ) • d = 0) * loss (fun v : K => (3 : ℕ) • v = c) ≤
    loss (BlockWitness rows c) + 4 * ∑ r, defect (rows r) c := by
  classical
  let W := BlockWitness rows c
  let E (r : R) := Exits (rows r) advance
  let P (p : K × K) := (2 : ℕ) • (p.2-p.1) = 0 ∨ (3 : ℕ) • p.2 = c
  have cover : ∀ p, ¬ P p → ¬ W p ∨ ∃ r, E r p := by
    intro p hn
    by_contra! hc
    obtain ⟨⟨r,s,_,hr,hs,hcap⟩,h⟩ := hc
    apply hn; apply torsion_of_advance; apply hcap
    · exact of_not_not (fun he => h r ⟨hr,he⟩)
    · exact of_not_not (fun he => h s ⟨hs,he⟩)
  have costs : hits (fun p => ∃ r, E r p) ≤ 4 * ∑ r, defect (rows r) c := by
    apply (hits_exists_le E).trans; rw [mul_sum]
    exact sum_le_sum fun r _ => four_reflections (rows r) c
  have hp : loss P ≤ loss W + 4 * ∑ r, defect (rows r) c :=
    (hits_mono cover).trans ((hits_or_le _ _).trans (Nat.add_le_add_left costs _))
  have he : loss (fun p : K × K => P (shear p)) = loss P := loss_comp_equiv shear P
  rw [← he] at hp
  simp only [loss, P, shear, Equiv.coe_fn_mk, sub_sub_cancel, not_or] at hp
  rw [hits_rectangle (fun d : K => ¬ (2 : ℕ) • d = 0) (fun v : K => ¬ (3 : ℕ) • v = c)] at hp
  exact hp

private lemma exponent_of_majority (p : ℕ)
    (h : 2 * loss (fun x : K => p • x = 0) < Fintype.card K) : ∀ x : K, p • x = 0 :=
  let H := (nsmulAddMonoidHom (α := K) p).ker
  (AddSubgroup.eq_top_iff' H).mp (subgroup_top_of_majority H h)

/-- A strict quarter-square budget forces a *uniform* exponent, not a
per-element choice. In the ternary case the affine constant also vanishes. -/
theorem exponent_of_rows (rows : R → Finset K) (c : K)
    (h : 4 * (loss (BlockWitness rows c) + 4 * ∑ r, defect (rows r) c) < (Fintype.card K)^2) :
    (∀ x : K, (2 : ℕ) • x = 0) ∨ ((∀ x : K, (3 : ℕ) • x = 0) ∧ c = 0) := by
  classical
  have hp := (Nat.mul_le_mul_left 4 (product_bound rows c)).trans_lt h
  by_cases h₂ : 2 * loss (fun x : K => (2 : ℕ) • x = 0) < Fintype.card K
  · exact Or.inl (exponent_of_majority 2 h₂)
  have h₃ : 2 * loss (fun x : K => (3 : ℕ) • x = c) < Fintype.card K := by
    by_contra! hh
    have := Nat.mul_le_mul (le_of_not_gt h₂) hh
    nlinarith only [this, hp]
  obtain ⟨a,ha⟩ := exists_of_loss_lt (P := fun x : K => (3 : ℕ) • x = c) (by omega)
  have hc := loss_comp_equiv (Equiv.addRight a) (fun x : K => (3 : ℕ) • x = c)
  change loss (fun x : K => (3 : ℕ) • (x+a) = c) = _ at hc
  simp only [nsmul_add, ha, add_eq_right] at hc
  have he := exponent_of_majority 3 (hc ▸ h₃)
  exact Or.inr ⟨he,ha.symm.trans (he a)⟩

end
end E713.Torsion
