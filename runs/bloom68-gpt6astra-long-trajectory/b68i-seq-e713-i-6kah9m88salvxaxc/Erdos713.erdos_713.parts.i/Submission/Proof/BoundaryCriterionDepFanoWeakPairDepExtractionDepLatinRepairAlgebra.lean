import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairBasic

/-!
# Commutators and associativity from left permutations alone

These statements do not assume right translations are bijections, a right
identity, or any Latin completion.
-/
noncomputable section
namespace LatinRepair
open LatinRepairCore
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
variable {X : Type*} [Fintype X] [Nonempty X]

lemma ham_self_inv (g : Equiv.Perm X) : ham g g⁻¹ = ham (g * g) 1 := by
  have h := ham_mul_right g g⁻¹ g
  simpa using h.symm

lemma ham_cross_inv (u v : Equiv.Perm X) :
    ham (u * v⁻¹) (v * u⁻¹) = ham ((v⁻¹ * u) * (v⁻¹ * u)) 1 := by
  calc
    _ = ham ((u * v⁻¹) * u) ((v * u⁻¹) * u) := (ham_mul_right _ _ _).symm
    _ = ham (v⁻¹ * ((u * v⁻¹) * u)) (v⁻¹ * ((v * u⁻¹) * u)) :=
      (ham_mul_left _ _ _).symm
    _ = _ := by simp [mul_assoc]

/-- A dimension-free three-term commutator inequality in the permutation group. -/
lemma ham_commutator_le (u v : Equiv.Perm X) :
    ham (u * v) (v * u) ≤ ham (v * v) 1 +
      ham ((v⁻¹ * u) * (v⁻¹ * u)) 1 + ham (u * u) 1 := by
  have h₁ := ham_triangle (u * v) (u * v⁻¹) (v * u⁻¹)
  have h₂ := ham_triangle (u * v) (v * u⁻¹) (v * u)
  rw [ham_mul_left, ham_self_inv, ham_cross_inv] at h₁
  rw [ham_mul_left, ham_comm u⁻¹ u, ham_self_inv] at h₂
  linarith

/-- Noncommuting element-pair mass for the operation `x*y = T_x(y)`. -/
def commMass (T : X → Equiv.Perm X) : ℝ :=
  mass (fun p : X × X => T p.1 p.2 ≠ T p.2 p.1)

/-- Mean Hamming error for commuting left translations. -/
def commMean (T : X → Equiv.Perm X) : ℝ :=
  avg (fun x => avg (fun y => ham (T x * T y) (T y * T x)))

/-- Commutation errors can equally be averaged first over the evaluation point. -/
lemma commMean_eq_columnMean (T : X → Equiv.Perm X) :
    commMean T = avg (fun z => mass (fun p : X × X =>
      T p.1 (T p.2 z) ≠ T p.2 (T p.1 z))) := by
  unfold commMean ham
  simp only [Equiv.Perm.mul_apply]
  rw [← avg_prod (fun x y => mass (fun z => T x (T y z) ≠ T y (T x z)))]
  exact avg_mass_swap (fun (p : X × X) z => T p.1 (T p.2 z) ≠ T p.2 (T p.1 z))

lemma commMean_reindex (T : X → Equiv.Perm X) (α : Equiv.Perm X) :
    commMean (fun x => T (α x)) = commMean T := by
  unfold commMean
  have h (x : X) : avg (fun y => ham (T (α x) * T (α y)) (T (α y) * T (α x))) =
      avg (fun y => ham (T (α x) * T y) (T y * T (α x))) :=
    avg_perm α (fun y => ham (T (α x) * T y) (T y * T (α x)))
  simp_rw [h]
  exact avg_perm α (fun x => avg (fun y => ham (T x * T y) (T y * T x)))

/-- Label completion loses at most two column-hole masses in pairwise
commutativity. No injectivity of a filled column is used. -/
lemma commMass_relabel_le (ρ : X → Equiv.Perm X) (α : Equiv.Perm X)
    (z : X) (P : X → Prop) (hα : ∀ r, P r → α r = ρ r z) :
    commMass (fun x => ρ (α.symm x)) ≤
      mass (fun p : X × X => ρ p.1 (ρ p.2 z) ≠ ρ p.2 (ρ p.1 z)) +
        2 * mass (fun r => ¬ P r) := by
  have heq : commMass (fun x => ρ (α.symm x)) =
      mass (fun p : X × X => ρ p.1 (α p.2) ≠ ρ p.2 (α p.1)) := by
    have h := mass_perm (Equiv.prodCongr α α)
      (fun p : X × X => ρ (α.symm p.1) p.2 ≠ ρ (α.symm p.2) p.1)
    simpa only [commMass, Equiv.prodCongr_apply, Prod.map, Equiv.symm_apply_apply] using h.symm
  rw [heq]
  have hc : mass (fun p : X × X => ρ p.1 (α p.2) ≠ ρ p.2 (α p.1)) ≤
      mass (fun p : X × X =>
        (ρ p.1 (ρ p.2 z) ≠ ρ p.2 (ρ p.1 z)) ∨ ¬ P p.1 ∨ ¬ P p.2) := by
    apply mass_mono
    intro p hp
    by_contra! hn
    apply hp
    simpa only [hα p.1 hn.2.1, hα p.2 hn.2.2] using hn.1
  have hu := mass_or3_le
    (fun p : X × X => ρ p.1 (ρ p.2 z) ≠ ρ p.2 (ρ p.1 z))
    (fun p : X × X => ¬ P p.1) (fun p : X × X => ¬ P p.2)
  rw [mass_fst (fun r => ¬ P r), mass_snd (fun r => ¬ P r)] at hu
  linarith

/-- The three comparisons `(x*y)*z`, `z*(x*y)`, `x*(z*y)`, `x*(y*z)`.
Only the map `y ↦ T_x(y)` is reindexed as a permutation. -/
theorem mean_assoc_le (T : X → Equiv.Perm X) :
    avg (fun x => defect T (T x)) ≤ 2 * commMass T + commMean T := by
  let P : X × (X × X) → Prop := fun p =>
    T (T p.1 p.2.1) p.2.2 ≠ T p.2.2 (T p.1 p.2.1)
  let Q : X × (X × X) → Prop := fun p =>
    T p.2.2 (T p.1 p.2.1) ≠ T p.1 (T p.2.2 p.2.1)
  let R : X × (X × X) → Prop := fun p =>
    T p.2.2 p.2.1 ≠ T p.2.1 p.2.2
  have hp : mass P = commMass T := by
    dsimp [P]
    rw [mass_triple (fun x y z => T (T x y) z ≠ T z (T x y))]
    simp_rw [avg_perm (T _) (fun y => mass (fun z => T y z ≠ T z y))]
    rw [avg_const]
    exact (mass_prod _).symm
  have hq : mass Q = commMean T := by
    dsimp [Q]
    rw [mass_triple (fun x y z => T z (T x y) ≠ T x (T z y))]
    have h (x : X) : avg (fun y => mass (fun z => T z (T x y) ≠ T x (T z y))) =
        avg (fun z => ham (T x * T z) (T z * T x)) := by
      rw [avg_mass_swap (fun y z => T z (T x y) ≠ T x (T z y))]
      congr 1
      funext z
      exact ham_comm (T z * T x) (T x * T z)
    simp_rw [h]
    rfl
  have hr : mass R = commMass T := by
    dsimp [R]
    rw [mass_prod (fun (_ : X) (p : X × X) => T p.2 p.1 ≠ T p.1 p.2), avg_const]
    simp only [commMass, ne_comm]
  have hc : mass (fun p : X × (X × X) =>
      T p.1 (T p.2.1 p.2.2) ≠ T (T p.1 p.2.1) p.2.2) ≤
        mass (fun p => P p ∨ Q p ∨ R p) := by
    apply mass_mono
    intro p h
    by_contra! hn
    simp only [P, Q, R, not_ne_iff] at hn
    apply h
    exact (congrArg (T p.1) hn.2.2.symm).trans (hn.2.1.symm.trans hn.1.symm)
  rw [mean_defect_eq_assoc_mass]
  have hu := mass_or3_le P Q R
  rw [hp, hq, hr] at hu
  linarith

end LatinRepair
