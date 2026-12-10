import Submission.Round.SwitchMetric
import Mathlib.Logic.Equiv.Fintype

/-!
# Normalization of a switch table

All costs count exceptions, with no divisions. A single row normalization makes
most rows approximate involutions. Averaging the resulting commutators together
with the holes gives one column usable for both tests.
-/

namespace Detour713.SwitchStability

open Finset PermRound
open scoped Classical
noncomputable section

variable {m : ℕ}

/-- A unit charge for an exceptional event. -/
def charge (P : Prop) : ℕ := if P then 1 else 0

theorem sum_charge {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    ∑ x ∈ s, charge (P x) = (s.filter P).card := by
  rw [card_filter]; apply sum_congr rfl; intro x _
  by_cases hx : P x <;> simp [charge, hx]

theorem pd_sum (p q : Perms m) : pd p q = ∑ x, charge (p x ≠ q x) := by
  exact (sum_charge univ (fun x ↦ p x ≠ q x)).symm

def holeAt (T : SwitchTable m) (i x : Fin m) := charge ((i,x) ∉ T.occupied)
def rowHoles (T : SwitchTable m) (i : Fin m) := ∑ x, holeAt T i x
def colHoles (T : SwitchTable m) (x : Fin m) := ∑ i, holeAt T i x

theorem sum_rowHoles (T : SwitchTable m) : ∑ i, rowHoles T i = T.holes := by
  have he : (univ.filter fun p ↦ p ∉ T.occupied) = T.occupiedᶜ := by ext; simp
  calc
    _ = ∑ p : Fin m × Fin m, charge (p ∉ T.occupied) := (Fintype.sum_prod_type _).symm
    _ = (univ.filter fun p ↦ p ∉ T.occupied).card := sum_charge ..
    _ = T.holes := by rw [he, card_compl]; simp [SwitchTable.holes, pow_two]

theorem sum_colHoles (T : SwitchTable m) : ∑ x, colHoles T x = T.holes := by
  exact sum_comm.trans (sum_rowHoles T)

/-- Row `i` in the labeling in which row `a` is the identity. -/
def normRow (T : SwitchTable m) (a i : Fin m) : Perms m := (T.row a)⁻¹ * T.row i

def squareErr (p : Perms m) := pd (p*p) 1

theorem squareErr_pd (p : Perms m) : squareErr p = pd p p⁻¹ := by
  simpa only [squareErr, inv_mul_cancel] using pd_mul_right p p⁻¹ p

private theorem pair_square (T : SwitchTable m) (i j : Fin m) :
    squareErr (normRow T j i) = ∑ x, charge (T.row j x ≠ T.row i (T.mate i j x)) := by
  let p := normRow T j i
  calc
    squareErr p = pd (T.row j * (p*p)) (T.row j * 1) := (pd_mul_left _ _ _).symm
    _ = pd (T.row i * p) (T.row j) := by simp [← mul_assoc, p, normRow]
    _ = _ := by
      rw [pd_comm, pd_sum]; rfl

/-- Switch failures are precisely the total square cost of pair quotients. -/
theorem sum_pair_square (T : SwitchTable m) :
    ∑ i, ∑ j, squareErr (normRow T j i) = T.error := by
  simp only [pair_square, SwitchTable.error, SwitchTable.errors, ← sum_charge, Fintype.sum_prod_type]

/-- Finite averaging, also for total cost less than the number of samples. -/
theorem exists_small (hm : 0 < m) (f : Fin m → ℕ) : ∃ x, m * f x ≤ ∑ y, f y := by
  obtain ⟨x, _, hx⟩ := exists_min_image univ f ⟨⟨0,hm⟩, mem_univ _⟩
  exact ⟨x, by simpa using sum_le_sum hx⟩

theorem exists_base (T : SwitchTable m) (hm : 0 < m) :
    ∃ a, m * (∑ i, squareErr (normRow T a i)) ≤ T.error := by
  obtain ⟨a, ha⟩ := exists_small hm (fun j ↦ ∑ i, squareErr (normRow T j i))
  exact ⟨a, ha.trans_eq (sum_comm.trans (sum_pair_square T))⟩

/-- Pointwise failure to commute. -/
def clash (σ : Fin m → Perms m) (i j x : Fin m) := charge (σ i (σ j x) ≠ σ j (σ i x))
def commColumn (σ : Fin m → Perms m) (x : Fin m) := ∑ i, ∑ j, clash σ i j x
def commTotal (σ : Fin m → Perms m) := ∑ i, ∑ j, pd (σ i * σ j) (σ j * σ i)

theorem sum_commColumn (σ : Fin m → Perms m) : ∑ x, commColumn σ x = commTotal σ := by
  unfold commColumn commTotal
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [sum_comm]
  simp only [pd_sum, clash, Equiv.Perm.mul_apply]

private theorem comm_bound (p q : Perms m) :
    pd (p*q) (q*p) ≤ squareErr p + squareErr (q⁻¹*p) + squareErr q := by
  have h₁ := pd_triangle (p*q) (p⁻¹*q) (q*p)
  have h₂ := pd_triangle (p⁻¹*q) (q⁻¹*p) (q*p)
  have hmid : pd (p⁻¹*q) (q⁻¹*p) = squareErr (q⁻¹*p) := by
    rw [pd_comm, squareErr_pd]; simp
  rw [pd_mul_right] at h₁
  rw [hmid, pd_mul_right, pd_comm q⁻¹ q] at h₂
  rw [squareErr_pd p, squareErr_pd q]; omega

theorem commTotal_le (T : SwitchTable m) {a : Fin m}
    (ha : m * (∑ i, squareErr (normRow T a i)) ≤ T.error) :
    commTotal (normRow T a) ≤ 3*T.error := by
  let σ := normRow T a
  have hp (i j : Fin m) : (σ j)⁻¹ * σ i = normRow T j i := by simp [σ, normRow, mul_assoc]
  calc
    _ ≤ ∑ i, ∑ j, (squareErr (σ i) + squareErr (normRow T j i) + squareErr (σ j)) := by
      apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
      simpa only [hp] using comm_bound (σ i) (σ j)
    _ = m*(∑ i, squareErr (σ i)) + T.error + m*(∑ j, squareErr (σ j)) := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
                 ← mul_sum, sum_pair_square]
    _ ≤ _ := by dsimp [σ]; omega

/-- Cost of the chosen column: one failed pair or `m` times one missing mark. -/
theorem exists_column (T : SwitchTable m) (hm : 0 < m) (σ : Fin m → Perms m) :
    ∃ t, m * (commColumn σ t + m * colHoles T t) ≤ commTotal σ + m*T.holes := by
  obtain ⟨t, ht⟩ := exists_small hm (fun x ↦ commColumn σ x + m * colHoles T x)
  exact ⟨t, by simpa only [sum_add_distrib, ← mul_sum, sum_commColumn, sum_colHoles] using ht⟩

theorem normRow_column_inj (T : SwitchTable m) (a : Fin m) {i j x : Fin m}
    (hi : (i,x) ∈ T.occupied) (hj : (j,x) ∈ T.occupied)
    (he : normRow T a i x = normRow T a j x) : i = j :=
  T.column_inj hi hj (((T.row a)⁻¹).injective he)

/-- A permutation of row indices onto columns agreeing with the evaluation
map on *every* marked cell of column `t`. -/
theorem exists_chart (T : SwitchTable m) (a t : Fin m) :
    ∃ g : Perms m, ∀ i, (i,t) ∈ T.occupied → g i = normRow T a i t := by
  let D := {i : Fin m // (i,t) ∈ T.occupied}
  have hinj : Function.Injective (fun i : D ↦ normRow T a i.val t) :=
    fun i j he ↦ Subtype.ext (normRow_column_inj T a i.property j.property he)
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_extending_pair (fun i : D ↦ i.val) _ Subtype.val_injective hinj
  exact ⟨g, fun i hi ↦ hg ⟨i,hi⟩⟩

end
end Detour713.SwitchStability
