import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measurable solution of countably many equations in finitely many real unknowns
-/

namespace Erdos101.FiniteSolve

open Set

noncomputable section

variable {I Ω : Type*} {n : ℕ}

def Solves (A : Fin n → I → ℝ) (b : I → ℝ) (c : Fin n → ℝ) : Prop :=
  ∀ i, ∑ j, c j * A j i = b i

def Feasible (A : Fin n → I → ℝ) (b : I → ℝ) : Prop := ∃ c, Solves A b c

theorem solves_iff_sum_smul {A : Fin n → I → ℝ} {b : I → ℝ} {c : Fin n → ℝ} :
    Solves A b c ↔ ∑ j, c j • A j = b := by
  simp only [Solves, funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]



private def readRow : Option I → (I → ℝ) →ₗ[ℝ] ℝ
  | none => 0
  | some i => LinearMap.proj i

private theorem measurable_readRow [MeasurableSpace Ω] (r : Option I) {v : Ω → I → ℝ}
    (hv : ∀ i, Measurable fun x => v x i) : Measurable fun x => readRow r (v x) := by
  cases r with
  | none => exact measurable_const
  | some i => exact hv i

private def rows (I : Type*) [Countable I] : ℕ → Option I :=
  (exists_surjective_nat (Option I)).choose

variable [Countable I]

private def good (a : I → ℝ) (k : ℕ) : Prop :=
  readRow (rows I k) a ≠ 0 ∨ a = 0

private theorem exists_good (a : I → ℝ) : ∃ k, good a k := by
  classical
  by_cases ha : a = 0
  · exact ⟨0, Or.inr ha⟩
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    simpa only [ne_eq, funext_iff, Pi.zero_apply, not_forall] using ha
  have cover : Function.Surjective (rows I) := (exists_surjective_nat (Option I)).choose_spec
  obtain ⟨k, hk⟩ := cover (some i)
  refine ⟨k, Or.inl ?_⟩
  rw [hk]
  exact hi

private def dual (a : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ := by
  classical
  let e := readRow (rows I (Nat.find (exists_good a)))
  exact (e a)⁻¹ • e

private def elimCol (a : I → ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
  LinearMap.id - (dual a).smulRight a

private theorem elimCol_self (a : I → ℝ) : elimCol a a = 0 := by
  classical
  by_cases ha : a = 0
  · rw [ha, map_zero]
  have he := (Nat.find_spec (exists_good a)).resolve_right ha
  change a - ((readRow (rows I _) a)⁻¹ * readRow (rows I _) a) • a = 0
  rw [inv_mul_cancel₀ he, one_smul, sub_self]

variable [MeasurableSpace Ω]

private theorem measurable_dual {a v : Ω → I → ℝ}
    (ha : ∀ i, Measurable fun x => a x i) (hv : ∀ i, Measurable fun x => v x i) :
    Measurable fun x => dual (a x) (v x) := by
  classical
  apply Measurable.find (p := fun k x => good (a x) k)
    (f := fun k x => (readRow (rows I k) (a x))⁻¹ * readRow (rows I k) (v x))
    (h := fun x => exists_good (a x))
  · intro k
    exact (measurable_readRow _ ha).inv.mul (measurable_readRow _ hv)
  · intro k
    exact (measurableSet_eq_fun (measurable_readRow (rows I k) ha) measurable_const).compl.union
      (measurableSet_eq_fun (measurable_pi_iff.2 ha) measurable_const)

private theorem measurable_elimCol {a v : Ω → I → ℝ}
    (ha : ∀ i, Measurable fun x => a x i) (hv : ∀ i, Measurable fun x => v x i) (i : I) :
    Measurable fun x => elimCol (a x) (v x) i :=
  (hv i).sub ((measurable_dual ha hv).mul (ha i))


def solve : {n : ℕ} → (Fin n → I → ℝ) → (I → ℝ) → Fin n → ℝ
  | 0, _, _ => 0
  | n + 1, A, b =>
    let P := elimCol (A 0)
    let d := solve (fun j : Fin n => P (A j.succ)) (P b)
    Fin.cons (dual (A 0) (b - ∑ j, d j • A j.succ)) d

private theorem solve_sum {A : Fin n → I → ℝ} {b : I → ℝ}
    (hf : ∃ c : Fin n → ℝ, ∑ j, c j • A j = b) : ∑ j, solve A b j • A j = b := by
  induction n generalizing b with
  | zero =>
    obtain ⟨_, hc⟩ := hf
    simpa using hc
  | succ n ih =>
    obtain ⟨c, hc⟩ := hf
    let P := elimCol (A 0)
    let d := solve (fun j : Fin n => P (A j.succ)) (P b)
    have hd : ∑ j, d j • P (A j.succ) = P b := by
      apply ih (A := fun j : Fin n => P (A j.succ))
      refine ⟨Fin.tail c, ?_⟩
      simpa only [Fin.sum_univ_succ, map_add, map_sum, map_smul, P, elimCol_self, smul_zero,
        zero_add, Fin.tail] using congrArg P hc
    have hr : P (b - ∑ j, d j • A j.succ) = 0 := by
      simp only [map_sub, map_sum, map_smul, hd, sub_self]
    change (b - _) - dual (A 0) (b - _) • A 0 = 0 at hr
    rw [Fin.sum_univ_succ]
    simpa only [solve, Fin.cons_zero, Fin.cons_succ] using
      eq_sub_iff_add_eq.mp (sub_eq_zero.mp hr).symm

theorem solve_spec {A : Fin n → I → ℝ} {b : I → ℝ} (h : Feasible A b) :
    Solves A b (solve A b) := by
  obtain ⟨c, hc⟩ := h
  exact solves_iff_sum_smul.mpr (solve_sum ⟨c, solves_iff_sum_smul.mp hc⟩)

theorem feasible_iff_solve {A : Fin n → I → ℝ} {b : I → ℝ} :
    Feasible A b ↔ Solves A b (solve A b) := ⟨solve_spec, fun h => ⟨_, h⟩⟩

theorem measurable_solve {A : Ω → Fin n → I → ℝ} {b : Ω → I → ℝ}
    (hA : ∀ j i, Measurable fun x => A x j i) (hb : ∀ i, Measurable fun x => b x i) :
    Measurable fun x => solve (A x) (b x) := by
  induction n generalizing b with
  | zero => exact measurable_const
  | succ n ih =>
    let P x := elimCol (A x 0)
    let d x := solve (fun j : Fin n => P x (A x j.succ)) (P x (b x))
    have hd : Measurable d := ih
      (fun j i => measurable_elimCol (hA 0) (hA j.succ) i) (measurable_elimCol (hA 0) hb)
    have hr (i : I) : Measurable fun x => (b x - ∑ j, d x j • A x j.succ) i := by
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact (hb i).sub (Finset.measurable_fun_sum _ fun j _ =>
        (measurable_pi_iff.mp hd j).mul (hA j.succ i))
    apply measurable_pi_iff.mpr
    intro j
    induction j using Fin.cases with
    | zero => simpa only [solve, Fin.cons_zero] using measurable_dual (hA 0) hr
    | succ k => simpa only [solve, Fin.cons_succ] using measurable_pi_iff.mp hd k

theorem measurableSet_feasible {A : Ω → Fin n → I → ℝ} {b : Ω → I → ℝ}
    (hA : ∀ j i, Measurable fun x => A x j i) (hb : ∀ i, Measurable fun x => b x i) :
    MeasurableSet {x | Feasible (A x) (b x)} := by
  simp_rw [feasible_iff_solve, Solves, Set.ofPred_forall]
  exact .iInter fun i => measurableSet_eq_fun (Finset.measurable_fun_sum _ fun j _ =>
    (measurable_pi_iff.mp (measurable_solve hA hb) j).mul (hA j i)) (hb i)




end

end Erdos101.FiniteSolve
