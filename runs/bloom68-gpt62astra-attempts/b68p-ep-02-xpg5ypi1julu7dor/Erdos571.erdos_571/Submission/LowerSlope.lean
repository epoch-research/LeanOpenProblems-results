import Submission.Eliminant
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.ZMod.Basic

/-! Moment-curve blocks for the coefficients of the incidence graph. -/
namespace E571.Lower
open Finset
noncomputable section

/-- Projection onto the moment curve, with a fixed enumeration of the input coordinates. -/
def project {B R : Type} [Fintype B] [CommRing R] (h : ℕ) (x : B → R) : R :=
  ∑ i : Fin (Fintype.card B), x ((Fintype.equivFin B).symm i) * (h : R) ^ i.val

/-- At most `card B * e^2` slopes can identify two different inputs. -/
theorem separating_slope {B : Type} [Fintype B] {e H p : ℕ} [Fact p.Prime]
    (hH : Fintype.card B * e^2 ≤ H) (hp : H + 1 ≤ p)
    (x : Fin e → B → ZMod p) (hx : Function.Injective x) :
    ∃ h : Fin (H+1), Function.Injective (fun i ↦ project h.val (x i)) := by
  classical
  let d := Fintype.card B
  let v (i : Fin e) : Fin d → ZMod p := x i ∘ (Fintype.equivFin B).symm
  let P (u : Fin e × Fin e) := Polynomial.ofFn d (v u.1 - v u.2)
  let bad (u : Fin e × Fin e) := (P u).roots.toFinset
  have hd (u) : (bad u).card ≤ d := by
    apply (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
    simp only [P, Polynomial.ofFn_eq_sum_monomial]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_monomial_le _).trans i.isLt.le
  have hb : (univ.biUnion bad).card ≤ H := calc
    _ ≤ univ.card * d := card_biUnion_le_card_mul _ _ _ (fun i _ ↦ hd i)
    _ = Fintype.card B * e ^ 2 := by simp [d, pow_two, Nat.mul_comm]
    _ ≤ _ := hH
  let f : Fin (H+1) ↪ ZMod p := ⟨fun i ↦ (i.val : ZMod p), fun i j hij ↦ by
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hp),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hp)] using congrArg ZMod.val hij⟩
  have hlt : (univ.biUnion bad).card < (univ.map f).card := by simpa using Nat.lt_succ_of_le hb
  obtain ⟨_, hm, hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨h, _, rfl⟩ := mem_map.mp hm
  refine ⟨h, fun i j hij ↦ ?_⟩
  by_contra hne
  have hP : P (i,j) ≠ 0 := by
    intro hP
    have hv : v i - v j = 0 := Polynomial.injective_ofFn d (hP.trans (map_zero _).symm)
    apply hne (hx _)
    have hv' := sub_eq_zero.mp hv
    funext k
    simpa [v] using congrFun hv' (Fintype.equivFin B k)
  apply hn (mem_biUnion.mpr ⟨(i,j), mem_univ _, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr ?_)⟩)
  change (P (i,j)).eval (h.val : ZMod p) = 0
  simpa only [P, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Pi.sub_apply, sub_mul, sum_sub_distrib, v, Function.comp_apply,
    project] using (sub_eq_zero.mpr hij : project h.val (x i) - project h.val (x j) = 0)

/-- Index the coefficients by output coordinate, slope, then power. -/
abbrev Coef (a H e : ℕ) := Fin a × Fin (H+1) × Fin e

/-- Value of one of the `a` polynomials on one edge input. -/
def value {B R : Type} [Fintype B] [CommRing R] {a H e : ℕ}
    (c : Coef a H e → R) (x : B → R) (j : Fin a) : R :=
  ∑ h : Fin (H+1), ∑ l : Fin e, project h.val x ^ l.val * c (j,h,l)

end
end E571.Lower
