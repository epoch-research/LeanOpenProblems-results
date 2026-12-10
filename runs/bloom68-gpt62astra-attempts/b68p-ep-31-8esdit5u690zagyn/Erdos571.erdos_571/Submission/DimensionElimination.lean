import Submission.DimensionInterpolation

/-!
# Eliminating pivot coefficients

The pivot set is chosen *over the coordinate field*, before adjoining any
coefficients. Its dual basis gives explicit linear combinations which recover
all the discarded coefficients in any intermediate field containing the
coordinate field and the non-pivot coefficients.
-/

namespace Erdos571.Work.Dimension

open Finset

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {I : Type*} [Fintype I] {a m M : ℕ}

/-- Expansion of a linear functional in the standard coordinate functionals. -/
private theorem coord_expansion {L : Type*} [Field L] (f : (Fin M → L) →ₗ[L] L) (u : Fin M → L) :
    (∑ r, u r * f (Pi.basisFun L (Fin M) r)) = f u := by
  have h := congrArg f ((Pi.basisFun L (Fin M)).sum_repr u)
  simpa only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] using h

/-- `P` consists of exactly `M` monomials. For *every* output polynomial all
its coefficients at `P` are determined over `F` by the other coefficients. -/
theorem eliminate_pivots (F : IntermediateField k K)
    (c : Fin a × (I → Fin m) → K) (x : Fin M → I → K) (y : Fin M → Fin a → K)
    (hm : M ≤ m) (hd : Function.Injective x)
    (hx : ∀ r j, x r j ∈ F) (hy : ∀ r i, y r i ∈ F)
    (heval : ∀ r i, y r i = Ev c i (x r)) :
    ∃ P : Set (I → Fin m), Nat.card P = M ∧
      ∀ S : IntermediateField k K, F ≤ S → (∀ i h, h ∉ P → c (i, h) ∈ S) →
        ∀ i h, c (i, h) ∈ S := by
  classical
  let xf (r : Fin M) (j : I) : F := ⟨x r j, hx r j⟩
  have hdf : Function.Injective xf := by
    intro r q he
    exact hd (funext fun j => congrArg Subtype.val (congrFun he j))
  obtain ⟨P, b, hb⟩ := exists_column_basis xf hm hdf
  have hc : Nat.card P = M := by
    rw [Nat.card_eq_fintype_card, ← Module.finrank_eq_card_basis b]
    simp
  refine ⟨P, hc, ?_⟩
  intro S hFS hnon i h
  by_cases hh : h ∈ P
  swap
  · exact hnon i h hh
  let p : P := ⟨h, hh⟩
  let w (r : Fin M) : F := b.coord p (Pi.basisFun F (Fin M) r)
  let d (l : I → Fin m) : F := ∑ r, column xf l r * w r
  have hcol (l : I → Fin m) (r : Fin M) : ((column xf l r : F) : K) = column x l r := by
    simp [column, xf]
  have hdval (l : I → Fin m) : (d l : K) = ∑ r, column x l r * (w r : K) := by
    simp [d, hcol]
  have hdq (q : P) : d q = if q = p then 1 else 0 := by
    calc
      d q = b.coord p (column xf q.val) := coord_expansion (b.coord p) _
      _ = _ := by rw [← hb q]; simp [Module.Basis.coord_apply, Finsupp.single_apply]
  have hid : (∑ r, y r i * (w r : K)) = ∑ l : I → Fin m, c (i, l) * (d l : K) := by
    simp_rw [heval, Ev, sum_mul, hdval, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro r _
    exact mul_assoc _ _ _
  have hpiv : (∑ q : P, c (i, q.val) * (d q.val : K)) = c (i, h) := by
    simp [hdq, apply_ite]
    rfl
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ P) (fun l => c (i, l) * (d l : K)),
    hpiv] at hid
  rw [eq_sub_of_add_eq hid.symm]
  exact S.sub_mem (S.sum_mem fun r _ => S.mul_mem (hFS (hy r i)) (hFS (w r).property))
    (S.sum_mem fun l _ => S.mul_mem (hnon i l.val l.property) (hFS (d l.val).property))

end Erdos571.Work.Dimension
