import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators

/-! # Fixed real-coefficient slots for bounded-degree matrix entries

Pad the coefficients by zero on the box `[0,d]^δ`. Thus the evaluation formula has a
shape fixed entirely by the degree bound and the arity, not by the actual polynomial's
support. The reader can use the slot values as ordinary field parameters.
-/
noncomputable section
namespace Erdos1083.SingularPolySlots5
open MvPolynomial

/-- The exponent tuples in a padded coefficient array. -/
abbrev Slot (δ : Type*) (d : ℕ) := δ → Fin (d+1)

open Classical in
theorem card_slot (δ : Type*) [Fintype δ] (d : ℕ) : Fintype.card (Slot δ d) = (d+1)^Fintype.card δ := by
  simp [Slot]

variable {δ R : Type*} [Fintype δ] [CommSemiring R] {d : ℕ}

/-- A slot decoded as a monomial multidegree. -/
def exponent : Slot δ d ↪ (δ →₀ ℕ) where
  toFun s := Finsupp.equivFunOnFinite.symm (fun i ↦ (s i).val)
  inj' _ _ h := funext fun i ↦ Fin.ext (congrArg (fun e : δ →₀ ℕ ↦ e i) h)

/-- The table of scalar coefficients; its index type is independent of `q`. -/
def coeffSlots (d : ℕ) (q : MvPolynomial δ R) (s : Slot δ d) : R := q.coeff (exponent s)

open Classical in
/-- Fixed normal form using only constants, products, sums and natural powers. -/
def slotEval (c : Slot δ d → R) (x : δ → R) : R := ∑ s, c s * ∏ i, x i ^ (s i).val

/-- The padding covers the full support (no assumption that a leading coefficient is nonzero). -/
theorem eval_eq_slotEval (q : MvPolynomial δ R) (hq : q.totalDegree ≤ d) (x : δ → R) :
    eval x q = slotEval (coeffSlots d q) x := by
  classical
  have hs : q.support ⊆ Finset.univ.map (exponent (δ := δ) (d := d)) := by
    intro e he
    have h (i : δ) : e i ≤ d := degreeOf_le_iff.mp ((degreeOf_le_totalDegree q i).trans hq) e he
    exact Finset.mem_map.mpr ⟨fun i ↦ ⟨e i,Nat.lt_succ_of_le (h i)⟩,Finset.mem_univ _,by ext; rfl⟩
  rw [eval_eq']
  calc
    _ = ∑ e ∈ Finset.univ.map (exponent (δ := δ) (d := d)), q.coeff e * ∏ i, x i ^ e i :=
      Finset.sum_subset hs fun e _ he ↦ by rw [notMem_support_iff.mp he,zero_mul]
    _ = _ := by rw [Finset.sum_map]; rfl

/-- Evaluation needs only the listed coefficients and the actual parameter coordinates. -/
theorem slotEval_mem {S : Type*} [SetLike S R] [SubsemiringClass S R] {s : S}
    {c : Slot δ d → R} {x : δ → R} (hc : ∀ t, c t ∈ s) (hx : ∀ i, x i ∈ s) : slotEval c x ∈ s :=
  sum_mem fun t _ ↦ mul_mem (hc t) (prod_mem fun i _ ↦ pow_mem (hx i) _)

open Classical in
/-- One polynomial treating *all* the slots as freely varying scalar parameters. -/
def universal (δ R : Type*) [Fintype δ] [CommSemiring R] (d : ℕ) : MvPolynomial (Slot δ d ⊕ δ) R :=
  ∑ s, X (.inl s) * ∏ i, X (.inr i) ^ (s i).val

theorem eval_universal (c : Slot δ d → R) (x : δ → R) :
    eval (Sum.elim c x) (universal δ R d) = slotEval c x := by
  classical simp only [universal,slotEval,map_sum,map_mul,map_prod,map_pow,eval_X,Sum.elim_inl,Sum.elim_inr]

/-- Even if all the padded slots vary freely, the joint polynomial (in slots and inputs)
has a bound depending only on arity and `d`. Actual degree-`d` tables have many zero slots. -/
theorem totalDegree_universal [Nontrivial R] (d : ℕ) :
    (universal δ R d).totalDegree ≤ 1 + Fintype.card δ * d := by
  classical
  apply totalDegree_finsetSum_le
  intro s _
  apply (totalDegree_mul ..).trans
  rw [totalDegree_X]
  apply Nat.add_le_add_left
  apply (totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ _i : δ, d := Finset.sum_le_sum fun i _ ↦ by
      simpa only [totalDegree_X_pow] using Nat.le_of_lt_succ (s i).isLt
    _ = _ := by simp

end Erdos1083.SingularPolySlots5
