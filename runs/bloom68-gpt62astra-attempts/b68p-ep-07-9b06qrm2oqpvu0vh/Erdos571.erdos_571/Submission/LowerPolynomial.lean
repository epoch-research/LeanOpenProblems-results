import Submission.Grid

/-! Evaluation of the finite list of monomials of bounded total degree.
The list and its exponents do not depend on the coefficient field. -/

namespace AlgebraicLower571
open MvPolynomial Function

/-- Index type for the coefficient list of a polynomial of degree at most `d`. -/
abbrev Monom (V : Type) (d : ℕ) := {u : V →₀ ℕ // u.sum (fun _ a => a) ≤ d}

noncomputable instance (V : Type) [Finite V] (d : ℕ) : Fintype (Monom V d) := by
  let b : Module.Basis (Monom V d) (ZMod 2) (restrictTotalDegree V (ZMod 2) d) :=
    basisRestrictSupport (ZMod 2) _
  exact FiniteDimensional.fintypeBasisIndex b

/-- A monomial without its coefficient. This formula also works with polynomial inputs. -/
noncomputable def monValue {V A : Type} [CommSemiring A] {d : ℕ} (m : Monom V d) (x : V → A) : A :=
  m.val.prod (fun i e => x i ^ e)

lemma map_monValue {V A B : Type} [CommSemiring A] [CommSemiring B] {d : ℕ} (m : Monom V d)
    (f : A →+* B) (x : V → A) : f (monValue m x) = monValue m (f ∘ x) := by
  classical
  simp [monValue, Finsupp.prod, map_prod]

/-- All evaluations of a bounded-degree polynomial are dot products with the same
finite coefficient list. -/
lemma eval_from_list {V K : Type} [Finite V] [Field K] {d : ℕ} (p : MvPolynomial V K)
    (hp : p.totalDegree ≤ d) (x : V → K) :
    eval x p = ∑ m : Monom V d, monValue m x * coeff m.val p := by
  classical
  let e (u : p.support) : Monom V d := ⟨u, (le_totalDegree u.prop).trans hp⟩
  have he : Injective e := fun _ _ h => Subtype.ext (congrArg (fun m : Monom V d => m.val) h)
  calc
    eval x p = ∑ u ∈ p.support, coeff u p * u.prod (fun i a => x i ^ a) := by
      conv_lhs => rw [p.as_sum, map_sum]
      simp only [eval_monomial]
    _ = ∑ u : p.support, coeff u.val p * u.val.prod (fun i a => x i ^ a) :=
      Finset.sum_subtype _ (fun _ => Iff.rfl) _
    _ = _ := by
      apply Fintype.sum_of_injective e he
      · intro m hm
        have hm' : m.val ∉ p.support := fun hu => hm ⟨⟨m.val, hu⟩, Subtype.ext rfl⟩
        simp [notMem_support_iff.mp hm']
      · intro u
        exact mul_comm _ _

/-- Simultaneously prescribe all values at at most `d+1` distinct vector inputs. -/
lemma interpolate_list {V K I : Type} [Finite V] [Field K] [Fintype I] {d : ℕ}
    (x : I → V → K) (hx : Injective x) (hd : Fintype.card I - 1 ≤ d) (y : I → K) :
    ∃ c : Monom V d → K, ∀ j, ∑ m, monValue m (x j) * c m = y j := by
  classical
  choose p hdeg hone hzero using RootedFiberGrid.interpolate_point x hx
  refine ⟨fun m => ∑ i, coeff m.val (p i) * y i, ?_⟩
  intro j
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have hev (i : I) := eval_from_list (p i) ((hdeg i).trans hd) (x j)
  simp_rw [← Finset.sum_mul, ← hev]
  rw [Finset.sum_eq_single j]
  · simp [hone]
  · intro i _ hij
    simp [hzero i j hij.symm]
  · simp

end AlgebraicLower571
