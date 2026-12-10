import Submission.Budget
import Submission.Interp

/-! # Joint interpolation budget for a polynomial system -/

namespace E571

open Function Finset
noncomputable section

/-- Interpolate independently in each of a system of equations; the common fiber is not fixed
in advance, so it contributes one extra coefficient per equation. -/
theorem mon_budget {k K V E A X J : Type} [Field k] [Field K] [Algebra k K]
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype A] [Fintype X] [Fintype J]
    {D : ℕ} (hD : Fintype.card E ≤ D) (pos : X → K) (pts : E → V → K)
    (hp : ∀ e j, pts e j ∈ Set.range pos) (inj : Injective pts)
    (c : A × Mons D V → K) (y : A → K)
    (he : ∀ e i, ∑ m, c (i,m) * mon (pts e) m = y i)
    (xs : J → K) (hx : AlgebraicIndependent k xs)
    (hm : ∀ j, xs j ∈ Set.range pos ∪ Set.range c) :
    Fintype.card J + Fintype.card A * Fintype.card E ≤
      Fintype.card X + Fintype.card A * (Fintype.card (Mons D V) + 1) := by
  classical
  let L := IntermediateField.adjoin k (Set.range pos)
  let p : E → V → L := fun e j => ⟨pts e j, IntermediateField.subset_adjoin k _ (hp e j)⟩
  have hi : Injective p := fun a b h => inj (funext fun j => congrArg (fun w : V → L => (w j:K)) h)
  have hrow := eval_rows_indep hD p hi
  let c' : A × Option (Mons D V) → K := fun z => z.2.elim (-(y z.1)) (fun m => c (z.1, m))
  let row : A × E → A × Option (Mons D V) → L := fun z t =>
    if z.1 = t.1 then t.2.elim 1 (fun m => mon (p z.2) m) else 0
  have hli : LinearIndependent L row := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf r
    apply Fintype.linearIndependent_iff.mp hrow (fun e => f (r.1, e)) _ r.2
    funext m
    have h := congrFun hf (r.1, some m)
    simpa [row, Fintype.sum_prod_type, mul_ite] using h
  have hz (e : A × E) : ∑ i, (row e i : K) * c' i = 0 := by
    simp only [row, c', Fintype.sum_prod_type, Fintype.sum_option, apply_ite,
      ite_mul, Finset.sum_ite_irrel,
      Option.elim_none, Option.elim_some]
    simp [mon, p, mul_comm, ← he e.2 e.1]
  have hex : ∀ j, xs j ∈ IntermediateField.adjoin k (Set.range pos ∪ Set.range c') := by
    intro j
    apply IntermediateField.subset_adjoin
    rcases hm j with h|⟨⟨a,m⟩, hm⟩
    · exact Or.inl h
    · exact Or.inr ⟨(a,some m),hm⟩
  simpa [Fintype.card_prod, Fintype.card_option] using
    constraint_budget pos c' row hli hz xs hx hex

end
end E571
