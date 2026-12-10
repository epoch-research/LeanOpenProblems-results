import Submission.NonFano.ReimanInput

/-! Counting identities and the finite second-moment bound for Reiman trimming. -/

namespace NonFano.Reiman
open Finset SimpleGraph
noncomputable section
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Count ordered walks of length two, by their middle vertex or by both endpoints.
The endpoints are allowed to coincide. -/
theorem sum_degree_sq_eq_sum_codegree (G : SimpleGraph V) :
    (∑ v, G.degree v ^ 2) = ∑ x, ∑ y, CB.codegree G x y := by
  let E : ((v : V) × (G.neighborSet v × G.neighborSet v)) ≃
      ((x : V) × (y : V) × G.commonNeighbors x y) :=
    { toFun := fun ⟨v,x,y⟩ => ⟨x,y,⟨v,x.2.symm,y.2.symm⟩⟩
      invFun := fun ⟨x,y,v⟩ => ⟨v,⟨x,v.2.1.symm⟩,⟨y,v.2.2.symm⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_sigma, Fintype.card_prod, card_neighborSet_eq_degree, pow_two,
    CB.codegree] using Fintype.card_congr E

/-- Handshaking in the `edgeCount` convention (`Nat.card` of the edge set). -/
theorem sum_degree_eq_twice_edgeCount (G : SimpleGraph V) :
    (∑ v, G.degree v) = 2 * edgeCount G := by
  simpa only [edgeCount, Nat.card_eq_fintype_card, edgeFinset_card] using
    G.sum_degrees_eq_twice_card_edges

theorem edgeCount_mono {R Q : SimpleGraph V} (h : R ≤ Q) : edgeCount R ≤ edgeCount Q := by
  simp only [edgeCount, Nat.card_eq_fintype_card]
  exact Set.card_le_card (edgeSet_mono h)

/-- Removing edges cannot increase ordered off-diagonal codegree excess. -/
theorem extra_mono {R Q : SimpleGraph V} (h : R ≤ Q) : extra R ≤ extra Q := by
  unfold extra
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  split_ifs with e
  · rfl
  · apply Nat.sub_le_sub_right
    simp only [Nat.card_eq_fintype_card]
    exact Set.card_le_card fun _ hz => ⟨h hz.1,h hz.2⟩

/-- The diagonal contributes the degree sum, while off the diagonal the part of
codegree above one is exactly the quantity `extra`. -/
theorem sum_degree_sq_le (G : SimpleGraph V) :
    (∑ v, G.degree v ^ 2) ≤ Fintype.card V ^ 2 + extra G + 2 * edgeCount G := by
  rw [sum_degree_sq_eq_sum_codegree]
  have hp (x y : V) : CB.codegree G x y ≤
      1 + (if x=y then 0 else Nat.card (G.commonNeighbors x y) - 1) +
        (if y=x then G.degree x else 0) := by
    by_cases h : x=y
    · subst y; simp
    · simp only [if_neg h, if_neg (Ne.symm h), add_zero, CB.codegree, Nat.card_eq_fintype_card]
      omega
  calc
    _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun y _ => hp x y
    _ = _ := by simp [sum_add_distrib, extra, ← sum_degree_eq_twice_edgeCount, pow_two]

/-- Unnormalized squared deviations of degrees from `√n`, not from the empirical mean. -/
def degreeVariance {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ v, ((G.degree v : ℝ) - Real.sqrt n) ^ 2

theorem degreeVariance_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) : 0 ≤ degreeVariance G :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem degreeVariance_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    degreeVariance G ≤ 2 * (n : ℝ)^2 + extra G + 2 * edgeCount G -
      2 * Real.sqrt n * (2 * edgeCount G) := by
  have hsq : (∑ v, (G.degree v : ℝ)^2) ≤ (n : ℝ)^2 + extra G + 2 * edgeCount G := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using sum_degree_sq_le G :
      (∑ v, G.degree v ^ 2) ≤ n ^ 2 + extra G + 2 * edgeCount G)
  have hsum : (∑ v, (G.degree v : ℝ)) = 2 * edgeCount G := by
    exact_mod_cast sum_degree_eq_twice_edgeCount G
  calc
    degreeVariance G = ∑ v, ((G.degree v : ℝ)^2 + (n : ℝ) -
        (2 * Real.sqrt n) * G.degree v) := by
      apply sum_congr rfl; intro v _
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)]
    _ = (∑ v, (G.degree v : ℝ)^2) + (n : ℝ)^2 - (2 * Real.sqrt n) * (2 * edgeCount G) := by
      simp [sum_sub_distrib, sum_add_distrib, ← mul_sum, hsum, pow_two]
    _ ≤ _ := by linarith

end
end NonFano.Reiman
