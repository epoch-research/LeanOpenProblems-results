import Submission.ChartCore28
import Submission.QuotientPrep25

/-! # Sharp moment budget for the missing-pair convention in a chart -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos713.Chart28
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The chart also counts equal endpoints as missing. -/
theorem card_not_hasJoin_eq :
    Nat.card {p : V×V // ¬HasJoin G p.1 p.2} =
      Fintype.card V + (QuotientPrep.missing G).card := by
  classical
  let A : Finset (V×V) := univ.image (fun v : V ↦ (v,v))
  have hdiag (x y : V) : (x,y) ∈ A ↔ x=y := by
    simp [A]
  have hd : Disjoint A (QuotientPrep.missing G) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ h h'
    exact ((QuotientPrep.mem_missing_iff G x y).mp h').1 ((hdiag x y).mp h)
  have ha : A.card = Fintype.card V := by
    dsimp [A]
    have hI : Function.Injective (fun v : V => (v,v)) := fun _ _ h => congrArg Prod.fst h
    rw [Finset.card_image_of_injective _ hI, Finset.card_univ]
  have heq : univ.filter (fun p : V×V => ¬HasJoin G p.1 p.2) = A ∪ QuotientPrep.missing G := by
    ext ⟨x,y⟩
    by_cases h : x=y <;> simp [h,hdiag,HasJoin]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, heq, Finset.card_union_of_disjoint hd, ha]

/-- The diagonal-inclusive sharp second-moment budget, in the form needed by a
near-projective chart. -/
theorem missing_budget (h : BaseLinear G) :
    Nat.card {p : V×V // ¬HasJoin G p.1 p.2} * Fintype.card V + (2*G.edgeFinset.card)^2 ≤
      Fintype.card V^3 + 2*G.edgeFinset.card*Fintype.card V := by
  classical
  have hid := QuotientPrep.missing_add_sum_degree_sq G (QuotientPrep.codegree_le_one_of_linear G h)
  have hN (n : ℕ) : n+n*(n-1)=n^2 := by cases n <;> simp [pow_two, Nat.succ_mul]; ring
  have heq : Nat.card {p : V×V // ¬HasJoin G p.1 p.2} + ∑v, G.degree v ^ 2 =
      Fintype.card V ^ 2 + 2*G.edgeFinset.card := by
    rw [card_not_hasJoin_eq, add_assoc, hid, ← add_assoc, hN]
  have cs : (2*G.edgeFinset.card)^2 ≤ (∑v,G.degree v^2)*Fintype.card V := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) Finset.univ (G.degree ·) (fun _ : V => 1)
    simpa [SimpleGraph.sum_degrees_eq_twice_card_edges] using hh
  calc
    _ ≤ (Nat.card {p : V×V // ¬HasJoin G p.1 p.2} + ∑v, G.degree v^2)*Fintype.card V :=
      by rw [Nat.add_mul]; omega
    _ = _ := by rw [heq]; ring

theorem missing_budget_fin {n : ℕ} (Q : SimpleGraph (Fin n)) (h : BaseLinear Q) :
    Nat.card {p : Fin n × Fin n // ¬HasJoin Q p.1 p.2} * n + (2*Q.edgeFinset.card)^2 ≤
      n^3 + 2*Q.edgeFinset.card*n := by simpa using missing_budget Q h
end Erdos713.Chart28
