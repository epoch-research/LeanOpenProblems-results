import Submission.E713.Interface

/-! # Original-codegree charge for bad ordered inputs -/

namespace E713.Torsion
open Round Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open Classical in
/-- Off the diagonal a bad pair has at most three witnesses, or is charged
to the ordered tail. The entire diagonal incidence cost is at most `2e`.
In particular the charge does not multiply the tail by a maximum degree. -/
theorem incidence_charge (P : V × V → Prop) :
    (∑ w, hits (fun p : V × V => P p ∧ w ∈ mates G p.1 p.2)) ≤
      3 * hits P + tail G 4 + 2 * G.edgeFinset.card := by
  classical
  let mass (p : V × V) := if (4:ℝ) ≤ cn G p.1 p.2 then cn G p.1 p.2 else 0
  let diag (p : V × V) := if p.1 = p.2 then G.degree p.1 else 0
  have ht : ∑ p, mass p = tail G 4 := by rw [Fintype.sum_prod_type]; rfl
  have hd : ∑ p, diag p = 2 * G.edgeFinset.card := by
    rw [Fintype.sum_prod_type]; simpa [diag] using G.sum_degrees_eq_twice_card_edges
  have charge (p : V × V) : (if P p then (mates G p.1 p.2).card else 0) ≤
      3 * (if P p then 1 else 0) + mass p + diag p := by
    obtain ⟨a,b⟩ := p
    by_cases h : P (a,b)
    · simp only [if_pos h, mul_one, mass, diag]
      by_cases eq : a = b
      · subst b; simp [mates,cn]
      · have ec : (mates G a b).card = cn G a b := by simp [mates,cn,eq]
        rw [if_neg eq, add_zero, ec]
        by_cases hh : (4:ℝ) ≤ cn G a b
        · rw [if_pos hh]; omega
        · rw [if_neg hh]; have : ¬ 4 ≤ cn G a b := fun hn => hh (by exact_mod_cast hn)
          omega
    · simp [h]
  calc
    _ = ∑ p : V × V, if P p then (mates G p.1 p.2).card else 0 := by
      unfold hits; rw [sum_comm]; apply sum_congr rfl; intro p _
      by_cases h : P p
      · simp [h]
      · simp [h]
    _ ≤ ∑ p, (3 * (if P p then 1 else 0) + mass p + diag p) :=
      sum_le_sum fun p _ => charge p
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, ht, hd, ← mul_sum]; rfl

end
end E713.Torsion
