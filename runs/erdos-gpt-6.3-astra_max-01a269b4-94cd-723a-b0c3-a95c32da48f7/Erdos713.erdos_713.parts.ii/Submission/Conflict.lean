import Submission.Clocks
import Submission.Moments

/-!
## H-free sampling from a conflict system

Allow copies of H in a red graph R, but require that in each such copy at least
two vertices conflict. From a power law for the ordinary extremal number one
obtains a bound with the same leading coefficient, and an improvement for
overlapping conflict neighborhoods at red edges.
-/

open SimpleGraph Finset Equiv Asymptotics Filter Topology
namespace Erdos713.Blocks
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ}
    {q : ℕ} {H : SimpleGraph (Fin q)} (b : Blocks V d)
    (R : SimpleGraph V) [DecidableRel R.Adj]

/-- Every red `H` has a conflicting pair. -/
def blocked (H : SimpleGraph (Fin q)) : Prop :=
  ∀ f : H.Copy R, ∃ i j : Fin q, i ≠ j ∧ f j ∈ b.B (f i)

omit [DecidableRel R.Adj] in
lemma free_kept (hf : b.blocked R H) (π : Perm V) :
    H.Free (R.induce (b.kept π : Set V)) := by
  rintro ⟨f⟩
  obtain ⟨i, j, hij, h⟩ := hf ((Copy.induce R _).comp f)
  exact hij <| f.injective <| Subtype.ext <| b.collision π (f i).property (f j).property h

omit [LinearOrder V] [Fintype V] in
lemma oriented (S : Finset V) :
    ∑ x ∈ S, ∑ y ∈ S, (if R.Adj x y then (1:ℝ) else 0) =
      2 * ((R.induce (S : Set V)).edgeFinset.card : ℝ) := by
  let J := R.induce (S : Set V)
  have he (x : S) : (∑ y ∈ S, if R.Adj x y then (1:ℝ) else 0) = (J.degree x : ℝ) := by
    rw [← sum_coe_sort S, sum_boole, ← card_neighborFinset_eq_degree]
    congr 2
    ext y
    simp [J]
  rw [← sum_coe_sort S]
  simp_rw [he]
  exact_mod_cast J.sum_degrees_eq_twice_card_edges

lemma kept_oriented (π : Perm V) :
    ∑ x, ∑ y, (if R.Adj x y then early π (b.B x) x * early π (b.B y) y else 0) =
      2 * ((R.induce (b.kept π : Set V)).edgeFinset.card : ℝ) := by
  rw [← oriented]
  have he (x y : V) :
      (if R.Adj x y then early π (b.B x) x * early π (b.B y) y else 0) =
      (if x ∈ b.kept π then if y ∈ b.kept π then if R.Adj x y then 1 else 0 else 0 else 0) := by
    rw [b.early_eq, b.early_eq]
    split_ifs <;> simp
  simp_rw [he, sum_ite_irrel, sum_const_zero, ← sum_filter]
  simp

/-- Extra weight from overlaps of the conflict neighborhoods at red edges. -/
def bonus : ℝ :=
  ∑ x, ∑ y, if R.Adj x y then
    ((b.B x ∩ b.B y).card : ℝ) / ((b.B x ∪ b.B y).card : ℝ) else 0

lemma bonus_nonneg : 0 ≤ b.bonus R := by
  apply sum_nonneg; intro x _
  apply sum_nonneg; intro y _
  split <;> positivity

lemma expected_red (hr : ∀ x y, R.Adj x y → y ∉ b.B x) :
    ∑ π, 2 * ((R.induce (b.kept π : Set V)).edgeFinset.card : ℝ) =
      Fintype.card (Perm V) / (d:ℝ)^2 * (2 * (R.edgeFinset.card : ℝ) + b.bonus R) := by
  have hor : ∑ x, ∑ y, (if R.Adj x y then (1:ℝ) else 0) = 2 * R.edgeFinset.card := by
    have he (x : V) : ∑ y, (if R.Adj x y then (1:ℝ) else 0) = R.degree x := by
      rw [sum_boole, ← card_neighborFinset_eq_degree]
      congr 2
      ext y
      simp
    simp_rw [he]
    exact_mod_cast R.sum_degrees_eq_twice_card_edges
  simp_rw [← b.kept_oriented R]
  rw [sum_comm, ← hor, bonus, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases he : R.Adj x y
  · simp only [if_pos he, b.simultaneous (hr _ _ he)]
  simp [he]

lemma master_bound (hr : ∀ x y, R.Adj x y → y ∉ b.B x)
    (hf : b.blocked R H) :
    Fintype.card (Perm V) * (((R.edgeFinset.card : ℝ) + b.bonus R / 2) / (d:ℝ)^2) ≤
      ∑ π, (extremalNumber (b.kept π).card H : ℝ) := by
  rw [show (Fintype.card (Perm V) : ℝ) * (((R.edgeFinset.card : ℝ) + b.bonus R / 2) / (d:ℝ)^2) =
        Fintype.card (Perm V) / (d:ℝ)^2 * (2 * (R.edgeFinset.card : ℝ) + b.bonus R) / 2 by ring,
      ← b.expected_red R hr, div_le_iff₀ (by norm_num : (0:ℝ) < 2), sum_mul]
  apply sum_le_sum
  intro π _
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  have h := card_edgeFinset_le_extremalNumber (b.free_kept R hf π)
  have hu : Fintype.card (b.kept π : Set V) = (b.kept π).card := Fintype.card_coe _
  rw [hu] at h
  exact_mod_cast h

variable {α c C : ℝ}

/-- Sharp upper bound for the conflict model, uniform in the size of the
underlying graph and the size of the neighborhoods. -/
lemma conflict_upper
    (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (h : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α))
    (hC : c < C) :
    ∃ K : ℝ, ∀ {V : Type} [LinearOrder V] [Fintype V] {d : ℕ} (b : Blocks V d)
        (R : SimpleGraph V) [DecidableRel R.Adj],
        0 < d → K ≤ Fintype.card V / (d:ℝ) → (∀ x y, R.Adj x y → y ∉ b.B x) → b.blocked R H →
        ((R.edgeFinset.card : ℝ) + b.bonus R / 2) / (d:ℝ)^2 ≤
          C * (Fintype.card V / (d:ℝ))^α := by
  obtain ⟨K, hK⟩ := sharp_ex_from_moment.{0} hα hc h hC
  refine ⟨K, ?_⟩
  intro V _ _ d b R _ hd hm hr hf
  have he := hK univ (fun _ => 1) (by simp) (fun π => (b.kept π).card) _ hm
  simp at he
  exact le_of_mul_le_mul_left ((b.master_bound R hr hf).trans (he (b.second_moment hd)))
    (show 0 < (Fintype.card (Perm V) : ℝ) by positivity)

end
end Erdos713.Blocks
