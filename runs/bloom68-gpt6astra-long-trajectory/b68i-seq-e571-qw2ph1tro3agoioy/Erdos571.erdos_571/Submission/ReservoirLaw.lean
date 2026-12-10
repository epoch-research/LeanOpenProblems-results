import Submission.ReservoirMarking

/-!
# Exact finite conditional block laws

Choose an actual undirected edge uniformly, in its recorded orientation; given
its anchor `x`, choose a finite block state from `μ x`. The block state can be
the entire remaining source assignment, so all output correlations and all
auxiliary witnesses are retained. The block distribution depends on the anchor,
not on the port. Events are killed by indicators, never renormalized.
-/

noncomputable section
open scoped Classical

namespace Erdos571.Reservoir

open Finset SimpleGraph RootedPacking

variable {V B M U : Type*} [Fintype V] [Fintype B]

/-- A conditional joint block distribution. There are no coordinatewise
factorization hypotheses. -/
structure ConditionalBlockLaw (V B : Type*) [Fintype B] where
  μ : V → B → ℝ
  nonneg : ∀ x b, 0 ≤ μ x b
  total : ∀ x, ∑ b, μ x b = 1

namespace ConditionalBlockLaw

variable (L : ConditionalBlockLaw V B) (G : SimpleGraph V) (o : EdgeOrientation G)

/-- Uniform oriented-edge / conditional-block joint law. -/
def jointWeight (e : G.edgeSet) (b : B) : ℝ :=
  L.μ (o.anchor e) b / G.edgeFinset.card

/-- Unrenormalized event mass under the exact conditional law. -/
def eventMass (E : G.edgeSet → B → Prop) : ℝ :=
  ∑ e : G.edgeSet, ∑ b, if E e b then L.jointWeight G o e b else 0

lemma jointWeight_nonneg (e : G.edgeSet) (b : B) : 0 ≤ L.jointWeight G o e b :=
  div_nonneg (L.nonneg _ _) (Nat.cast_nonneg _)

lemma sum_jointWeight (hE : G.edgeFinset.card ≠ 0) :
    ∑ e : G.edgeSet, ∑ b, L.jointWeight G o e b = 1 := by
  simp only [jointWeight, ← Finset.sum_div, L.total, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [Finset.card_univ]
  rw [← SimpleGraph.edgeFinset_card]
  exact div_self (by exact_mod_cast hE)

/-- Cancelling the uniform-edge denominator leaves exactly the successful
conditional mass. This is the only probability calculation needed by marking. -/
lemma eventMass_mul_edges (hE : G.edgeFinset.card ≠ 0) (E : G.edgeSet → B → Prop) :
    L.eventMass G o E * G.edgeFinset.card =
      ∑ e : G.edgeSet, ∑ b, if E e b then L.μ (o.anchor e) b else 0 := by
  have he : (G.edgeFinset.card : ℝ) ≠ 0 := by exact_mod_cast hE
  unfold eventMass jointWeight
  have ht (e : G.edgeSet) (b : B) :
      (if E e b then L.μ (o.anchor e) b / G.edgeFinset.card else 0) =
        (if E e b then L.μ (o.anchor e) b else 0) / G.edgeFinset.card := by
    split_ifs <;> simp
  simp_rw [ht, ← Finset.sum_div]
  exact div_mul_cancel₀ _ he

lemma eventMass_nonneg (E : G.edgeSet → B → Prop) : 0 ≤ L.eventMass G o E := by
  apply Finset.sum_nonneg
  intro e _
  apply Finset.sum_nonneg
  intro b _
  split_ifs
  · exact L.jointWeight_nonneg G o e b
  · exact le_rfl

lemma eventMass_le_one (hE : G.edgeFinset.card ≠ 0) (E : G.edgeSet → B → Prop) :
    L.eventMass G o E ≤ 1 := by
  rw [← L.sum_jointWeight G o hE]
  apply Finset.sum_le_sum
  intro e _
  apply Finset.sum_le_sum
  intro b _
  split_ifs
  · exact le_rfl
  · exact L.jointWeight_nonneg G o e b

/-- A source success event only has to imply the reservoir event on the
support of its actual law. Zero-weight assignments cause no extra assumptions. -/
theorem marking [Fintype M] (H : SimpleGraph (Option M ⊕ U))
    {Q : ℕ} (hQ : 0 < Q) (hE : G.edgeFinset.card ≠ 0)
    (out : V → B → M → V) (success : G.edgeSet → B → Prop)
    (hsuccess : ∀ e b, 0 < L.μ (o.anchor e) b → success e b →
      ReservoirGood H G Q (o.anchor e) (o.port e) (out (o.anchor e) b)) :
    ∃ (J : SimpleGraph V) (R : V → M → V), J ≤ G ∧
      L.eventMass G o success * G.edgeFinset.card /
        (2 : ℝ) ^ (Fintype.card M + 2) ≤ J.edgeFinset.card ∧
      ∀ e : G.edgeSet, J.Adj (o.anchor e) (o.port e) →
        Function.Injective (R (o.anchor e)) ∧ (∀ r, R (o.anchor e) r ≠ o.anchor e) ∧
        (∀ r v, ¬ J.Adj (R (o.anchor e) r) v) ∧
        Ample H G (portRoots (o.port e) (R (o.anchor e))) Q := by
  apply exists_physical_marking G o H hQ out L.μ L.nonneg L.total (L.eventMass G o success)
  rw [L.eventMass_mul_edges G o hE]
  apply Finset.sum_le_sum
  intro e _
  apply Finset.sum_le_sum
  intro b _
  by_cases hz : L.μ (o.anchor e) b = 0
  · simp [hz]
  · have hp : 0 < L.μ (o.anchor e) b := lt_of_le_of_ne (L.nonneg _ _) (Ne.symm hz)
    by_cases hs : success e b
    · simp [hs, hsuccess e b hp hs]
    · simp only [if_neg hs]
      split_ifs <;> positivity

end ConditionalBlockLaw

end Erdos571.Reservoir
