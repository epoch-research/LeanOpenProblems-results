import Submission.HeavyLift713
import Submission.HeavyUpper713

/-! Absolute skeleton extremal cost and uniform heavy-edge stripping.
`strip_rich_edges` works on any finite vertex type, with no restriction on
`k` or on the order. `exists_strip` is the `Fin n` existential API. -/
namespace HeavyTag713
open SimpleGraph Finset
open scoped Classical
namespace Core
variable {V : Type*} [Fintype V]

/-- Count the price of deleting rich edges, charging high/high edges to the
spanning restriction and all other rich edges to a low-degree end. -/
theorem rich_edge_accounting (G : SimpleGraph V) (M h : ℕ) : G.edgeFinset.card ≤
    (G \ richGraph G M).edgeFinset.card + (onHigh G M h).edgeFinset.card + h * Fintype.card V := by
  classical
  let R := richGraph G M
  let I := G \ R
  let K := onHigh G M h
  let low x y := R.degree x ≤ h ∧ R.Adj x y
  have lo : mass low ≤ h * Fintype.card V := calc
    _ ≤ ∑ _x : V, h := by
      apply sum_le_sum; intro x _
      by_cases h' : R.degree x ≤ h
      · simp [low,h',bit_degree]
      · simp [low,h']
    _ = _ := by simp [mul_comm]
  have cov : mass G.Adj ≤ mass I.Adj + mass K.Adj + (mass low + mass low) := calc
    _ ≤ mass (fun x y => (I.Adj x y ∨ K.Adj x y) ∨ (low x y ∨ low y x)) := mass_mono (by
      intro x y hxy
      by_cases hR : R.Adj x y
      · by_cases hx : R.degree x ≤ h
        · exact Or.inr (Or.inl ⟨hx,hR⟩)
        by_cases hy : R.degree y ≤ h
        · exact Or.inr (Or.inr ⟨hy,hR.symm⟩)
        exact Or.inl (Or.inr ⟨hxy,lt_of_not_ge hx,lt_of_not_ge hy⟩)
      · exact Or.inl (Or.inl ⟨hxy,hR⟩))
    _ ≤ _ := mass_or_le _ _
    _ ≤ _ := Nat.add_le_add (mass_or_le _ _) ((mass_or_le low _).trans_eq (by rw [mass_swap low]))
  simp only [mass_adj] at cov
  change G.edgeFinset.card ≤ I.edgeFinset.card + K.edgeFinset.card + h * Fintype.card V
  simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at lo cov ⊢
  omega

end Core
open Core

/-- Delete all originally rich edges. The coefficient 12000 in the leading
term is absolute; the only dependence on `k` in the loss is the additive
linear term. -/
theorem strip_rich_edges {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V) (hG : (graph k).Free G) :
    ∃ I : SimpleGraph V, I ≤ G ∧ BookFree I (k + Fintype.card (Lab k)) ∧
      (G.edgeFinset.card : ℝ) ≤ I.edgeFinset.card + 12000 * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) +
        (Fintype.card (Lab k) : ℝ) * (Fintype.card V : ℝ) := by
  classical
  let h := Fintype.card (Lab k)
  let M := k + h
  let I := G \ richGraph G M
  let K := onHigh G M h
  have hk : J.Free K := onHigh_free G k hG
  refine ⟨I,sdiff_le,bookFree_sdiff_rich G M,?_⟩
  have hc : (G.edgeFinset.card : ℝ) ≤ (I.edgeFinset.card : ℝ) + (K.edgeFinset.card : ℝ) + (h : ℝ) * Fintype.card V := by
    exact_mod_cast rich_edge_accounting G M h
  have hj := J_free_edges K hk
  dsimp only [h] at hc
  simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at hc hj ⊢
  exact hc.trans (add_le_add (add_le_add le_rfl hj) le_rfl)

/-- The requested literal existential with host `Fin n`. -/
theorem exists_strip : ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (G : SimpleGraph (Fin n)), (graph k).Free G →
    ∃ I : SimpleGraph (Fin n), I ≤ G ∧ BookFree I (k + Fintype.card (Lab k)) ∧
      (G.edgeFinset.card : ℝ) ≤ I.edgeFinset.card + C * (n : ℝ) * Real.sqrt n +
        (Fintype.card (Lab k) : ℝ) * n := by
  refine ⟨12000,by norm_num,fun k n G hG => ?_⟩
  simpa only [Fintype.card_fin] using strip_rich_edges k G hG

/-- A single positive constant simultaneously witnesses both conclusions. -/
theorem exists_J_bound_and_strip : ∃ C : ℝ, 0 < C ∧
    (∀ n : ℕ, (extremalNumber n J : ℝ) ≤ C * (n : ℝ) * Real.sqrt n) ∧
    ∀ (k n : ℕ) (G : SimpleGraph (Fin n)), (graph k).Free G →
      ∃ I : SimpleGraph (Fin n), I ≤ G ∧ BookFree I (k + Fintype.card (Lab k)) ∧
        (G.edgeFinset.card : ℝ) ≤ I.edgeFinset.card + C * (n : ℝ) * Real.sqrt n +
          (Fintype.card (Lab k) : ℝ) * n := by
  refine ⟨12000,by norm_num,extremalNumber_J_le,fun k n G hG => ?_⟩
  simpa only [Fintype.card_fin] using strip_rich_edges k G hG

end HeavyTag713
