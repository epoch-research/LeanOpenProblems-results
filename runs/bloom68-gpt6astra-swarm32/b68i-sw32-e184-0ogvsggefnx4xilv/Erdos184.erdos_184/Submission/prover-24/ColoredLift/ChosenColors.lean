import Submission.ColoredLift.Basic
import Submission.ColoredLift.Transport

/-!
# Chosen-color terminal cleanup

Every edge of a chosen color is included, not only the edges used to select
that color. The resulting original lifted graph is supported on `A` and the
chosen colors. Its exact logarithmic decomposition is transported back from
that smaller vertex type. Neither properness nor rainbow cycles are required
for this cleanup step.
-/

namespace ColoredLift

open SimpleGraph

variable {A B : Type*}

/-- Keep all original edges whose colors belong to `S`. -/
def restrictColors (H : SimpleGraph A) (c : Sym2 A → B) (S : Finset B) : SimpleGraph A where
  Adj a b := H.Adj a b ∧ c s(a, b) ∈ S
  symm.symm a b h := ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩
  loopless.irrefl a h := H.irrefl h.1

lemma restrictColors_le (H : SimpleGraph A) (c : Sym2 A → B) (S : Finset B) :
    restrictColors H c S ≤ H := fun _ _ h => h.1

@[simp] lemma mem_edgeSet_restrictColors (H : SimpleGraph A) (c : Sym2 A → B)
    (S : Finset B) (e : Sym2 A) :
    e ∈ (restrictColors H c S).edgeSet ↔ e ∈ H.edgeSet ∧ c e ∈ S := by
  induction e using Sym2.ind with
  | _ a b => rfl

/-- Include the small vertex type `A ⊕ S` in the original disjoint-role type. -/
def colorSupportEmbedding (S : Finset B) : A ⊕ S ↪ A ⊕ B where
  toFun := Sum.map id Subtype.val
  inj' := by
    rintro (a | b) (a' | b') h <;> simp only [Sum.map_inl, Sum.map_inr, id_eq] at h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))

lemma chosenColors_supported (H : SimpleGraph A) (c : Sym2 A → B) (S : Finset B) :
    ∀ u v, (graph (restrictColors H c S) c).Adj u v →
      u ∈ Set.range (colorSupportEmbedding (A := A) S) := by
  rintro (a | b) (a' | b') h
  · exact h.elim
  · exact ⟨Sum.inl a, rfl⟩
  · obtain ⟨e, he, _, hc⟩ := h
    have hb : b ∈ S := hc ▸ (mem_edgeSet_restrictColors H c S e).mp he |>.2
    exact ⟨Sum.inr ⟨b, hb⟩, rfl⟩
  · exact h.elim

/-- The support has exactly the original vertices plus the chosen colors. -/
lemma card_colorSupport [Fintype A] (S : Finset B) :
    Fintype.card (A ⊕ S) = Fintype.card A + S.card := by simp

/-- In particular, at most `k` chosen colors require at most `2*k` vertices. -/
lemma card_colorSupport_le [Fintype A] (S : Finset B) (hS : S.card ≤ Fintype.card A) :
    Fintype.card (A ⊕ S) ≤ 2 * Fintype.card A := by
  rw [card_colorSupport]
  omega

/-- Exact logarithmic decomposition of all edges of the chosen colors.
The bound is independent of the ambient number of colors. -/
theorem chosenColors_decomposition [Fintype A] [Fintype B]
    (H : SimpleGraph A) (c : Sym2 A → B) (S : Finset B) :
    HasDecomposition (graph (restrictColors H c S) c)
      ((2 * Nat.log 2 (Fintype.card A + S.card) + 3) * (Fintype.card A + S.card)) := by
  classical
  have h := hasDecomposition_of_support (graph (restrictColors H c S) c)
    (colorSupportEmbedding (A := A) S) (colorSupportEmbedding S).injective
    (chosenColors_supported H c S)
  simpa only [card_colorSupport] using h

/-- A uniform per-phase cleanup budget, using at most `k` chosen colors. -/
def cleanupBudget (k : ℕ) : ℕ := (2 * Nat.log 2 (2 * k) + 3) * (2 * k)

/-- The chosen-color cleanup costs at most the logarithmic budget on `2*k` vertices. -/
theorem chosenColors_decomposition_le [Fintype A] [Fintype B]
    (H : SimpleGraph A) (c : Sym2 A → B) (S : Finset B)
    (hS : S.card ≤ Fintype.card A) :
    HasDecomposition (graph (restrictColors H c S) c) (cleanupBudget (Fintype.card A)) := by
  apply (chosenColors_decomposition H c S).mono
  have hn : Fintype.card A + S.card ≤ 2 * Fintype.card A := by omega
  exact Nat.mul_le_mul (by have := Nat.log_mono_right (b := 2) hn; omega) hn

end ColoredLift
