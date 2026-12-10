import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepBinaryPolarityGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Size and minimum degree

Every perpendicular projective line contains an injected copy of `K ⊕ Unit`.
Removing a possible absolute point deletes at most one of these `q+1` points,
so the ordinary loopless graph has degree at least `q` at every vertex.
-/

open scoped Classical

namespace BinaryPolarity

open Matrix SimpleGraph Finset

variable {K : Type*} [Field K]

/-- An explicit affine-line-plus-point-at-infinity parametrization inside the
kernel of any linear form in three coordinates. -/
lemma exists_perp_injection (v : Fin 3 → K) :
    ∃ j : K ⊕ Unit → Point K, Function.Injective j ∧
      ∀ x, v ⬝ᵥ vec (j x) = 0 := by
  by_cases h2 : v 2 = 0
  · by_cases h1 : v 1 = 0
    · let j : K ⊕ Unit → Point K
        | .inl t => .inr (.inl t)
        | .inr u => .inr (.inr u)
      refine ⟨j, ?_, ?_⟩
      · rintro (x | x) (y | y) h <;> simp_all [j]
      · rintro (t | u) <;> simp [j, vec, dotProduct, Fin.sum_univ_succ, h1, h2]
    · let j : K ⊕ Unit → Point K
        | .inl t => .inl (-v 0 / v 1, t)
        | .inr u => .inr (.inr u)
      refine ⟨j, ?_, ?_⟩
      · rintro (x | x) (y | y) h <;> simp_all [j]
      · rintro (t | u)
        · simp [j, vec, dotProduct, Fin.sum_univ_succ, h2]
          field_simp
          ring
        · simp [j, vec, dotProduct, Fin.sum_univ_succ, h2]
  · let j : K ⊕ Unit → Point K
      | .inl t => .inl (t, -(v 0 + v 1 * t) / v 2)
      | .inr _ => .inr (.inl (-v 1 / v 2))
    refine ⟨j, ?_, ?_⟩
    · rintro (x | x) (y | y) h <;> simp [j] at h ⊢
      exact h.1
    · rintro (t | u)
      · simp [j, vec, dotProduct, Fin.sum_univ_succ]
        field_simp
        ring
      · simp [j, vec, dotProduct, Fin.sum_univ_succ]
        field_simp
        ring

variable (K) [Fintype K]

omit [Field K] in
/-- Exactly `q²+q+1` normalized projective points. -/
lemma card_point : Fintype.card (Point K) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  simp [Point, pow_two, Nat.add_assoc]

/-- A perpendicular projective line has at least `q+1` points. -/
lemma card_perp_lower (p : Point K) :
    Fintype.card K + 1 ≤ Fintype.card {x : Point K // vec p ⬝ᵥ vec x = 0} := by
  obtain ⟨j, hj, ho⟩ := exists_perp_injection (vec p)
  let f : K ⊕ Unit → {x : Point K // vec p ⬝ᵥ vec x = 0} :=
    fun x => ⟨j x, ho x⟩
  have hf : Function.Injective f := by
    intro x y h
    exact hj (congrArg Subtype.val h)
  simpa using Fintype.card_le_of_injective f hf

/-- Each vertex of the ordinary (loopless) polarity graph has at least `q`
neighbors; possible absolute points have not been counted as loops. -/
lemma polarity_degree_lower (p : Point K) :
    Fintype.card K ≤ (polarity K).degree p := by
  have hlower := card_perp_lower K p
  rw [Fintype.card_subtype] at hlower
  have hsub : univ.filter (fun x : Point K => vec p ⬝ᵥ vec x = 0) ⊆
      insert p ((polarity K).neighborFinset p) := by
    intro x hx
    have ho := (mem_filter.mp hx).2
    by_cases h : p = x
    · simp [h]
    · exact mem_insert_of_mem (((polarity K).mem_neighborFinset p x).mpr ⟨h, ho⟩)
  have hcard := Finset.card_le_card hsub
  rw [card_insert_of_notMem ((polarity K).notMem_neighborFinset_self p),
    card_neighborFinset_eq_degree] at hcard
  omega

lemma polarity_minDegree_lower : Fintype.card K ≤ (polarity K).minDegree :=
  (polarity K).le_minDegree_of_forall_le_degree _ (polarity_degree_lower K)

/-- Handshaking supplies the required lower bound without any exact edge
formula: `2 e ≥ (q²+q+1) q`. -/
lemma polarity_edge_lower :
    (Fintype.card K ^ 2 + Fintype.card K + 1) * Fintype.card K ≤
      2 * (polarity K).edgeFinset.card := by
  calc
    _ = ∑ _p : Point K, Fintype.card K := by simp [Point, pow_two, Nat.add_assoc]
    _ ≤ ∑ p : Point K, (polarity K).degree p :=
      sum_le_sum (fun p _ => polarity_degree_lower K p)
    _ = _ := (polarity K).sum_degrees_eq_twice_card_edges

end BinaryPolarity
