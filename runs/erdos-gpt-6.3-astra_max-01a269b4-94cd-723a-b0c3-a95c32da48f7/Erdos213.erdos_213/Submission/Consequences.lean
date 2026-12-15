import Submission.Spec
import Submission.Patterns

/-! # A strengthening equivalent to Erdős problem 213 -/

open EuclideanGeometry
namespace Erdos213

/-- No nontrivial relation with prescribed coefficient bound holds among
    the distances, their squares, or their logarithms separately. The use of
    ordered pairs permits either orientation of an edge. -/
def NoSmallRelations {n : ℕ} (B : ℕ) (x : Fin n → ℝ²) : Prop :=
  ∀ c : Fin n → Fin n → ℤ, (∀ i j, |c i j| ≤ (B : ℤ)) →
    (∃ i j, i ≠ j ∧ c i j + c j i ≠ 0) →
    total id (fun i j => (c i j : ℝ)) x ≠ 0 ∧
    total (fun u => u ^ 2) (fun i j => (c i j : ℝ)) x ≠ 0 ∧
    total Real.log (fun i j => (c i j : ℝ)) x ≠ 0

/-- Any sufficiently large admissible set contains a labelled subconfiguration
    of the requested size simultaneously avoiding all the indicated relations. -/
theorem extract_noSmallRelations (n B : ℕ) : ∃ N : ℕ, ∀ S : Set ℝ²,
    S.Finite → N ≤ S.ncard → NonTrilinear S →
    ∃ x : Fin n → ℝ², Function.Injective x ∧ Set.range x ⊆ S ∧ NoSmallRelations B x := by
  let I := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let J := Fin 3 × (Fin n → Fin n → ↥I)
  let f : Fin 3 → ℝ → ℝ := ![id, (fun u => u^2), Real.log]
  have hf (i : Fin 3) : Separates (f i) := by
    fin_cases i
    · exact separates_dist
    · exact separates_sq
    · exact separates_log
  obtain ⟨N, hN⟩ := avoid (n := n) J
  refine ⟨N, fun S hS hcard hs => ?_⟩
  obtain ⟨x, hinj, hmem, h⟩ := hN S hS hcard hs (fun t => f t.1)
    (fun t i j => ((t.2 i j).1 : ℝ)) (fun _ => 0) (fun t => hf t.1)
  refine ⟨x, hinj, Set.range_subset_iff.mpr hmem, ?_⟩
  intro c hc hn
  obtain ⟨a,b,hab,hc'⟩ := hn
  let d (i j : Fin n) : ↥I := ⟨c i j, Finset.mem_Icc.mpr (abs_le.mp (hc i j))⟩
  have h' (i : Fin 3) : total (f i) (fun k l => (c k l : ℝ)) x ≠ 0 := by
    apply h (i, d)
    refine ⟨a,b,hab,?_⟩
    change (c a b : ℝ) + (c b a : ℝ) ≠ 0
    exact_mod_cast hc'
  exact ⟨h' 0, h' 1, h' 2⟩

/-- Equivalence with the bounded-relation strengthening. -/
theorem iff_noSmallRelations : (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
    ∀ n B : ℕ, ∃ x : Fin n → ℝ², Function.Injective x ∧
      NonTrilinear (Set.range x) ∧
      (∀ Q : Set ℝ², Q ⊆ Set.range x ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      ((Set.range x).Pairwise fun p q => dist p q ∈ Set.range Int.cast) ∧
      NoSmallRelations B x := by
  constructor
  · intro h n B
    obtain ⟨N, hN⟩ := extract_noSmallRelations n B
    obtain ⟨S, hfin, hcard, hs, hcircle, hint⟩ := h (max N 4) (le_max_right ..)
    obtain ⟨x,hx,hsub,hfree⟩ := hN S hfin (hcard.symm ▸ le_max_left N 4) hs
    exact ⟨x, hx, Set.Triplewise.mono hsub hs,
      fun Q hQ => hcircle Q ⟨hQ.1.trans hsub, hQ.2⟩, hint.mono hsub, hfree⟩
  · intro h n _
    obtain ⟨x, hx, hs, hcircle, hint, _⟩ := h n 1
    exact ⟨Set.range x, Set.finite_range x, (Set.ncard_range_of_injective hx).trans (Nat.card_fin n),
      hs, hcircle, hint⟩

end Erdos213
