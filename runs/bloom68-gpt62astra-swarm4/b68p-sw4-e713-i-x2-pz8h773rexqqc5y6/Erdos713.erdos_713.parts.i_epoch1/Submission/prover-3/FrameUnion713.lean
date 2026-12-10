import Submission.FrameSideCount713
import Submission.FrameDiagCount713
import Submission.FrameClosure713

/-!
# Union bound for the failed tests of an ordered quadrangle

A test counts failures only on tuples that passed its prerequisites. Same-kind
comparisons have distinct slots by construction; corner–diagonal comparisons
range over the full product. No disjointness of failure sets is needed.
-/

namespace Erdos713.Stage

open Finset FrameInter
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

private abbrev DistinctPair (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

private abbrev Test := DistinctPair 4 ⊕ DistinctPair 6 ⊕ DistinctPair 3 ⊕ (Fin 4 × Fin 3)

private theorem card_test_le : Fintype.card Test ≤ 73 := by
  have h (n : ℕ) : Fintype.card (DistinctPair n) ≤ n * n := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_subtype_le (fun p : Fin n × Fin n => p.1 ≠ p.2)
  simp only [Test, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  exact Nat.add_le_add (h 4) (Nat.add_le_add (h 6) (Nat.add_le_add_right (h 3) 12))

private def failed (G : SimpleGraph V) : Test → Finset (Quad V)
  | .inl p => bad G (fun _ => True) (fun q => corner q p.val.1) (fun q => corner q p.val.2)
  | .inr (.inl p) => bad G (cgood G) (fun q => side G q p.val.1) (fun q => side G q p.val.2)
  | .inr (.inr (.inl p)) => bad G (fun q => cgood G q ∧ sgood G q)
      (fun q => diag G q p.val.1) (fun q => diag G q p.val.2)
  | .inr (.inr (.inr p)) => bad G (fun q => cgood G q ∧ sgood G q)
      (fun q => corner q p.1) (fun q => diag G q p.2)

private theorem card_failed_le (G : SimpleGraph V) (m : ℕ)
    (D : ∀ v, (G.neighborSet v).ncard ≤ m) : ∀ t : Test, (failed G t).card ≤ bound G m
  | .inl p => corner_count G m D _ _ p.property
  | .inr (.inl p) => side_count G m D _ _ p.property
  | .inr (.inr (.inl p)) => diag_count G m D _ _ p.property
  | .inr (.inr (.inr p)) => cd_count G m D p.1 p.2

private theorem clean_of_no_failure (G : SimpleGraph V) (hP : NonFano.P.Free G) (q : Quad V)
    (h : ∀ t, q ∉ failed G t) : q ∈ cleanFrames G := by
  have hc : cgood G q := by
    intro i j hn
    simpa [failed, bad] using h (.inl ⟨(i, j), hn⟩)
  have hs : sgood G q := by
    intro i j hn
    simpa [failed, bad, hc] using h (.inr (.inl ⟨(i, j), hn⟩))
  have hd : dgood G q := by
    intro i j hn
    simpa [failed, bad, hc, hs] using h (.inr (.inr (.inl ⟨(i, j), hn⟩)))
  have hcd : cdgood G q := by
    intro i j
    simpa [failed, bad, hc, hs] using h (.inr (.inr (.inr (i, j))))
  exact (mem_cleanFrames G).mpr (clean_of_good G hP q hc hs hd hcd)

/-- Every ordered quadrangle is clean or fails a test. There are at most
`4*4 + 6*6 + 3*3 + 4*3 = 73` tests, each costing at most `bound G m`. -/
theorem frames_plus_bound (G : SimpleGraph V) (m : ℕ) (D : ∀ v, (G.neighborSet v).ncard ≤ m)
    (hP : NonFano.P.Free G) : (Fintype.card V)^4 ≤ (cleanFrames G).card + 73 * bound G m := by
  let U := univ.biUnion (failed G)
  have cover : univ ⊆ cleanFrames G ∪ U := by
    intro q _
    apply mem_union.mpr
    by_cases hq : q ∈ U
    · exact Or.inr hq
    · exact Or.inl (clean_of_no_failure G hP q fun t ht =>
        hq (mem_biUnion.mpr ⟨t, mem_univ t, ht⟩))
  have hU : U.card ≤ 73 * bound G m := calc
    _ ≤ ∑ t : Test, (failed G t).card := card_biUnion_le
    _ ≤ ∑ _ : Test, bound G m := sum_le_sum fun t _ => card_failed_le G m D t
    _ = Fintype.card Test * bound G m := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ card_test_le
  calc
    (Fintype.card V)^4 = (univ : Finset (Quad V)).card := by
      simp only [card_univ, Quad, Fintype.card_prod]
      ring
    _ ≤ (cleanFrames G).card + U.card := (card_le_card cover).trans (card_union_le _ _)
    _ ≤ _ := Nat.add_le_add_left hU _

end
end Erdos713.Stage
