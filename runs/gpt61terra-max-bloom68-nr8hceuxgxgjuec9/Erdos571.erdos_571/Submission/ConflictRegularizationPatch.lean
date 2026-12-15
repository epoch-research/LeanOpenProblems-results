import Submission.ConflictRegularizationCover

/-!
# A dense induced patch when many edges meet a small set

If more than half the edges meet a nonempty set of `a` support vertices,
then one can cover the support with small blocks and find an induced patch
on at most `2a` vertices with at least an `a/(4m)` fraction of the edges,
where `m` is the support size.  This is the key deterministic step for
removing very high degree vertices without losing normalized density.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictRegularization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A support enumeration has the canonical support cardinality. -/
theorem card_support_toFinset (G : SimpleGraph V) :
    G.support.toFinset.card = supportCount G := by
  classical
  have h := Set.toFinset_card G.support
  unfold supportCount
  convert! h using 1

/-- Find a small patch containing a definite fraction of all the edges
when fewer than half the edges avoid the exceptional set. -/
theorem exists_dense_patch (G : SimpleGraph V) (A : Finset V)
    (hA : A ⊆ G.support.toFinset) (ha : 0 < A.card)
    (hloss : 2 * edgeCount (restrictGraph G (G.support.toFinset \ A)) < edgeCount G) :
    ∃ T : Finset V, T.card ≤ 2*A.card ∧
      edgeCount G * A.card < 4 * supportCount G * edgeCount (restrictGraph G T) := by
  classical
  let S := G.support.toFinset
  let a := A.card
  have hSa : a ≤ S.card := Finset.card_le_card hA
  obtain ⟨r,B,hr,hB,hcover⟩ := exists_bounded_block_cover S a ha hSa
  have hSpos : 0 < S.card := lt_of_lt_of_le ha hSa
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hSpos
  obtain ⟨i,hi⟩ := hcover v hv
  letI : Nonempty (Fin r) := ⟨i⟩
  let f (j : Fin r) := edgeCount (restrictGraph G (A ∪ B j))
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (univ : Finset (Fin r)) f Finset.univ_nonempty
  have hG := edges_le_complement_add_patches G S A r B (f j)
    (by intro x hx; change x ∈ G.support.toFinset; exact Set.mem_toFinset.mpr hx) hcover
    (by intro x; exact hj x (Finset.mem_univ _))
  have hedges : edgeCount G < 2*r*f j := by
    dsimp only [S] at hG
    nlinarith
  have hprod : edgeCount G * a < 4*S.card*f j := by
    calc
      edgeCount G * a < (2*r*f j)*a := Nat.mul_lt_mul_of_pos_right hedges ha
      _ = 2*(r*a)*f j := by ring
      _ ≤ 2*(2*S.card)*f j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hr)
      _ = 4*S.card*f j := by ring
  refine ⟨A ∪ B j, ?_, ?_⟩
  · calc
      (A ∪ B j).card ≤ A.card + (B j).card := Finset.card_union_le _ _
      _ ≤ a + a := Nat.add_le_add_left (hB j) _
      _ = 2*A.card := by dsimp [a]; omega
  · simpa only [a, S, card_support_toFinset, f] using hprod

end E571ConflictRegularization
