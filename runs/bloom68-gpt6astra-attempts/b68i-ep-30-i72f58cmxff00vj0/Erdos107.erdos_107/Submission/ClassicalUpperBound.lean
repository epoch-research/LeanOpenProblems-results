import Submission.CupCap
import Submission.ClassicalUpperGeometry

/-!
# The classical binomial Erdős–Szekeres upper bound

For `n ≥ 3`, any planar finite set in general position with more than
`choose (2*n-4) (n-2)` points contains a convex `n`-gon, in the actual
`HasConvexNGon` definition from `FormalConjecturesUtil`.

The abstract cup–cap recurrence is combined with an injective shear projection
and the consecutive-to-homogeneous orientation bridge. The shear is used only
for ordering; the resulting convex polygon consists of the original points.

This is the classical binomial upper bound, **not** the conjectured sharp upper
bound `2^(n-2)+1`. This file neither imports nor modifies `Submission.Spec`.
-/

open EuclideanGeometry Erdos107LowerBound Erdos107FiniteExistence

namespace Erdos107ClassicalUpperBound

noncomputable section

/-- The classical cup–cap bound guarantees a convex polygon in every larger
finite general-position planar set. -/
theorem hasConvexNGon_of_card_gt (n : ℕ) (hn : 3 ≤ n) (pts : Finset ℝ²)
    (hcard : (2 * n - 4).choose (n - 2) < pts.card)
    (hpts : NonTrilinear (pts : Set ℝ²)) : HasConvexNGon n pts := by
  classical
  obtain ⟨t, ht⟩ := exists_injective_shear pts
  let x : pts → ℝ := fun a => shear t a.val 0
  have hxinj : Function.Injective x := by
    intro a b h
    exact Subtype.ext (ht a.property b.property h)
  let : LinearOrder pts := LinearOrder.lift' x hxinj
  let C : Erdos107CupCap.Config pts :=
    { Cup3 := fun a b c => 0 < orient a.val b.val c.val
      DecidableCup3 := fun _ _ _ => Classical.propDecidable _ }
  have hsize : ((n - 2) + (n - 2)).choose (n - 2) < (Finset.univ : Finset pts).card := by
    rw [Finset.card_univ, Fintype.card_coe]
    rw [show n - 2 + (n - 2) = 2 * n - 4 by omega]
    exact hcard
  have hchain : C.HasNCap n Finset.univ ∨ C.HasNCup n Finset.univ := by
    have h := C.cap_cup (n - 2) (n - 2) Finset.univ hsize
    simpa only [Nat.sub_add_cancel (show 2 ≤ n by omega)] using h
  have hfinish (l : List pts) (hlen : l.length = n) (hinc : l.IsChain (· < ·))
      (s : ℝ)
      (hc : ∀ i j k : Fin l.length, j.val = i.val + 1 → k.val = j.val + 1 →
        0 < s * orient (l.get i).val (l.get j).val (l.get k).val) :
      HasConvexNGon n pts := by
    let q : Fin l.length → ℝ² := fun i => (l.get i).val
    have hx : StrictMono (fun i => shear t (q i) 0) := by
      intro i j hij
      exact (List.isChain_iff_pairwise.mp hinc).rel_get_of_lt hij
    have hqinj : Function.Injective q := by
      intro i j heq
      exact hx.injective (congrArg (fun p : ℝ² => shear t p 0) heq)
    have hconv : ConvexIndep (Set.range q) :=
      convexIndep_of_consecutive (by omega) q t s hx hc
    refine ⟨Finset.univ.image q, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hqinj, Finset.card_univ, Fintype.card_fin, hlen]
    · intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact (l.get i).property
    · simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hconv
  rcases hchain with ⟨l, ⟨⟨hinc, hturn⟩, hlen⟩, _⟩ | ⟨l, ⟨⟨hinc, hturn⟩, hlen⟩, _⟩
  · apply hfinish l hlen hinc (-1)
    intro i j k hij hjk
    have hnonpos : ¬0 < orient (l.get i).val (l.get j).val (l.get k).val :=
      hturn.rel_get i j k hij hjk
    have hij' : l.get i < l.get j :=
      (List.isChain_iff_pairwise.mp hinc).rel_get_of_lt (by omega)
    have hjk' : l.get j < l.get k :=
      (List.isChain_iff_pairwise.mp hinc).rel_get_of_lt (by omega)
    have hne := orient_ne_zero hpts (l.get i).property (l.get j).property (l.get k).property
      (fun h => (ne_of_lt hij') (Subtype.ext h))
      (fun h => (ne_of_lt hjk') (Subtype.ext h))
      (fun h => (ne_of_lt (hij'.trans hjk')) (Subtype.ext h))
    simp only [neg_one_mul]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hnonpos) hne)
  · apply hfinish l hlen hinc 1
    intro i j k hij hjk
    simpa only [one_mul] using hturn.rel_get i j k hij hjk

/-- The classical binomial upper bound, with the exact cardinality in its usual form. -/
theorem hasConvexNGon_of_card (n : ℕ) (hn : 3 ≤ n) (pts : Finset ℝ²)
    (hcard : pts.card = (2 * n - 4).choose (n - 2) + 1)
    (hpts : NonTrilinear (pts : Set ℝ²)) : HasConvexNGon n pts :=
  hasConvexNGon_of_card_gt n hn pts (by omega) hpts

/-- The corresponding bound on exactly the natural-number infimum used in the
problem specification, without importing that specification or its conjecture. -/
theorem classical_numeric_upper_bound (n : ℕ) (hn : 3 ≤ n) :
    sInf {N : ℕ | ∀ pts : Finset ℝ², pts.card = N →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon n pts} ≤
        (2 * n - 4).choose (n - 2) + 1 :=
  Nat.sInf_le (hasConvexNGon_of_card n hn)

end

end Erdos107ClassicalUpperBound
