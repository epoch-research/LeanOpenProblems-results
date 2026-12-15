import Submission.Erdos672FourCubicSUnitBase
/-!
# Finite table of all reduced monomial relations

This is the unrestricted-degree-class companion to the finite table used
in the polynomial-abc obstruction.  Once polynomial abc bounds the three
reduced monomials by degree 3, evaluating a relation at four rational points
restricts the sorted exponent-vector indices to this list of 15 triples.
The table itself is kernel checked; no conclusion about global mixed-profile
points is asserted here.
-/
namespace Erdos672FourCubicSUnitAllRelations
open Erdos672FourCubicSUnitBase
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem all_reduced_relations_table (i j k : Fin 35) :
    i.val < j.val → j.val < k.val → disjoint i.val j.val k.val →
    detZero i.val j.val k.val 1 → detZero i.val j.val k.val 3 →
    (i.val,j.val,k.val) ∈ ([(0,1,4),(0,1,10),(0,1,20),(0,4,10),
      (0,4,20),(0,7,11),(0,10,20),(0,13,21),(0,16,23),
      (1,4,10),(1,4,20),(1,10,20),(2,4,16),(4,10,20),(7,10,30)] :
        List (ℕ × ℕ × ℕ)) := by
  revert i j k
  decide

#print axioms all_reduced_relations_table

end Erdos672FourCubicSUnitAllRelations
