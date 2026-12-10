import FormalConjecturesUtil
import Submission.SAT.Geometry
import Submission.SAT.Transfer
import Submission.SAT.Single
import Submission.SAT.Zone0
import Submission.SAT.Zone1
import Submission.SAT.Zone2
import Submission.SAT.Zone3
import Submission.SAT.Zone4
import Submission.SAT.Zone5
import Submission.SAT.Zone6

/-!
# Two finite list-label obstructions

`L p c` means the label `c` occurs at `p`. There is no exactly-one or
maximality hypothesis, and labels need not be given by a decidable predicate.
All coordinates, including those in the gluing and the cutoff, are in `SAT.Patch`.
-/
namespace SAT

/-- Nonempty lists from five labels, of size at least two everywhere on the
18-direction ring, cannot be disjoint along all the nonradial unit edges. -/
theorem single_obstruction (L : Labels) (sites : Covers L) (ringSites : Rich L)
    (edges : Separated L) : False := by
  obtain ⟨L',hc,hr,he,ha⟩ := Encoding.normalized sites ringSites edges
  exact Cert.Single _ (Encoding.single_start hc hr he ha)

/-- Two copies at `h` and `2h`, identifying only their coincident ring slots.
At a slot `(k,j)`, label 4 is present or both labels `a,a+1` are present,
where `a=0` if `4*(j%3)+k<m`, and `a=2` otherwise. -/
theorem double_obstruction (m : Fin 7) (L : Fin 2 → Labels)
    (sites : ∀ t, Covers (L t)) (edges : ∀ t, Separated (L t))
    (glue : Glued L) (rings : Pattern m L) : False := by
  have h := Encoding.double_start m sites edges glue rings
  fin_cases m
  · exact Cert.Zone0 _ h
  · exact Cert.Zone1 _ h
  · exact Cert.Zone2 _ h
  · exact Cert.Zone3 _ h
  · exact Cert.Zone4 _ h
  · exact Cert.Zone5 _ h
  · exact Cert.Zone6 _ h

/-- Finset-valued form: duplicate label occurrences cannot witness richness. -/
theorem single_finset (L : Quad → Finset Color) (sites : ∀ p ∈ V, (L p).Nonempty)
    (rings : ∀ p ∈ U, 1 < (L p).card)
    (edges : ∀ p ∈ V, ∀ q ∈ V, Edge p q → Disjoint (L p) (L q)) : False := by
  apply single_obstruction (fun p c => c ∈ L p) sites
  · intro p hp; obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (rings p hp)
    exact ⟨_,_,hab,ha,hb⟩
  · intro p hp q hq e _ h; exact Finset.disjoint_left.mp (edges p hp q hq e) h

/-- Copy-position adapter: pull a single palette back along the two rotations.
No gluing premise is needed here. `L` may itself include a translation and
any common rotation of the entire configuration. -/
theorem double_positions (m : Fin 7) (L : ℂ → Color → Prop)
    (sites : ∀ t : Fin 2, Covers (fun p => L (eta^(t.val+1)*embed p)))
    (edges : ∀ t : Fin 2, Separated (fun p => L (eta^(t.val+1)*embed p)))
    (rings : Pattern m (fun t p => L (eta^(t.val+1)*embed p))) : False :=
  double_obstruction m _ sites edges (glued_of_positions L) rings

#print axioms single_obstruction
#print axioms double_obstruction
#print axioms double_positions
end SAT
