import Submission.JobDefs

/-! A return itinerary has one stop per visited core, and optional exterior
midpoints on the links between successive stops. -/

namespace EG184.Routing
variable {V I : Type*}

structure Halt (I V : Type*) where
  idx : I
  enter : V
  exit : V
  middle : Option V

def linkOf (h k : Halt I V) : List V := h.exit :: (h.middle.toList ++ [k.enter])

def taggedLinks : List (Halt I V) → List ((I × I) × List V)
  | h :: k :: l => ((h.idx,k.idx),linkOf h k) :: taggedLinks (k :: l)
  | _ => []

def linkWords (r : List (Halt I V)) : Multiset (List V) := ((taggedLinks r).map Prod.snd : List _)

structure Journey [Fintype I] (C : I → Finset V) (lab : V → Label)
    (cp : Colored V) (r : List (Halt I V)) : Prop where
  nonempty : r ≠ []
  distinct : (r.map Halt.idx).Nodup
  beginAt : (r.map Halt.enter).head? = cp.2.getLast?
  endAt : (r.map Halt.exit).getLast? = cp.2.head?
  in_core : ∀ h ∈ r, h.enter ∈ C h.idx ∧ h.exit ∈ C h.idx
  outside : ∀ z ∈ r.filterMap Halt.middle, z ∉ scope C
  middles : (r.filterMap Halt.middle).Nodup
  colored : ∀ p ∈ linkWords r, ∀ z ∈ p, lab z = (cp.1,false)
  nonroute : ∀ h ∈ r, lab h.enter ≠ (cp.1,true) ∧ lab h.exit ≠ (cp.1,true)

end EG184.Routing
