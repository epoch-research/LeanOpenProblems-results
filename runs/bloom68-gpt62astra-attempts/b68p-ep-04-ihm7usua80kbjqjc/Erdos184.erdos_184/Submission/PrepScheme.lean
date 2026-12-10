import Submission.Base

/-! Interface for following an edge routing that strictly shrinks intervals. -/

namespace EG.Prep
open Function SimpleGraph Finset
variable {V I : Type*}

def Start (r : I → I → Prop) (i : I) := ∀ j, ¬ r j i
def Stop (r : I → I → Prop) (i : I) := ∀ j, ¬ r i j

open scoped Classical in
/-- Each edge is directed and given a containing box. At a turn the box shrinks,
losing the vertex just departed. Bounds refer only to the unrouted ports. -/
structure Routing [Fintype V] (G : SimpleGraph V) (U : Finset V) (I : Type*) [Fintype I] where
  d : I → G.Dart
  inj : Injective (fun i => (d i).edge)
  cover : univ.image (fun i => (d i).edge) = inside G U
  step : I → I → Prop
  next_unique : ∀ {i j k}, step i j → step i k → j = k
  prev_unique : ∀ {i j k}, step i k → step j k → i = j
  link : ∀ {i j}, step i j → (d i).snd = (d j).fst
  box : I → Finset V
  inU : ∀ i, box i ⊆ U
  fst_mem : ∀ i, (d i).fst ∈ box i
  snd_mem : ∀ i, (d i).snd ∈ box i
  nest : ∀ {i j}, step i j → box j ⊆ box i ∧ (d i).fst ∉ box j
  start_bound : ∀ v, (univ.filter fun i => Start step i ∧ (d i).fst = v).card ≤ 8
  stop_bound : ∀ v, (univ.filter fun i => Stop step i ∧ (d i).snd = v).card ≤ 8

end EG.Prep
