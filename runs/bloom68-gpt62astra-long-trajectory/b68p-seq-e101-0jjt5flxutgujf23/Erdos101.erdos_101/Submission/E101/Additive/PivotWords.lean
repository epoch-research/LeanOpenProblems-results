import Submission.E101.Additive.PivotPhysical

/-! Independent combinatorial checks linking the address tables to the
five displacements and the first-two-sites convention in the finite test. -/
namespace E101.Terminal.Pivot
open Role
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Cartesian displacements of one corner, before forming any packet key. -/
def corner (z : ℝ) (f : Factor) (d : Fin 3) : ℝ × ℝ :=
  if d=0 then (0,0) else match f.val with
  | 0 => if d=1 then (-1,1) else (-z,1)
  | 1 => if d=1 then (z,-z) else (z,-1)
  | 2 => if d=1 then (z,0) else (0,1)
  | _ => if d=1 then (1,0) else (0,1)

theorem corner_tags (p : Point ℝ) (f : Factor) (d : Fin 3) :
    (p.eval (tag A f d).val,p.eval (tag B f d).val) = corner p.z f d := by
  fin_cases f <;> fin_cases d <;> rfl

theorem physical_site (p : Point ℝ) (i : Cell) :
    let c f := corner p.z f (digit (word i) f)
    p.eval (x i) = p.s + ∑ f, (c f).1 * p.h f ∧ p.eval (y i) = p.t + ∑ f, (c f).2 * p.h f := by
  intro c
  simp [x,y,level,levelAt,sum5,phi,key_slot,Fin.sum_univ_succ,c,← corner_tags,Point.eval,start]
  constructor <;> ring

theorem word_enumeration : List.ofFn word = (List.range 243).filter passes := by
  rw [← trimmed_words]; decide +kernel

theorem axes_identify_cell : Function.Injective (fun i : Cell => (slot A i,slot B i)) :=
  List.nodup_ofFn.mp (by decide +kernel)

theorem distinct_sites {p : Point ℝ} (h : Regular p) : Function.Injective (fun i => (p.eval (x i),p.eval (y i))) := by
  intro i j e; exact axes_identify_cell (Prod.ext (h.levels A (congrArg Prod.fst e)) (h.levels B (congrArg Prod.snd e)))

def fiber (b : Bool) (j : Slot (out b)) := (List.finRange 225).filter fun i => slot (out b) i = j

def testsOn (b : Bool) := (List.finRange (out b).count).flatMap fun j =>
  match fiber b j with
  | u::v::rest => rest.map fun w => (b,u,v,w)
  | _ => []

theorem exact_triples : List.ofFn triple = testsOn false ++ testsOn true := by decide +kernel

end E101.Terminal.Pivot
