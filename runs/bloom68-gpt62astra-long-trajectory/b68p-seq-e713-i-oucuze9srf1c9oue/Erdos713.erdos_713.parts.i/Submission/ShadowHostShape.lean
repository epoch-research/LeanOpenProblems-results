import Submission.ShadowMarkedShape
import Submission.ShadowHostPaths

/-! Indexing of the open six-side lift and the ordinary split flag. `QRole`
contains all 42 old labels, including the two short closing joins. -/
namespace Shadow713.Host
open Marked LinearRemoval SimpleGraph Function Finset
noncomputable section
abbrev OpenRole := Header ⊕ (Fin 6 × Packet)
abbrev QRole := OpenRole ⊕ Fin 3
abbrev AllRole := QRole ⊕ Fin 3

def entry (i : Fin 7) : OpenRole := .inl (rt i)
def radial (i : Fin 7) : OpenRole := .inl (rd i)
def pole : OpenRole := .inl top
def side (i : Fin 6) (j : Packet) : OpenRole := .inr (i,j)

structure OpenLift {V : Type*} (G : SimpleGraph V) (x : Fin 7 → V) where
  label : OpenRole → V
  inj : Injective label
  ent : ∀ i, label (entry i) = x i
  ray : ∀ i, G.Adj (label (entry i)) (label (radial i)) ∧ G.Adj (label pole) (label (radial i))
  rod : ∀ i j, G.Adj (label (entry (sideRows i j))) (label (side i (some j))) ∧ G.Adj (label (side i none)) (label (side i (some j)))

private def old (i : OpenRole) : AllRole := .inl (.inl i)
private def close (i : Fin 3) : AllRole := .inl (.inr i)
private def detour (i : Fin 3) : AllRole := .inr i
private def branch : Fin 16 → AllRole :=
  ![old (entry 0),old (entry 1),old (entry 2),old (entry 3),old (entry 4),old (entry 5),old (entry 6),old (side 0 none),old (side 1 none),old (side 2 none),old (side 3 none),old (side 4 none),old (side 5 none),close 0,old pole,detour 1]
private def middle : Fin 29 → AllRole :=
  ![old (side 0 (some 0)),old (side 0 (some 1)),old (side 0 (some 2)),old (side 1 (some 0)),old (side 1 (some 1)),old (side 1 (some 2)),old (side 2 (some 0)),old (side 2 (some 1)),old (side 2 (some 2)),old (side 3 (some 0)),old (side 3 (some 1)),old (side 3 (some 2)),old (side 4 (some 0)),old (side 4 (some 1)),old (side 4 (some 2)),old (side 5 (some 0)),old (side 5 (some 1)),old (side 5 (some 2)),close 1,close 2,detour 0,old (radial 0),old (radial 1),old (radial 2),old (radial 3),old (radial 4),old (radial 5),old (radial 6),detour 2]
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 8192
private theorem branch_inj : Injective branch := by decide
private theorem middle_inj : Injective middle := by decide
private theorem indices_apart : ∀ i j, branch i ≠ middle j := by decide

/-- The final detour goes `c 0 - h - z - m - x 6`, i.e. the first
new middle is at slot 20 and the last at slot 28. -/
theorem OpenLift.complete {V : Type*} {G : SimpleGraph V} {x : Fin 7 → V}
    (F : OpenLift G x) (c : Fin 3 → V) (hc : Injective (Sum.elim F.label c))
    (hu : G.Adj (x 4) (c 1) ∧ G.Adj (c 0) (c 1))
    (hv : G.Adj (x 5) (c 2) ∧ G.Adj (c 0) (c 2)) {h z m : V}
    (P : Path4 G (c 0) h z m (x 6)) (fresh : ∀ i : QRole, Sum.elim F.label c i ≠ h ∧
      Sum.elim F.label c i ≠ z ∧ Sum.elim F.label c i ≠ m) : J ⊑ G := by
  obtain ⟨e,f,g,j,_,_,_,hm,_,_⟩ := P
  let t : Fin 3 → V := ![h,z,m]
  have ht : Injective t := by
    dsimp only [t]; simp only [Matrix.vecCons,Fin.cons_injective_iff]
    simp [f.ne,hm,g.ne,Function.Injective,eq_iff_true_of_subsingleton]
  let lab := Sum.elim (Sum.elim F.label c) t
  have hi : Injective lab := hc.sumElim ht (by intro i a; fin_cases a; exacts [(fresh i).1,(fresh i).2.1,(fresh i).2.2])
  refine contains_iff.mpr ⟨lab ∘ branch,lab ∘ middle,hi.comp branch_inj,hi.comp middle_inj,
    fun i j ↦ hi.ne (indices_apart i j),?_⟩
  intro s; fin_cases s
  · exact F.rod 0 0
  · exact F.rod 0 1
  · exact F.rod 0 2
  · exact F.rod 1 0
  · exact F.rod 1 1
  · exact F.rod 1 2
  · exact F.rod 2 0
  · exact F.rod 2 1
  · exact F.rod 2 2
  · exact F.rod 3 0
  · exact F.rod 3 1
  · exact F.rod 3 2
  · exact F.rod 4 0
  · exact F.rod 4 1
  · exact F.rod 4 2
  · exact F.rod 5 0
  · exact F.rod 5 1
  · exact F.rod 5 2
  · change G.Adj (F.label (entry 4)) (c 1) ∧ _; rwa [F.ent]
  · change G.Adj (F.label (entry 5)) (c 2) ∧ _; rwa [F.ent]
  · exact ⟨f.symm,e⟩
  · exact F.ray 0
  · exact F.ray 1
  · exact F.ray 2
  · exact F.ray 3
  · exact F.ray 4
  · exact F.ray 5
  · exact F.ray 6
  · change G.Adj (F.label (entry 6)) m ∧ _; rw [F.ent]; exact ⟨j.symm,g⟩

end
end Shadow713.Host
