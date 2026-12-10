import Submission.E713.PortDRCFlag

/-! # Injective copies of flagged patterns

`drcFlagGraph hub root` is the pin graph with reference sorts `H`, `L`, private flags
indexed by `J`, and exactly six extra, internally disjoint, three-edge paths on
each flag.  The bound below is uniform in finite hosts and in all such incidence
patterns with the indicated cardinalities and three required lines per hub.
-/

open Finset SimpleGraph
open scoped Classical BigOperators
noncomputable section
namespace E713.Port

/-- Positions in one 16-vertex private block. -/
inductive DRCSlot where
  | z | a | b | c | i (t : Fin 6) | j (t : Fin 6)
  deriving DecidableEq

private def drcSlots : List DRCSlot :=
  [.z,.a,.b,.c] ++ List.ofFn DRCSlot.i ++ List.ofFn DRCSlot.j

private theorem mem_drcSlots (s : DRCSlot) : s ∈ drcSlots := by
  cases s <;> simp [drcSlots] <;> rename_i t <;> fin_cases t <;> decide

namespace Whole
variable {V : Type*} {G : SimpleGraph V} {x y : V} {W : Finset V}

/-- Enumerate the sixteen private labels of a whole certificate by role. -/
def drcAt (w : Whole (G := G) x y W) : DRCSlot → V
  | .z => w.z | .a => w.a | .b => w.b | .c => w.c | .i t => w.f t | .j t => w.g t

private theorem drcAt_map (w : Whole (G := G) x y W) : drcSlots.map w.drcAt = w.drcList := by
  simp [drcSlots, drcList, drcAt]

theorem drcAt_injective (w : Whole (G := G) x y W) : Function.Injective w.drcAt := by
  have h : (drcSlots.map w.drcAt).Nodup := w.drcAt_map ▸ w.nodup
  exact fun s t => List.inj_on_of_nodup_map h (mem_drcSlots s) (mem_drcSlots t)

theorem drcAt_mem (w : Whole (G := G) x y W) (s : DRCSlot) : w.drcAt s ∈ w.drcFoot :=
  List.mem_toFinset.mpr (w.drcAt_map ▸ List.mem_map_of_mem (f := w.drcAt) (mem_drcSlots s))

end Whole

abbrev DRCNode (H L J : Type*) := (H ⊕ L) ⊕ J × DRCSlot

variable {H L J V : Type*}
abbrev drcHub (h : H) : DRCNode H L J := .inl (.inl h)
abbrev drcRoot (l : L) : DRCNode H L J := .inl (.inr l)
abbrev drcPin (k : J) (t : DRCSlot) : DRCNode H L J := .inr (k,t)

/-- All the directed edge templates before symmetrizing. -/
inductive DRCRule (hub : J → H) (root : J → L) : DRCNode H L J → DRCNode H L J → Prop where
  | xz (k : J) : DRCRule hub root (drcRoot (root k)) (drcPin k .z)
  | za (k : J) : DRCRule hub root (drcPin k .z) (drcPin k .a)
  | zb (k : J) : DRCRule hub root (drcPin k .z) (drcPin k .b)
  | ya (k : J) : DRCRule hub root (drcHub (hub k)) (drcPin k .a)
  | yb (k : J) : DRCRule hub root (drcHub (hub k)) (drcPin k .b)
  | ac (k : J) : DRCRule hub root (drcPin k .a) (drcPin k .c)
  | bi (k : J) (t : Fin 6) : DRCRule hub root (drcPin k .b) (drcPin k (.i t))
  | ij (k : J) (t : Fin 6) : DRCRule hub root (drcPin k (.i t)) (drcPin k (.j t))
  | jc (k : J) (t : Fin 6) : DRCRule hub root (drcPin k (.j t)) (drcPin k .c)

/-- The pin graph, parameterized by the endpoints of its flags. -/
def drcFlagGraph (hub : J → H) (root : J → L) : SimpleGraph (DRCNode H L J) :=
  fromRel (DRCRule hub root)

namespace DRCPlacement
variable [Fintype H] [Fintype L] {hub : J → H} {root : J → L} {G : SimpleGraph V}

def eval (p : DRCPlacement hub root G) : DRCNode H L J → V :=
  Sum.elim (Sum.elim p.y p.x) (fun w => (p.w w.1).drcAt w.2)

theorem eval_injective (p : DRCPlacement hub root G) : Function.Injective p.eval := by
  classical
  refine Sum.elim_injective.mpr ⟨p.refs_inj, ?_, ?_⟩
  · rintro ⟨k,s⟩ ⟨k',s'⟩ he
    change (p.w k).drcAt s = (p.w k').drcAt s' at he
    by_cases e : k = k'
    · subst k'; exact Prod.ext rfl ((p.w k).drcAt_injective he)
    · exact False.elim ((disjoint_left.mp (p.private_private e))
        ((p.w k).drcAt_mem s) (he ▸ (p.w k').drcAt_mem s'))
  · rintro a ⟨k,s⟩ he
    exact (disjoint_left.mp (p.private_ref k)) ((p.w k).drcAt_mem s)
      (he ▸ mem_image_of_mem (Sum.elim p.y p.x) (mem_univ a))

theorem eval_rule (p : DRCPlacement hub root G) {u v : DRCNode H L J}
    (e : DRCRule hub root u v) : G.Adj (p.eval u) (p.eval v) := by
  cases e with
  | xz k => exact (p.w k).xz
  | za k => exact (p.w k).za
  | zb k => exact (p.w k).zb
  | ya k => exact (p.w k).ya
  | yb k => exact (p.w k).yb
  | ac k => exact (p.w k).ac
  | bi k t => exact ((p.w k).paths t).1
  | ij k t => exact ((p.w k).paths t).2.1
  | jc k t => exact ((p.w k).paths t).2.2

/-- An actual ordinary (not necessarily induced) injective graph copy. -/
def copy (p : DRCPlacement hub root G) : (drcFlagGraph hub root).Copy G :=
  ⟨⟨p.eval, fun {_ _} he => he.2.elim p.eval_rule (fun e => (p.eval_rule e).symm)⟩,
    p.eval_injective⟩

end DRCPlacement

/-- Uniform `O(n^(5/3))` bound from freeness of the finite pin pattern, with
all graph-level assumptions explicit.  No regularity or codegree conditions. -/
theorem arcCount_le_of_drcFlagGraph_free [Fintype H] [Fintype L] [Fintype J] [Fintype V]
    (hub : J → H) (root : J → L) (hH : Fintype.card H ≤ 8) (hL : Fintype.card L ≤ 7)
    (hJ : Fintype.card J ≤ 22) (roots : H → Fin 3 → L)
    (hroots : ∀ j, ∃ i, roots (hub j) i = root j)
    (G : SimpleGraph V) (hF : (drcFlagGraph hub root).Free G) :
    (arcCount G : ℝ) ≤ 16 * (Fintype.card V : ℝ)^(5/3 : ℝ) := by
  apply drcCount_le (Arc G)
  intro hr
  obtain ⟨p⟩ := drc_place_flags hub root hH hL hJ roots hroots G hr
  exact hF ⟨p.copy⟩

end E713.Port
