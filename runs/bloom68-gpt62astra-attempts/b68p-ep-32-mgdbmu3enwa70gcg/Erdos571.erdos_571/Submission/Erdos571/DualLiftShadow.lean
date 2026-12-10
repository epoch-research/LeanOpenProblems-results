import Submission.Erdos571.DualLiftRep

/-! The terminal shadow has only vertices occurring in retained windows.
Its edge labels use disjoint tags for physical interiors and ambient marks. -/
namespace E571Work.Dual.Lift
open Finset Function
noncomputable section
open scoped Classical
variable {V M : Type} {s b B L : ℕ} {H : Host V M} {P Q : V}

variable (Y : Finset (Window V s))

def leftSet : Finset V := Y.image Window.left
def rightSet : Finset V := Y.image Window.right
abbrev Term := ↥(leftSet Y) ⊕ ↥(rightSet Y)

def ground : Term Y → V := Sum.elim Subtype.val Subtype.val
def part : Term Y → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

def Joined (x y : V) := ∃ p ∈ Y, Window.left p = x ∧ Window.right p = y

/-- The default is never read at an edge. Both orientations of an edge use
exactly the same representative. -/
def witness (x y : V) : Window V s := if h : Joined Y x y then h.choose else fun _ ↦ x

lemma witness_spec {x y : V} (h : Joined Y x y) : witness Y x y ∈ Y ∧
    Window.left (witness Y x y) = x ∧ Window.right (witness Y x y) = y := by
  simpa only [witness,dif_pos h] using h.choose_spec

def shadowAdj : Term Y → Term Y → Prop
  | .inl x, .inr y => Joined Y x y
  | .inr y, .inl x => Joined Y x y
  | _, _ => False

def shadowMarks (H : Host V M) : Term Y → Term Y → Finset (V ⊕ M)
  | .inl x, .inr y => Window.coreMarks H (witness Y x y)
  | .inr y, .inl x => Window.coreMarks H (witness Y x y)
  | _, _ => ∅

def shadow (H : Host V M) : Host (Term Y) (V ⊕ M) where
  G := { Adj := shadowAdj Y
         symm := ⟨by rintro (x|y) (x'|y') h <;> exact h⟩
         loopless := ⟨by rintro (x|y) <;> exact id⟩ }
  side := part Y
  proper := by rintro (x|y) (x'|y') h <;> first | exact h.elim | exact Bool.false_ne_true | exact Ne.symm Bool.false_ne_true
  marks := shadowMarks Y H
  symm := by rintro (x|y) (x'|y') <;> rfl

/-- Oriented lookup, as read by an old side-preserving fit. -/
lemma shadow_oriented {z t : Term Y} (hz : (shadow Y H).side z = false)
    (ht : (shadow Y H).side t = true) (ha : (shadow Y H).G.Adj z t) :
    Joined Y (ground Y z) (ground Y t) ∧
      (shadow Y H).marks z t = Window.coreMarks H (witness Y (ground Y z) (ground Y t)) := by
  cases z <;> cases t <;> first | exact ⟨ha,rfl⟩ | contradiction

/-- Terminal order bound; no unused neighbours or isolated host vertices are
adjoined to either terminal class. -/
lemma shadow_order [Fintype V] (hY : Cut H P Q L Y) :
    Fintype.card (Term Y) ≤ H.G.degree P + H.G.degree Q := by
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
  apply Nat.add_le_add <;> apply card_le_card
  · intro x hx; obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (H.G.mem_neighborFinset ..).mpr (leftAdj hY hp)
  · intro x hx; obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (H.G.mem_neighborFinset ..).mpr (rightAdj hY hp)

/-- Distinct representatives give distinct unordered shadow edges: the tags
rule out a transposed collision. -/
lemma shadow_edges (H : Host V M)
    (hi : Set.InjOn (terminals (s := s) (V := V)) (Y : Set (Window V s))) :
    Y.card ≤ Nat.card (shadow Y H).G.edgeSet := by
  let l (p : Y) : leftSet Y := ⟨Window.left p.val,mem_image_of_mem _ p.property⟩
  let r (p : Y) : rightSet Y := ⟨Window.right p.val,mem_image_of_mem _ p.property⟩
  let f (p : Y) : (shadow Y H).G.edgeSet :=
    ⟨s(Sum.inl (l p),Sum.inr (r p)),(shadow Y H).G.mem_edgeSet.mpr ⟨p.val,p.property,rfl,rfl⟩⟩
  have inj : Injective f := by
    intro p q he
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨hl,hr⟩|⟨hl,_⟩
    · exact Subtype.ext (hi p.property q.property (Prod.ext
        (congrArg Subtype.val (Sum.inl.inj hl)) (congrArg Subtype.val (Sum.inr.inj hr))))
    · cases hl
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective f inj

private lemma mem_load (t : Window V s → V) {p : Window V s} {x : V} {c : V ⊕ M}
    (hp : p ∈ Y) (hx : t p = x) (hm : c ∈ Window.coreMarks H p) :
    p ∈ Y.filter (fun w ↦ t w = x ∧ c ∈ Window.coreMarks H w) := mem_filter.mpr ⟨hp,hx,hm⟩

/-- A star fibre injects into the cut's corresponding load filter: a window
remembers the opposite terminal. This works for *both* kinds of shadow mark. -/
lemma shadow_bounded [Fintype V] (hb : Bounded H b B) (hY : Cut H P Q L Y) :
    Bounded (shadow Y H) (s+(s+1)*b) L := by
  let : DecidableEq (V ⊕ M) := Classical.typeDecidableEq _
  have size {x y} (hj : Joined Y x y) : (Window.coreMarks H (witness Y x y)).card ≤ s+(s+1)*b := by
    rw [← central_bag]; exact Large.bag_size hb (central_good (hY.good _ (witness_spec Y hj).1)).1
  constructor
  · rintro (x|y) (x'|y') h <;> first | exact size h | exact h.elim
  · rintro (x|y) c
    · apply le_trans _ (hY.loadL x c)
      apply card_le_card_of_injOn (fun t ↦ witness Y x (ground Y t))
      · rintro (z|t) ht <;> obtain ⟨ha,hm⟩ := (mem_filter.mp ht).2
        · exact ha.elim
        · have hw := witness_spec Y ha; exact mem_load Y Window.left hw.1 hw.2.1 hm
      · rintro (z|t) ht (z'|t') ht' he <;> have ha := (mem_filter.mp ht).2.1 <;> have ha' := (mem_filter.mp ht').2.1
        all_goals first | exact ha.elim | exact ha'.elim | skip
        exact congrArg Sum.inr (Subtype.ext (((witness_spec Y ha).2.2).symm.trans
          ((congrArg Window.right he).trans (witness_spec Y ha').2.2)))
    · apply le_trans _ (hY.loadR y c)
      apply card_le_card_of_injOn (fun t ↦ witness Y (ground Y t) y)
      · rintro (t|z) ht <;> obtain ⟨ha,hm⟩ := (mem_filter.mp ht).2
        · have hw := witness_spec Y ha; exact mem_load Y Window.right hw.1 hw.2.2 hm
        · exact ha.elim
      · rintro (t|z) ht (t'|z') ht' he <;> have ha := (mem_filter.mp ht).2.1 <;> have ha' := (mem_filter.mp ht').2.1
        all_goals first | exact ha.elim | exact ha'.elim | skip
        exact congrArg Sum.inl (Subtype.ext (((witness_spec Y ha).2.1).symm.trans
          ((congrArg Window.left he).trans (witness_spec Y ha').2.1)))

end
end E571Work.Dual.Lift
