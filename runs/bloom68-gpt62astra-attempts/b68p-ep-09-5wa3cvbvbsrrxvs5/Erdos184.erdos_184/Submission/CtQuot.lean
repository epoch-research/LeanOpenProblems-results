import Submission.CtShell
import Submission.CtPairData

/-! The physical skeleton of the simple quotient. Its edges have an injective lift, disjoint
from the paired wedges. The collapsed label exists even when all its incident rows are empty. -/
namespace EG.Ct
open SimpleGraph Finset
open scoped Classical
noncomputable section

structure Board (V : Type) [Fintype V] where
  F : SimpleGraph V
  B : Finset V
  P : Finset B
  base : B
  M : ℝ
  tiles : Batching (low B (links F B) P) B.card M

namespace Board
variable {V : Type} [Fintype V] (Z : Board V)

abbrev keep := (univ \ Z.B) ∪ Z.P.map (emb Z.B)
abbrev Lab := Option Z.keep
abbrev W := (Σ k, Fin (Z.tiles.n k))

@[simp] theorem mem_keep_low (a : Z.B) : (a.val ∈ Z.keep) ↔ a ∈ Z.P := by
  simp [keep,emb,a.property]

theorem mem_keep_ext {y : V} (hy : y ∉ Z.B) : y ∈ Z.keep := mem_union_left _ (by simp [hy])

theorem card_lab : Fintype.card Z.Lab = Fintype.card V - Z.B.card + Z.P.card + 1 := by
  rw [Fintype.card_option,Fintype.card_coe,card_union_of_disjoint,card_map,card_sdiff_of_subset (subset_univ _),card_univ]
  apply Finset.disjoint_left.mpr
  intro x hx hy; obtain ⟨a,_,rfl⟩ := mem_map.mp hy
  exact (mem_sdiff.mp hx).2 a.property

def proj (x : V) : Z.Lab := if h : x ∈ Z.keep then some ⟨x,h⟩ else none

@[simp] theorem proj_keep (x : Z.keep) : Z.proj x = some x := by simp [proj,x.property]

def has (y : V) : Prop := ∃ a : Z.B, (a,y) ∈ Z.tiles.rem

def port (y : V) := if h : Z.has y then h.choose else Z.base

theorem port_mem {y} (h : Z.has y) : (Z.port y,y) ∈ Z.tiles.rem := by
  simpa only [port,dif_pos h] using h.choose_spec

theorem port_eq {a : Z.B} {y : V} (h : (a,y) ∈ Z.tiles.rem) : Z.port y = a :=
  congrArg Prod.fst (Z.tiles.rem_inj (Z.port_mem ⟨a,h⟩) h rfl)

theorem low_info {a : Z.B} {y : V} (h : (a,y) ∈ low Z.B (links Z.F Z.B) Z.P) :
    a ∉ Z.P ∧ y ∉ Z.B ∧ Z.F.Adj a y := ⟨(mem_filter.mp h).2,mem_links.mp (mem_filter.mp h).1⟩

theorem has_info {y} (h : Z.has y) : Z.port y ∉ Z.P ∧ y ∉ Z.B ∧ Z.F.Adj (Z.port y) y :=
  Z.low_info (Z.tiles.rem_sub (Z.port_mem h))

def qadj : Z.Lab → Z.Lab → Prop
  | some x,some y => Z.F.Adj x.val y.val ∧ ¬ (x.val ∈ Z.B ∧ y.val ∈ Z.B)
  | some x,none => Z.has x.val
  | none,some y => Z.has y.val
  | none,none => False

def Q : SimpleGraph Z.Lab where
  Adj := Z.qadj
  symm.symm := by rintro (_|x) (_|y) h <;> first | exact h | exact ⟨h.1.symm,fun hh => h.2 hh.symm⟩
  loopless.irrefl := by rintro (_|x) h; exact h; exact h.1.ne rfl

def foot : Z.Lab → Z.Lab → V
  | some x,_ => x.val
  | none,some y => Z.port y.val
  | none,none => Z.base

@[simp] theorem foot_some (x : Z.keep) (y : Z.Lab) : Z.foot (some x) y = x.val := rfl

theorem step {x y} (h : Z.Q.Adj x y) : Z.F.Adj (Z.foot x y) (Z.foot y x) := by
  cases x <;> cases y
  · exact h.elim
  · exact (Z.has_info h).2.2
  · exact (Z.has_info h).2.2.symm
  · exact h.1

theorem step_ext {x y} (h : Z.Q.Adj x y) : ¬ (Z.foot x y ∈ Z.B ∧ Z.foot y x ∈ Z.B) := by
  cases x <;> cases y
  · exact h.elim
  · exact fun hh => (Z.has_info h).2.1 hh.2
  · exact fun hh => (Z.has_info h).2.1 hh.1
  · exact h.2

theorem proj_foot {x y} (h : Z.Q.Adj x y) : Z.proj (Z.foot x y) = x := by
  cases x with
  | some x => exact Z.proj_keep x
  | none =>
    cases y with
    | none => exact h.elim
    | some y => simp [foot,proj,(Z.has_info h).1]

def repr : Sym2 Z.Lab → Sym2 V := Sym2.lift ⟨fun x y => s(Z.foot x y,Z.foot y x),fun _ _ => Sym2.eq_swap⟩

@[simp] theorem repr_mk (x y : Z.Lab) : Z.repr s(x,y) = s(Z.foot x y,Z.foot y x) := rfl

theorem project_repr {e : Sym2 Z.Lab} (he : e ∈ Z.Q.edgeSet) : Sym2.map Z.proj (Z.repr e) = e := by
  induction e using Sym2.ind with
  | h x y => change s(Z.proj (Z.foot x y),Z.proj (Z.foot y x)) = _
             rw [Z.proj_foot he,Z.proj_foot (Z.Q.adj_symm he)]

theorem repr_inj : Z.Q.edgeSet.InjOn Z.repr := fun _ hx _ hy hh => by
  simpa only [Z.project_repr hx,Z.project_repr hy] using congrArg (Sym2.map Z.proj) hh

def link (w : Z.W) (t : Bool) := (Z.tiles.tip w.1 w.2 t,Z.tiles.mid w.1 w.2)
def wedge (w : Z.W) (t : Bool) := s((Z.link w t).1.val,(Z.link w t).2)

theorem link_mem (w : Z.W) (t : Bool) : Z.link w t ∈ low Z.B (links Z.F Z.B) Z.P ∧ Z.link w t ∉ Z.tiles.rem :=
  (Z.tiles.spec (Z.link w t)).2 ⟨w.1,w.2,t,rfl⟩

theorem wedge_info (w : Z.W) (t : Bool) : (Z.link w t).1 ∉ Z.P ∧ (Z.link w t).2 ∉ Z.B ∧ Z.F.Adj (Z.link w t).1 (Z.link w t).2 := Z.low_info (Z.link_mem w t).1

theorem wedge_inj : Function.Injective (fun wt : Z.W × Bool => Z.wedge wt.1 wt.2) := by
  intro ⟨w,t⟩ ⟨w',t'⟩ he
  rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,_⟩
  · exact Z.tiles.link_inj (Prod.ext (Subtype.ext hx) hy)
  · exact ((Z.wedge_info w' t').2.1 (hx ▸ (Z.link w t).1.property)).elim

theorem repr_ne_wedge {e} (he : e ∈ Z.Q.edgeSet) (w : Z.W) (t : Bool) : Z.repr e ≠ Z.wedge w t := by
  let a := (Z.link w t).1
  let y := (Z.link w t).2
  have hw := Z.wedge_info w t
  have notK : a.val ∉ Z.keep := fun hh => hw.1 ((Z.mem_keep_low a).1 hh)
  let yy : Z.keep := ⟨y,Z.mem_keep_ext hw.2.1⟩
  have pr : Sym2.map Z.proj (Z.wedge w t) = s(none,some yy) := by
    change s(Z.proj a.val,Z.proj yy.val) = _
    rw [Z.proj_keep,proj,dif_neg notK]
  intro h
  have eq := (Z.project_repr he).symm.trans ((congrArg (Sym2.map Z.proj) h).trans pr)
  subst e
  rcases Sym2.eq_iff.mp h with ⟨hx,_⟩ | ⟨hx,_⟩
  · have hh : Z.port y = a := Subtype.ext hx
    apply (Z.link_mem w t).2
    change (a,y) ∈ Z.tiles.rem
    rw [← hh]; exact Z.port_mem he
  · exact hw.2.1 (hx ▸ (Z.port y).property)

/-- Every nonterminal physical edge occurs on the quotient or in a wedge. -/
theorem boundary_cover {x y : V} (h : Z.F.Adj x y) (ex : ¬ (x ∈ Z.B ∧ y ∈ Z.B)) :
    (∃ e ∈ Z.Q.edgeSet, Z.repr e = s(x,y)) ∨ ∃ w t, Z.wedge w t = s(x,y) := by
  have atLow (a : Z.B) (o : V) (ha : a ∉ Z.P) (ho : o ∉ Z.B) (had : Z.F.Adj a o) :
      (∃ e ∈ Z.Q.edgeSet, Z.repr e = s(a.val,o)) ∨ ∃ w t, Z.wedge w t = s(a.val,o) := by
    have lowMem : (a,o) ∈ low Z.B (links Z.F Z.B) Z.P := mem_filter.mpr ⟨mem_links.mpr ⟨ho,had⟩,ha⟩
    by_cases hr : (a,o) ∈ Z.tiles.rem
    · let u : Z.keep := ⟨o,Z.mem_keep_ext ho⟩
      refine Or.inl ⟨s(none,some u),⟨a,hr⟩,?_⟩
      change s((Z.port o).val,o) = _
      rw [Z.port_eq hr]
    · obtain ⟨k,i,t,eq⟩ := (Z.tiles.spec _).1 ⟨lowMem,hr⟩
      exact Or.inr ⟨⟨k,i⟩,t,congrArg (fun e : Z.B × V => s(e.1.val,e.2)) eq⟩
  by_cases hx : x ∈ Z.keep
  · by_cases hy : y ∈ Z.keep
    · exact Or.inl ⟨s(some ⟨x,hx⟩,some ⟨y,hy⟩),⟨h,ex⟩,rfl⟩
    · have hyB : y ∈ Z.B := by_contra fun hn => hy (Z.mem_keep_ext hn)
      rw [Sym2.eq_swap (a := x) (b := y)]
      exact atLow ⟨y,hyB⟩ x (fun hh => hy ((Z.mem_keep_low _).2 hh)) (fun hn => ex ⟨hn,hyB⟩) h.symm
  · have hxB : x ∈ Z.B := by_contra fun hn => hx (Z.mem_keep_ext hn)
    exact atLow ⟨x,hxB⟩ y (fun hh => hx ((Z.mem_keep_low _).2 hh)) (fun hn => ex ⟨hxB,hn⟩) h

end Board
end
end EG.Ct
