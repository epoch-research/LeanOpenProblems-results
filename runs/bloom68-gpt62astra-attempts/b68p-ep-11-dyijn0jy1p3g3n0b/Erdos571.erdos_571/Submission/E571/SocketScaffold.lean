import Submission.E571.Roles
import Submission.E571.SocketWedge

/-! A scaffold carries positions for the roots of the *actual* prefix. Only
its two active leaves and their sockets have prescribed local geometry. -/
noncomputable section
open SimpleGraph Function
open scoped Classical
namespace Erdos571.Upper

/-- `leaf0`, `leaf1` record the full neighbor sets, not just incident edges. -/
structure SocketScaffold (K : Kernel) {X : Type*} [Finite X] (S : SimpleGraph X) (p : K.A → X) where
  tree : S.IsTree
  inj : Injective p
  socket0 : X
  socket1 : X
  leaf0 (x : X) : S.Adj (p K.tip0) x ↔ x = socket0
  leaf1 (x : X) : S.Adj (p K.tip1) x ↔ x = socket1
  different : socket0 ≠ socket1
  fresh0 : socket0 ∉ Set.range p
  fresh1 : socket1 ∉ Set.range p

namespace SocketScaffold
open SocketWedge
variable {K : Kernel} {X : Type*} [Finite X] {S : SimpleGraph X} {p : K.A → X} (T : SocketScaffold K S p)

abbrev RowV (_ : SocketScaffold K S p) := ↥({p K.tip0}ᶜ : Set X)
abbrev rowGraph (_ : SocketScaffold K S p) := S.induce ({p K.tip0}ᶜ : Set X)
abbrev pin : T.RowV := ⟨T.socket0, fun h => T.fresh0 ⟨_,h.symm⟩⟩
abbrev spare : T.RowV := ⟨T.socket1, fun h => T.fresh1 ⟨_,h.symm⟩⟩
abbrev keep (x : {x : K.A // x ≠ K.tip0}) : T.RowV := ⟨p x, fun h => x.prop (T.inj h)⟩

theorem row_isTree : T.rowGraph.IsTree := by
  let _ := Fintype.ofFinite X
  refine ⟨?_,T.tree.isAcyclic.induce _⟩
  apply T.tree.connected.induce_compl_singleton_of_degree_eq_one
  exact degree_eq_one_iff_existsUnique_adj.mpr ⟨_,(T.leaf0 _).mpr rfl,fun y hy => (T.leaf0 y).mp hy⟩

abbrev Grid (s m : ℕ) := Vertex T.pin s m
abbrev grid (s m : ℕ) := graph T.rowGraph T.pin s m
abbrev rowNode (s m : ℕ) (i : Fin s) (x : T.RowV) := node T.pin s m i x
abbrev column (s m : ℕ) (j : Fin m) := col T.pin s m j

def newPos (s : ℕ) : K.JoinVertex s → T.Grid s 0
  | .inl _ => none
  | .inr (i,x) => T.rowNode s 0 i (T.keep x)

theorem newPos_injective (s : ℕ) : Injective (T.newPos s) := by
  have hn (x : {x : K.A // x ≠ K.tip0}) : T.keep x ≠ T.pin := fun h => T.fresh0 ⟨x.val, congrArg Subtype.val h⟩
  rintro (⟨⟩ | ⟨i,x⟩) (⟨⟩ | ⟨j,y⟩) h
  · rfl
  · exact (hn y ((node_eq_none ..).mp h.symm)).elim
  · exact (hn x ((node_eq_none ..).mp h)).elim
  · obtain ⟨he,hh⟩ := (node_eq_node ..).mp h
    obtain rfl := hh.resolve_right (hn x)
    obtain rfl : x = y := Subtype.ext (T.inj (congrArg Subtype.val he))
    rfl

/-- The ordinary row tree (no column leaves) is the successor scaffold. The
second old leaf and socket survive independently in rows zero and one. -/
def next (s : ℕ) (hs : 2 ≤ s) : SocketScaffold (K.join s hs) (T.grid s 0) (T.newPos s) := by
  let i₀ : Fin s := ⟨0,by omega⟩
  let i₁ : Fin s := ⟨1,by omega⟩
  have hs₁ : T.spare ≠ T.pin := fun h => T.different (congrArg Subtype.val h).symm
  have fresh (i : Fin s) : T.rowNode s 0 i T.spare ∉ Set.range (T.newPos s) := by
    rintro ⟨(⟨⟩ | ⟨j,x⟩),he⟩
    · exact hs₁ ((node_eq_none ..).mp he.symm)
    · have h := ((node_eq_node ..).mp he).1
      exact T.fresh1 ⟨x.val,congrArg Subtype.val h⟩
  let t : {x : K.A // x ≠ K.tip0} := ⟨K.tip1,K.tips_ne.symm⟩
  have leaf (i : Fin s) (x : T.Grid s 0) :
      (T.grid s 0).Adj (T.newPos s (K.copyV i K.tip1)) x ↔ x = T.rowNode s 0 i T.spare := by
    rw [show K.copyV i K.tip1 = .inr (i,t) from K.copyV_other i t]
    change (T.grid s 0).Adj (T.rowNode s 0 i (T.keep t)) x ↔ _
    rw [adj_node_iff _ _ _ _ _ (show T.keep t ≠ T.pin from fun h => T.fresh0 ⟨_,congrArg Subtype.val h⟩)]
    constructor
    · rintro ⟨y,hy,rfl⟩
      have he : y = T.spare := Subtype.ext ((T.leaf1 y.val).mp hy)
      rw [he]
    · rintro rfl; exact ⟨_,(T.leaf1 _).mpr rfl,rfl⟩
  exact ⟨isTree _ _ _ _ T.row_isTree,T.newPos_injective s,_,_,leaf i₀,leaf i₁,
    fun he => (show i₀ ≠ i₁ from fun h => Nat.zero_ne_one (congrArg Fin.val h))
      (((node_eq_node ..).mp he).2.resolve_right hs₁),fresh i₀,fresh i₁⟩

/-- One row and one column reproduce the original labelled scaffold. -/
def pickPos (s m : ℕ) (i : Fin s) (j : Fin m) (x : X) : T.Grid s m :=
  if h : x = p K.tip0 then T.column s m j else T.rowNode s m i ⟨x,h⟩

@[simp] theorem pick_tip (s m : ℕ) (i : Fin s) (j : Fin m) :
    T.pickPos s m i j (p K.tip0) = T.column s m j := dif_pos rfl
@[simp] theorem pick_kept (s m : ℕ) (i : Fin s) (j : Fin m) (x : T.RowV) :
    T.pickPos s m i j x.val = T.rowNode s m i x := dif_neg x.prop

/-- This copy is independent of the actual path lengths or flag geometry. -/
def pickCopy (s m : ℕ) (i : Fin s) (j : Fin m) : S.Copy (T.grid s m) where
  toHom := { toFun := T.pickPos s m i j
             map_rel' := by
               intro x y h
               by_cases hx : x = p K.tip0
               · subst x; obtain rfl : y = T.socket0 := (T.leaf0 y).mp h
                 rw [pick_tip,show T.pickPos s m i j T.socket0 = T.rowNode s m i T.pin from T.pick_kept s m i j T.pin, rowNode, node_root]
                 exact (adj_col _ _ _ _ _).symm
               by_cases hy : y = p K.tip0
               · subst y; obtain rfl : x = T.socket0 := (T.leaf0 x).mp h.symm
                 rw [pick_tip,show T.pickPos s m i j T.socket0 = T.rowNode s m i T.pin from T.pick_kept s m i j T.pin, rowNode, node_root]
                 exact adj_col _ _ _ _ _
               rw [pickPos,dif_neg hx,pickPos,dif_neg hy]
               exact (rowCopy T.rowGraph T.pin s m i).toHom.map_adj (show T.rowGraph.Adj ⟨x,hx⟩ ⟨y,hy⟩ from h) }
  injective' := by
    intro x y h
    change T.pickPos s m i j x = T.pickPos s m i j y at h
    by_cases hx : x = p K.tip0 <;> by_cases hy : y = p K.tip0
    · exact hx.trans hy.symm
    · rw [pickPos, dif_pos hx, pickPos, dif_neg hy] at h
      exact (node_ne_col T.pin s m i ⟨y,hy⟩ j h.symm).elim
    · rw [pickPos, dif_neg hx, pickPos, dif_pos hy] at h
      exact (node_ne_col T.pin s m i ⟨x,hx⟩ j h).elim
    · rw [pickPos,dif_neg hx,pickPos,dif_neg hy] at h
      exact congrArg Subtype.val (((node_eq_node ..).mp (show node T.pin s m i ⟨x,hx⟩ = node T.pin s m i ⟨y,hy⟩ from h)).1)

end SocketScaffold
end Erdos571.Upper
