import Submission.E571.Count

/-! A tree of rows, with a common socket and additional one-edge columns.
There is no injectivity requirement on row/column choices in its hom count. -/
noncomputable section
open SimpleGraph Function
open scoped Classical BigOperators
namespace Erdos571.Upper.SocketWedge

variable {X V : Type*} (R : SimpleGraph X) (w : X) (s m : ℕ)

/-- The socket, row-specific positions other than the socket, and columns. -/
abbrev Vertex := Option ((Fin s × {x : X // x ≠ w}) ⊕ Fin m)

abbrev hub : Vertex w s m := none
abbrev col (j : Fin m) : Vertex w s m := some (.inr j)

def node (i : Fin s) (x : X) : Vertex w s m :=
  if h : x = w then none else some (.inl (i, ⟨x,h⟩))

@[simp] theorem node_root (i : Fin s) : node w s m i w = none := dif_pos rfl
@[simp] theorem node_other (i : Fin s) (x : {x : X // x ≠ w}) :
    node w s m i x.val = some (.inl (i,x)) := dif_neg x.prop

@[simp] theorem node_eq_none {i : Fin s} {x : X} : node w s m i x = none ↔ x = w := by
  by_cases h : x = w <;> simp [node,h]

theorem node_eq_node {i j : Fin s} {x y : X} :
    node w s m i x = node w s m j y ↔ x = y ∧ (i = j ∨ x = w) := by
  by_cases hx : x = w <;> by_cases hy : y = w <;> simp_all [node, Subtype.ext_iff, and_comm]
  exact Ne.symm hy

@[simp] theorem node_ne_col (i : Fin s) (x : X) (j : Fin m) : node w s m i x ≠ col w s m j := by
  by_cases hx : x = w <;> simp [node,col,hx]

def graph : SimpleGraph (Vertex w s m) where
  Adj a b := (∃ (i : Fin s) (x y : X), R.Adj x y ∧ node w s m i x = a ∧ node w s m i y = b) ∨
    ∃ j : Fin m, (a = none ∧ b = col w s m j) ∨ (a = col w s m j ∧ b = none)
  symm := ⟨fun {a b} h => by
    rcases h with ⟨i,x,y,h,hx,hy⟩ | ⟨j, h | h⟩
    · exact .inl ⟨i,y,x,h.symm,hy,hx⟩
    · exact .inr ⟨j,.inr h.symm⟩
    · exact .inr ⟨j,.inl h.symm⟩⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨i,x,y,h,hx,hy⟩ | ⟨j, ⟨rfl,h⟩ | ⟨rfl,h⟩⟩
    · exact h.ne ((node_eq_node ..).mp (hx.trans hy.symm)).1
    · contradiction
    · contradiction⟩

theorem adj_col (j : Fin m) : (graph R w s m).Adj none (col w s m j) := .inr ⟨j,.inl ⟨rfl,rfl⟩⟩

def rowCopy (i : Fin s) : R.Copy (graph R w s m) where
  toHom := ⟨node w s m i, fun {x y} h => .inl ⟨i,x,y,h,rfl,rfl⟩⟩
  injective' := fun _ _ h => ((node_eq_node ..).mp h).1

@[simp] theorem rowCopy_apply (i : Fin s) (x : X) : rowCopy R w s m i x = node w s m i x := rfl

/-- The entire star at a non-socket position stays in its row. -/
theorem adj_node_iff (i : Fin s) {x : X} (hx : x ≠ w) (b : Vertex w s m) :
    (graph R w s m).Adj (node w s m i x) b ↔ ∃ y, R.Adj x y ∧ node w s m i y = b := by
  constructor
  · rintro (⟨j,u,v,h,he,rfl⟩ | ⟨l,⟨h,_⟩ | ⟨h,_⟩⟩)
    · obtain ⟨rfl,hi⟩ := (node_eq_node ..).mp he.symm
      obtain rfl := hi.resolve_right hx
      exact ⟨v,h,rfl⟩
    · exact (hx ((node_eq_none ..).mp h)).elim
    · exact (node_ne_col w s m i x l h).elim
  · rintro ⟨y,h,rfl⟩; exact .inl ⟨i,x,y,h,rfl,rfl⟩

/-- Inclusion that forgets no ordinary row positions and uses no columns. -/
def includeRows : (graph R w s 0).Copy (graph R w s m) where
  toHom := {
    toFun := Option.map (Sum.map id Fin.elim0)
    map_rel' := by
      have hn (i : Fin s) (x : X) : Option.map (Sum.map id (Fin.elim0 : Fin 0 → Fin m)) (node w s 0 i x) = node w s m i x := by
        by_cases h : x = w <;> simp [node,h]
      rintro _ _ (⟨i,x,y,h,rfl,rfl⟩ | ⟨j,_⟩)
      · exact .inl ⟨i,x,y,h,(hn i x).symm,(hn i y).symm⟩
      · exact j.elim0 }
  injective' := Option.map_injective (Sum.map_injective.mpr ⟨injective_id,fun (j : Fin 0) => j.elim0⟩)

@[simp] theorem includeRows_hub : includeRows R w s m none = none := rfl
@[simp] theorem includeRows_node (i : Fin s) (x : X) :
    includeRows R w s m (node w s 0 i x) = node w s m i x := by
  by_cases h : x = w <;> simp [includeRows, node,h]

theorem connected (hc : R.Connected) : (graph R w s m).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨none, ?_⟩
  rintro (_| (⟨i,x⟩ | j))
  · rfl
  · have hr := (hc w x.val).map (rowCopy R w s m i).toHom
    change (graph R w s m).Reachable (node w s m i w) (node w s m i x.val) at hr
    simpa only [node_root,node_other] using hr
  · exact (adj_col R w s m j).reachable

section Cardinality
variable [Finite X]

theorem card_vertex : Nat.card (Vertex w s m) = 1 + s * (Nat.card X - 1) + m := by
  classical
  let _ := Fintype.ofFinite X
  have h := Fintype.card_subtype_compl (fun x : X => x = w)
  simp [Vertex, Nat.card_eq_fintype_card, h, Nat.add_comm, Nat.add_left_comm]

theorem isTree (h : R.IsTree) : (graph R w s m).IsTree := by
  have hc := connected R w s m h.connected
  refine isTree_iff_connected_and_card.mpr ⟨hc,le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  let edge : (Fin s × R.edgeSet) ⊕ Fin m → (graph R w s m).edgeSet := Sum.elim
    (fun (i,e) => (rowCopy R w s m i).toHom.mapEdgeSet e)
    (fun j => ⟨s(none,col w s m j),adj_col R w s m j⟩)
  have hs : Surjective edge := by
    rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      change (graph R w s m).Adj a b at he
      rcases he with ⟨i,x,y,h,rfl,rfl⟩ | ⟨j, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact ⟨.inl (i, ⟨s(x,y),h⟩),rfl⟩
      · exact ⟨.inr j,rfl⟩
      · exact ⟨.inr j,Subtype.ext Sym2.eq_swap⟩
  have hb := Nat.card_le_card_of_surjective edge hs
  rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_fin] at hb
  have he := (isTree_iff_connected_and_card.mp h).2
  rw [card_vertex, ← he, Nat.add_sub_cancel]; omega

end Cardinality
section Fill
variable {R w s m} {G : SimpleGraph V}
/-- Rooted rows and single neighbor choices are independent once the socket is fixed. -/
abbrev Row (R : SimpleGraph X) (w : X) (G : SimpleGraph V) (v : V) := {r : R →g G // r w = v}
abbrev Column (G : SimpleGraph V) (v : V) := G.neighborSet v

def fill (v : V) (r : Fin s → Row R w G v) (c : Fin m → Column G v) : graph R w s m →g G where
  toFun
    | none => v
    | some (.inl (i,x)) => (r i).val x.val
    | some (.inr j) => c j
  map_rel' := by
    let f : Vertex w s m → V
      | none => v
      | some (.inl (i,x)) => (r i).val x.val
      | some (.inr j) => c j
    have hn (i : Fin s) (x : X) : f (node w s m i x) = (r i).val x := by
      by_cases hx : x = w
      · subst x; rw [node_root]; exact (r i).prop.symm
      · rw [node,dif_neg hx]
    intro a b h
    change G.Adj (f a) (f b)
    rcases h with ⟨i,x,y,h,rfl,rfl⟩ | ⟨j,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · rw [hn,hn]; exact (r i).val.map_adj h
    · exact (c j).prop
    · exact (c j).prop.symm

@[simp] theorem fill_hub (v : V) (r : Fin s → Row R w G v) (c : Fin m → Column G v) : fill v r c none = v := rfl
@[simp] theorem fill_col (v : V) (r : Fin s → Row R w G v) (c : Fin m → Column G v) (j : Fin m) :
    fill v r c (col w s m j) = (c j).val := rfl
@[simp] theorem fill_node (v : V) (r : Fin s → Row R w G v) (c : Fin m → Column G v) (i : Fin s) (x : X) :
    fill v r c (node w s m i x) = (r i).val x := by
  by_cases hx : x = w
  · subst x; simp [(r i).prop]
  · rw [node,dif_neg hx]; rfl

/-- Exact enumeration, with repetitions, of all the maps of the box tree. -/
def equivHom : ((v : V) × (Fin s → Row R w G v) × (Fin m → Column G v)) ≃ (graph R w s m →g G) where
  toFun := fun ⟨v,r,c⟩ => fill v r c
  invFun q := ⟨q none, fun i => ⟨q.comp (rowCopy R w s m i).toHom,by simp⟩,
    fun j => ⟨q (col w s m j),q.map_adj (adj_col R w s m j)⟩⟩
  left_inv := by
    rintro ⟨v,r,c⟩
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    apply Prod.ext
    · funext i; apply Subtype.ext; ext x; exact fill_node v r c i x
    · rfl
  right_inv := by
    intro q; ext a
    rcases a with _ | (⟨i,x⟩ | j)
    · rfl
    · change q (node w s m i x.val) = _; rw [node_other]
    · rfl
end Fill
end Erdos571.Upper.SocketWedge
