import Submission.Upper.IntervalShape

/-! # The represented non-isolated graph really is a tree

`treeGraph` restricts the spanning physical `graph` to the batch roles. It
is connected by the represented paths. Its edges are covered by exactly
`k*z+u` edge slots; connectivity and `card_roles` force equality. -/

namespace Erdos571.Hub.Interval
open Finset SimpleGraph Batch
variable {h k : ℕ} (B : Interval h) {a : Hubs h → ℕ} (hk : 2 ≤ k)

abbrev Vertex := ↥(B.roles (a:=a) hk)
def treeGraph : SimpleGraph (B.Vertex (a:=a) hk) := (B.graph (a:=a) hk).induce (↑(B.roles (a:=a) hk) : Set (Role a k))

private def hubV (i : Hubs h) (hi : i ∈ B.inside) : B.Vertex (a:=a) hk :=
  ⟨hub i,B.hubs_subset_roles hk (B.hub_mem_hubs.mpr hi)⟩
private def posV (w : B.Long a) (j : ℕ) (hj : j ≤ k) : B.Vertex (a:=a) hk := ⟨atPos (B.wire w) j,B.pos_mem hk w hj⟩

private theorem on_link (w : B.Long a) {j : ℕ} (hj : j ≤ k) :
    (B.treeGraph hk).Reachable (B.hubV hk (src (B.wire w)) (B.wire_src w)) (B.posV hk w j hj) := by
  induction j with
  | zero =>
    rw [show B.posV hk w 0 hj = B.hubV hk (src (B.wire w)) (B.wire_src w) from Subtype.ext (atPos_zero _)]
  | succ j ih =>
    apply (ih (by omega)).trans
    exact Adj.reachable (show (B.treeGraph hk).Adj (B.posV hk w j (by omega)) (B.posV hk w (j+1) hj) from
      Or.inl (Or.inr ⟨w,⟨j,hj⟩,rfl,rfl⟩))

theorem connected : (B.treeGraph (a:=a) hk).Connected := by
  let base := B.hubV (a:=a) hk B.l (B.mem_inside.mpr ⟨le_rfl,B.le⟩)
  have hubs (i : Hubs h) (hi : i ∈ B.inside) : (B.treeGraph hk).Reachable base (B.hubV hk i hi) := by
    induction i using Fin.induction with
    | zero =>
      have he : B.l = 0 := le_antisymm (B.mem_inside.mp hi).1 (Fin.zero_le _)
      rw [show B.hubV (a:=a) hk 0 hi = base from Subtype.ext (congrArg hub he.symm)]
    | succ e ih =>
      obtain ⟨hl,hr⟩ := B.mem_inside.mp hi
      by_cases he : e.succ = B.l
      · rw [show B.hubV (a:=a) hk e.succ hi = base from Subtype.ext (congrArg hub he)]
      have hlt := lt_of_le_of_ne hl (Ne.symm he)
      have hle : B.l ≤ e.castSucc := Nat.le_of_lt_succ (show B.l.val < e.val+1 from hlt)
      let c : B.Core := ⟨e.castSucc,B.mem_internal.mpr ⟨hle,Fin.castSucc_lt_succ.trans_le hr⟩⟩
      have ep := B.on_link (a:=a) hk (.inl c) (j:=k) le_rfl
      have tailEq : B.posV hk (.inl c : B.Long a) k le_rfl = B.hubV hk e.succ hi :=
        Subtype.ext (atPos_end _ (by omega))
      exact (ih (B.core_src c)).trans (tailEq ▸ ep)
  have path (w : B.Long a) {j : ℕ} (hj : j ≤ k) := (hubs _ (B.wire_src w)).trans (B.on_link hk w hj)
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨base,?_⟩; rintro ⟨x,hx⟩; obtain ⟨u,rfl⟩ := (B.mem_roles hk).mp hx
  rcases u with (i|t)|i|⟨w,j⟩
  · exact (hubs _ i.property).trans (Adj.reachable (show (B.treeGraph hk).Adj (B.hubV hk i.val i.property) _ from
      Or.inl (Or.inl ⟨i,rfl,rfl⟩)))
  · have eq : B.posV hk (.inr t) k le_rfl = ⟨_,hx⟩ := Subtype.ext (atPos_end (B.wire (.inr t)) (by omega))
    exact eq ▸ path (.inr t) le_rfl
  · exact hubs _ i.property
  · have eq : B.posV hk w (j.val+1) (by omega) = ⟨_,hx⟩ := Subtype.ext (atPos_mid (B.wire w) j)
    exact eq ▸ path w (by omega)

/-- Index an undirected edge once, even though `shape.arm` has two
orientations for each internal link. -/
abbrev EdgeSlot (a : Hubs h → ℕ) (k : ℕ) := B.BH ⊕ (B.Long a × Fin k)

def edgeSlot : B.EdgeSlot a k → (B.graph (a:=a) hk).edgeSet
  | .inl i => ⟨s(hub i.val,B.shortName hk i.val),Or.inl (Or.inl ⟨i,rfl,rfl⟩)⟩
  | .inr (w,j) => ⟨s(atPos (B.wire w) j.val,atPos (B.wire w) (j.val+1)),Or.inl (Or.inr ⟨w,j,rfl,rfl⟩)⟩

theorem edgeSlot_surjective : Function.Surjective (B.edgeSlot (a:=a) hk) := by
  rintro ⟨v,hv⟩; induction v using Sym2.inductionOn with
  | _ x y =>
    change B.drawn hk x y ∨ B.drawn hk y x at hv
    rcases hv with (⟨i,rfl,rfl⟩ | ⟨w,j,rfl,rfl⟩) | (⟨i,rfl,rfl⟩ | ⟨w,j,rfl,rfl⟩)
    · exact ⟨.inl i,Subtype.ext rfl⟩
    · exact ⟨.inr (w,j),Subtype.ext rfl⟩
    · exact ⟨.inl i,Subtype.ext Sym2.eq_swap⟩
    · exact ⟨.inr (w,j),Subtype.ext Sym2.eq_swap⟩

private theorem edges_eq : Nat.card (B.treeGraph (a:=a) hk).edgeSet = k*B.z a+B.u ∧
    Nat.card (B.graph (a:=a) hk).edgeSet = k*B.z a+B.u := by
  let inc := (Copy.induce (B.graph (a:=a) hk) (↑(B.roles (a:=a) hk) : Set _)).mapEdgeSet
  have hi : Nat.card (B.treeGraph (a:=a) hk).edgeSet ≤ Nat.card (B.graph (a:=a) hk).edgeSet :=
    Nat.card_le_card_of_injective inc inc.injective
  have he := Nat.card_le_card_of_surjective _ (B.edgeSlot_surjective (a:=a) hk)
  have hs : Nat.card (B.EdgeSlot a k) = k*B.z a+B.u := by
    simp only [Nat.card_eq_fintype_card,EdgeSlot,Long,BH,Core,TT,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,z,u]; ring
  have hv : Nat.card (B.Vertex (a:=a) hk) = k*B.z a+B.u+1 := by rw [Nat.card_eq_fintype_card,Fintype.card_coe,B.card_roles]
  have hc := (B.connected (a:=a) hk).card_vert_le_card_edgeSet_add_one
  rw [hv] at hc; rw [hs] at he; omega

@[simp] theorem card_graph_edges : Nat.card (B.graph (a:=a) hk).edgeSet = k * B.z a + B.u := (B.edges_eq hk).2
@[simp] theorem card_tree_edges : Nat.card (B.treeGraph (a:=a) hk).edgeSet = k * B.z a + B.u := (B.edges_eq hk).1

theorem edgeSlot_bijective : Function.Bijective (B.edgeSlot (a:=a) hk) := by
  classical
  let _ := Fintype.ofFinite (B.graph (a:=a) hk).edgeSet
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨B.edgeSlot_surjective hk,?_⟩
  rw [← Nat.card_eq_fintype_card (α:=(B.graph (a:=a) hk).edgeSet),B.card_graph_edges]
  simp only [EdgeSlot,Long,BH,Core,TT,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,z,u]; ring

theorem isTree : (B.treeGraph (a:=a) hk).IsTree := by
  apply isTree_iff_connected_and_card.mpr; refine ⟨B.connected hk,?_⟩
  rw [B.card_tree_edges,Nat.card_eq_fintype_card,Fintype.card_coe,B.card_roles]

end Erdos571.Hub.Interval
