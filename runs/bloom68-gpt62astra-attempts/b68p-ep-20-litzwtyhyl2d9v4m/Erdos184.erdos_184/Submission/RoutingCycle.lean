import Submission.RoutingLinks
import Submission.RoutingPath

/-! # Closing one path

Shorten a walk in the available graph to a simple connector. Its only red
vertices can be the two ends: a red anchor cannot be incident with a port.
Thus concatenating the red path and the connector gives a simple cycle.
-/
namespace EG184.Routing
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [LinearOrder V] {E : Edges V} {K X : Finset V} {b : ℕ}
variable {c : Classes E K X b} {r : Ports c} {P : PathPartition (inside E r.red)}

/-- A simple list with prescribed endpoints in the graph of `R`. -/
private theorem shorten {R : Edges V} {y x : V} (hne : y ≠ x)
    (hr : (fromEdgeSet (R : Set (Sym2 V))).Reachable y x) :
    ∃ n : List V, (y :: (n ++ [x])).Nodup ∧ pathEdges (y :: (n ++ [x])) ⊆ R := by
  obtain ⟨W,hW⟩ := hr.exists_isPath
  have hlen : 2 ≤ W.support.length := by
    rw [W.length_support]
    have : W.length ≠ 0 := fun h => hne (Walk.eq_of_length_eq_zero h)
    omega
  obtain ⟨a,n,d,he⟩ := layout hlen
  have hh : W.support.head? = some y := (List.head?_eq_some_head W.support_ne_nil).trans (congrArg some W.head_support)
  have hl : W.support.getLast? = some x := (List.getLast?_eq_some_getLast W.support_ne_nil).trans (congrArg some W.getLast_support)
  obtain rfl : a = y := by simpa [he] using hh
  obtain rfl : d = x := Option.some.inj ((List.getLast?_concat (l := a::n) (a := d)).symm.trans
    ((congrArg List.getLast? he.symm).trans hl))
  have hs : pathEdges W.support ⊆ R := edges_from_chain (W.isChain_adj_support.imp (fun _ _ h => ((fromEdgeSet_adj _).mp h).1))
  exact ⟨n,he ▸ hW.support_nodup,he ▸ hs⟩

namespace Reservation
variable (A : Reservation r P)

private theorem available_clear {p : List V} {D : Edges V} : A.available p D ⊆ A.available p ∅ := by
  intro e he
  rcases mem_union.mp he with he | he
  · exact mem_union_left _ he
  · obtain ⟨he,hb⟩ := mem_filter.mp he
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,by simp⟩,hb⟩)

private theorem available_disjoint {p : List V} {D : Edges V} (hd : Disjoint (A.edges p) D) :
    Disjoint (A.available p D) D := by
  apply Finset.disjoint_left.mpr
  intro e he ed
  rcases mem_union.mp he with he | he
  · exact Finset.disjoint_left.mp hd he ed
  · exact (mem_sdiff.mp (mem_filter.mp he).1).2 ed

theorem red_disjoint_available {p : List V} {D : Edges V} : Disjoint (inside E r.red) (A.available p D) := by
  apply Finset.disjoint_left.mpr
  intro e
  induction e using Sym2.ind with | h u v =>
    intro her he
    have hu := (mem_filter.mp her).2 u (Sym2.mem_mk_left ..)
    have hv := (mem_filter.mp her).2 v (Sym2.mem_mk_right ..)
    have hh := A.available_inner (r.covered hu) (r.covered hv) he
    exact (mem_sdiff.mp (port_info (A.sub p hh)).2.1).2 hu

theorem reserved_disjoint {p q : List V} (hp : p ∈ P.paths) (hq : q ∈ P.paths) (hn : p ≠ q)
    {D : Edges V} : Disjoint (A.edges p) (A.available q D) := by
  apply Finset.disjoint_left.mpr
  intro e
  induction e using Sym2.ind with | h u v =>
    intro he hf
    obtain ⟨_,hu,hv⟩ := port_info (A.sub p he)
    exact Finset.disjoint_left.mp (A.disj hp hq hn) he (A.available_inner (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 hf)

/-- A connector uses only the path's ports and links at its anchors. It has
small degree everywhere and closes its path for a cost of one. -/
structure Connector (p : List V) (F : Edges V) : Prop where
  allowed : F ⊆ A.available p ∅
  degree : ∀ v, (nbr F K v).card ≤ 2
  pack : Pack (pathEdges p ∪ F) 1

theorem build_connector (hb : 10000 ≤ b) (h : On E K) {p : List V} (hp : p ∈ P.paths)
    {D : Edges V} (hd : ∀ v ∈ groups c, (nbr D K v).card ≤ (100 + b^405)*2)
    (portsFree : Disjoint (A.edges p) D) : ∃ F : Edges V, A.Connector p F ∧ Disjoint F D := by
  obtain ⟨x,m,y,hl⟩ := layout (P.nontriv p hp)
  have red (v : V) (hv : v ∈ p) : v ∈ r.red := by
    obtain ⟨w,he⟩ := edge_of_vertex (P.nontriv p hp) hv
    exact (mem_filter.mp (red_edges hp he)).2 v (Sym2.mem_mk_left ..)
  have hx : x ∈ r.red := red x (by simp [hl])
  have hy : y ∈ r.red := red y (by simp [hl])
  have hyx : y ≠ x := by
    intro hh
    have hn : (x :: (m ++ [y])).Nodup := hl ▸ P.simple p hp
    exact (List.nodup_cons.mp hn).1 (by simp [hh])
  obtain ⟨n,hn,hsub⟩ := shorten hyx (A.net_reachable hb h hp hl hx hd).symm
  have hlast : p.getLast? = some y := by rw [hl]; exact List.getLast?_concat (l := x::m)
  have hblue (v : V) (hv : v ∈ n) : v ∉ r.red := by
    intro hred
    have hmem : v ∈ y :: (n ++ [x]) := by simp [hv]
    obtain ⟨w,he⟩ := edge_of_vertex (p := y :: (n ++ [x])) (by simp) hmem
    have hend := A.red_anchor hred (A.available_anchor h (r.covered hred) (hsub he))
    obtain ⟨hyn,hns⟩ := List.nodup_cons.mp hn
    rcases hend with hstart | hend
    · have hxe : x = v := by simpa [hl] using hstart
      exact (List.nodup_append.mp hns).2.2 v hv x (by simp) hxe.symm
    · have hye := Option.some.inj (hlast.symm.trans hend)
      exact hyn (List.mem_append_left _ (hye ▸ hv))
  have hne : n ≠ [] := by
    rintro rfl
    have he := hsub (x := s(y,x)) (by simp [pathEdges])
    have he' := A.available_inner (r.covered hy) (r.covered hx) he
    exact (mem_sdiff.mp (port_info (A.sub p he')).2.1).2 hy
  have hnodup : (p ++ n).Nodup := List.nodup_append.mpr ⟨P.simple p hp,
    (List.nodup_cons.mp hn).2.of_append_left, fun v hv w hw he => hblue w hw (he ▸ red v hv)⟩
  have hlen : 3 ≤ (p ++ n).length := by
    rw [List.length_append]
    have := P.nontriv p hp
    have := List.length_pos_iff.mpr hne
    omega
  have hcycle : cycleEdges (p ++ n) = pathEdges p ∪ pathEdges (y :: (n ++ [x])) := by
    rw [hl]
    change pathEdges (((x :: (m ++ [y])) ++ n) ++ [x]) = _
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using split_edges (x::m) y (n ++ [x])
  exact ⟨_,⟨hsub.trans A.available_clear,path_degree hn K,hcycle ▸ Pack.cycle _ hnodup hlen⟩,
    Disjoint.mono_left hsub (A.available_disjoint portsFree)⟩

end Reservation
end EG184.Routing
