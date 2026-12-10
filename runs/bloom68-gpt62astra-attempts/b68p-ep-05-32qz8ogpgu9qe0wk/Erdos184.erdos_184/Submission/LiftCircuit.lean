import Submission.LiftPay
import Submission.EndRotation

/-! Expand a simple closed sequence of hubs. Each step traverses its
entire (possibly reversed) physical path, with one spoke at each end. -/
namespace EG184.Lifting
open Finset Kernel

variable {P : Segs} {labels : Family} {lab ok : ℕ → Block} {t : ℕ}

def Arc.middle (e : Arc) : List ℕ := if e.back then e.seg.mid.reverse else e.seg.mid
def Arc.nodes (e : Arc) : List ℕ := e.src :: (e.middle ++ [e.dst])

private lemma nodes_oriented (e : Arc) : e.nodes = if e.back then e.seg.vs.reverse else e.seg.vs := by
  cases e with | mk p b => cases b <;> simp [Arc.nodes,Arc.src,Arc.dst,Arc.middle,Path.vs]
lemma Arc.mem_nodes (e : Arc) {x : ℕ} : x ∈ e.nodes ↔ x ∈ e.seg.vs := by
  rw [nodes_oriented]; split <;> simp
lemma Arc.simple_nodes (e : Arc) : e.nodes.Nodup := by
  rw [nodes_oriented]; split <;> simpa using (show e.seg.vs.Nodup from e.seg.simple)
lemma Arc.ends_ne (e : Arc) : e.src ≠ e.dst := fun eq => e.simple_nodes.notMem (by simp [eq])
private lemma oriented_edges (e : Arc) : walkE e.src (e.middle ++ [e.dst]) = e.seg.edges := by
  change pathEdges e.nodes = pathEdges e.seg.vs
  rw [nodes_oriented]; split
  · change (EndRot.edgeBag _).toFinset = (EndRot.edgeBag _).toFinset
    rw [EndRot.edgeBag_reverse]
  · rfl

private def pairAt (f : ℕ → Arc) (h : ℕ → ℕ) (i : ℕ) : Spokes :=
  {((f i).src,h i), ((f i).dst,h (i+1))}
private def wires (f : ℕ → Arc) (h : ℕ → ℕ) (n : ℕ) : Spokes := (range n).biUnion (pairAt f h)
private def rows (f : ℕ → Arc) (h : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun i => h i :: (f i).nodes

private lemma mem_pair {f : ℕ → Arc} {h : ℕ → ℕ} {i : ℕ} {z : ℕ × ℕ} :
    z ∈ pairAt f h i ↔ z = ((f i).src,h i) ∨ z = ((f i).dst,h (i+1)) := by simp [pairAt]
private lemma end_of_pair {f : ℕ → Arc} {h : ℕ → ℕ} {i : ℕ} {z : ℕ × ℕ} (hz : z ∈ pairAt f h i) :
    z.1 ∈ (f i).seg.ends := by
  rcases mem_pair.mp hz with rfl | rfl; exacts [(f i).src_mem,(f i).dst_mem]

private lemma tile (f : ℕ → Arc) (h : ℕ → ℕ) (i : ℕ) :
    walkE (h i) ((f i).nodes ++ [h (i+1)]) = (f i).seg.edges ∪ spokeE (pairAt f h i) := by
  let e := f i
  have hedge : walkE (h i) e.nodes = insert s(h i,e.src) e.seg.edges := by
    rw [Arc.nodes,walk_cons,oriented_edges]
  have hend : finish (h i) e.nodes = e.dst := finish_snoc ..
  rw [walk_snoc, hend, hedge]
  ext z; simp only [pairAt,spokeE,image_insert,image_singleton,mem_union,mem_insert,mem_singleton]
  rw [Sym2.eq_swap (a := h i) (b := e.src)]; change _ ↔ z ∈ e.seg.edges ∨ z = s(e.src,h i) ∨ z = s(e.dst,h (i+1)); tauto

private lemma cut_list (xs : List ℕ) (a : ℕ) (ys : List ℕ) :
    pathEdges (xs ++ a::ys) = pathEdges (xs ++ [a]) ∪ walkE a ys := by
  cases xs with
  | nil => simp [pathEdges]
  | cons x xs => exact walk_cut x xs a ys

/-- Exact edge equality, so the cycle pays all selected body edges and no
extra edge besides the witnesses' spokes. -/
private lemma sweep (f : ℕ → Arc) (h : ℕ → ℕ) (n : ℕ) :
    pathEdges (rows f h n ++ [h n]) = pathBody (ids f n) ∪ spokeE (wires f h n) := by
  classical
  induction n with
  | zero => simp [rows,pathEdges,pathBody,ids,spokeE,wires]
  | succ n ih =>
    have hr : rows f h (n+1) = rows f h n ++ h n :: (f n).nodes := by
      simp [rows,List.range_succ]
    have hi : pathBody (ids f (n+1)) = (f n).seg.edges ∪ pathBody (ids f n) := by
      simp [ids,range_add_one,pathBody]
    have hw : spokeE (wires f h (n+1)) = spokeE (pairAt f h n) ∪ spokeE (wires f h n) := by
      simp [wires,range_add_one,spokeE,image_union]
    rw [hr,List.append_assoc,List.cons_append,cut_list,ih,tile,hi,hw]; ac_rfl

/-- The abstract physical circuit lemma. Hubs are vertex-simple up to the
closing equality; using a hub in two different circuits is fine. -/
theorem pay_loop (D : ClassData P labels lab ok t) (f : ℕ → Arc) (h : ℕ → ℕ) (n : ℕ)
    (hn : 0 < n) (hc : h n = h 0) (hm : ∀ i < n, (f i).seg ∈ P)
    (hf : ∀ i, i < n → ∀ j, j < n → (f i).seg = (f j).seg → i = j)
    (hh : ∀ i, i < n → ∀ j, j < n → h i = h j → i = j)
    (hp : ∀ i < n, h i ∈ ok (f i).src ∧ h (i+1) ∈ ok (f i).dst) : Bill (ids f n) ok 1 := by
  classical
  have outside {i : ℕ} (hi : i < n) : h i ∉ footOf P :=
    D.outside (in_ends (hm i hi) (f i).src_mem) (hp i hi).1
  have phys {i x : ℕ} (hi : i < n) (hx : x ∈ (f i).nodes) : x ∈ footOf P :=
    in_foot (hm i hi) ((f i).mem_nodes.mp hx)
  refine ⟨wires f h n,?_,?_,Pay.circ ?_⟩
  · intro z hz; obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    have hig := mem_range.mp hi
    refine ⟨in_ends (mem_ids.mpr ⟨i,hig,rfl⟩) (end_of_pair hz),?_⟩
    rcases mem_pair.mp hz with rfl | rfl; exacts [(hp i hig).1,(hp i hig).2]
  · intro x hx y hy eq
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx; obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
    have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
    have hx' := on_segment (end_of_pair hx); have hy' := on_segment (end_of_pair hy)
    have hseg := D.same_seg (hm i hi') (hm j hj') hx' (eq ▸ hy')
    obtain rfl := hf i hi' j hj' hseg
    rcases mem_pair.mp hx with rfl | rfl <;> rcases mem_pair.mp hy with rfl | rfl
    exacts [rfl,((f i).ends_ne eq).elim,((f i).ends_ne eq.symm).elim,rfl]
  · have nd : (rows f h n).Nodup := by
      apply List.nodup_flatMap.mpr
      refine ⟨?_,List.nodup_range.imp_of_mem ?_⟩
      · intro i hir; have hi := List.mem_range.mp hir
        exact List.nodup_cons.mpr ⟨fun hm => outside hi (phys hi hm),(f i).simple_nodes⟩
      · intro i j hir hjr hij x hx hx'
        have hi := List.mem_range.mp hir; have hj := List.mem_range.mp hjr
        rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hx' with eq | hx'
        · exact hij (hh i hi j hj eq)
        · exact outside hi (phys hj hx')
        · exact outside hj (eq ▸ phys hi hx)
        · exact hij (hf i hi j hj (D.same_seg (hm i hi) (hm j hj) ((f i).mem_nodes.mp hx) ((f j).mem_nodes.mp hx')))
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let rest := ((List.range m).map Nat.succ).flatMap fun i => h i :: (f i).nodes
    have hrows : rows f h (m+1) = h 0 :: ((f 0).nodes ++ rest) := by
      simp only [rows,List.range_succ_eq_map,List.flatMap_cons,List.cons_append,rest]
    refine ⟨h 0,(f 0).nodes ++ rest,hrows ▸ nd,?_,?_⟩
    · simp [Arc.nodes]; omega
    · rw [← sweep,hrows,hc]; rfl

end EG184.Lifting
