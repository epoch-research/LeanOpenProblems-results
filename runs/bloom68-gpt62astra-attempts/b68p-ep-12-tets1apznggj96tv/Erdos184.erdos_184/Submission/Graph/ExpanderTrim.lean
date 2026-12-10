import Submission.Graph.ExpanderFamily
import Submission.Graph.RoutesMany

/-! # One-edge terminal trimming

On each side of a path, leave a low-load terminal alone and move a high-load
terminal across its end edge. The new occurrences at any vertex come from
*distinct* high-load vertices since the original paths are edge-disjoint.
Paths with fewer than four vertices can be paid for directly.
-/

namespace CyclePartition.Expander

open Finset Routes

/-- A path and the bank reserved for its return. -/
structure Segment where
  bank : Vertices
  x : ℕ
  m : List ℕ
  y : ℕ

def Segment.verts (p : Segment) := p.x :: (p.m ++ [p.y])
def Segment.edges (p : Segment) := pathEdges p.verts

def Segment.req (R : Edges) (Q : Vertices) (p : Segment) : Request :=
  ⟨p.y, p.x, R, Q ∩ p.bank⟩

/-- Before trimming expose two edges, one at each end of a long path. -/
structure Wire where
  bank : Vertices
  a : ℕ
  b : ℕ
  m : List ℕ
  c : ℕ
  d : ℕ

def Wire.verts (p : Wire) := p.a :: p.b :: (p.m ++ [p.c,p.d])
def Wire.edges (p : Wire) := pathEdges p.verts
def Wire.left (p : Wire) := (p.a,p.b)
def Wire.right (p : Wire) := (p.d,p.c)

def pick (H : Vertices) (z : ℕ × ℕ) := if z.1 ∈ H then z.2 else z.1

def Wire.trim (H J : Vertices) (p : Wire) : Segment where
  bank := p.bank
  x := pick H p.left
  y := pick J p.right
  m := (if p.a ∈ H then [] else [p.b]) ++ p.m ++ (if p.d ∈ J then [] else [p.c])

theorem Wire.ends (p : Wire) (H J : Vertices) : p.verts =
    (if p.a ∈ H then [p.a] else []) ++
    ((p.trim H J).verts ++ (if p.d ∈ J then [p.d] else [])) := by
  by_cases ha : p.a ∈ H <;> by_cases hd : p.d ∈ J <;>
    simp [Wire.verts, Wire.trim, Segment.verts, pick, Wire.left, Wire.right, ha, hd, List.append_assoc]

@[simp] private theorem edge_left (a b : ℕ) (p : List ℕ) :
    pathEdges (a :: b :: p) = insert s(a,b) (pathEdges (b :: p)) := by simp [pathEdges]

@[simp] private theorem edge_right (b : ℕ) (p : List ℕ) (c d : ℕ) :
    pathEdges (b :: (p ++ [c,d])) = insert s(c,d) (pathEdges (b :: (p ++ [c]))) := by
  simpa [pathEdges, union_comm] using edges_glue (b :: p) c [d]

theorem Wire.edges_trim (p : Wire) (H J : Vertices) : p.edges = (p.trim H J).edges ∪
    ((if p.a ∈ H then {s(p.a,p.b)} else ∅) ∪ (if p.d ∈ J then {s(p.c,p.d)} else ∅)) := by
  by_cases ha : p.a ∈ H <;> by_cases hd : p.d ∈ J <;>
    ext e <;> simp [Wire.edges, Wire.verts, Wire.trim, Segment.edges, Segment.verts, Wire.left,
      Wire.right, pick, ha, hd, List.append_assoc, or_left_comm, or_assoc, or_comm]

theorem Wire.trim_sub (H J : Vertices) (p : Wire) : (p.trim H J).edges ⊆ p.edges := by
  rw [p.edges_trim H J]; exact subset_union_left

theorem Wire.trim_miss (H J : Vertices) (p : Wire) : (p.edges \ (p.trim H J).edges).card ≤ 2 := by
  refine (card_le_card (t := {s(p.a,p.b), s(p.c,p.d)}) ?_).trans card_le_two
  rw [p.edges_trim H J]
  intro e he
  have hx := (mem_union.mp (mem_sdiff.mp he).1).resolve_left (mem_sdiff.mp he).2
  by_cases ha : p.a ∈ H <;> by_cases hd : p.d ∈ J <;> simp_all

theorem Wire.edge_left_mem (p : Wire) : s(p.left.1,p.left.2) ∈ p.edges := by
  simp [Wire.edges, Wire.verts, Wire.left]

theorem Wire.edge_right_mem (p : Wire) : s(p.right.1,p.right.2) ∈ p.edges := by
  simp [Wire.edges, Wire.verts, Wire.right, Sym2.eq_swap (a := p.d) (b := p.c)]

private theorem count_pick_bound (H : Vertices) (v : ℕ) (l : List (ℕ × ℕ)) :
    (l.map (pick H)).count v ≤ (if v ∈ H then 0 else (l.map Prod.fst).count v) +
      (l.filter fun p => decide (p.1 ∈ H ∧ p.2 = v)).length := by
  induction l with
  | nil => simp
  | cons z l ih =>
    by_cases hz : z.1 ∈ H <;> by_cases hv : v ∈ H <;> by_cases ha : z.1 = v <;>
      by_cases hb : z.2 = v <;>
      simp_all [pick] <;> omega

/-- Select between two candidate terminals per occurrence. Distinct ordered
end pairs suffice. The threshold only requires `length ≤ k²`. -/
theorem choose_terminals (l : List (ℕ × ℕ)) (hn : l.Nodup) {k : ℕ} (hk : 0 < k)
    (hl : l.length ≤ k*k) : ∃ H : Vertices, ∀ v, (l.map (pick H)).count v ≤ 2*k := by
  classical
  let A := l.map Prod.fst
  let H := A.toFinset.filter fun v => k < A.count v
  have hcost : H.card * k ≤ A.length := calc
    H.card * k = ∑ _v ∈ H, k := by simp
    _ ≤ ∑ v ∈ H, A.count v := sum_le_sum fun _ h => (mem_filter.mp h).2.le
    _ ≤ ∑ v ∈ A.toFinset, A.count v := sum_le_sum_of_subset (filter_subset ..)
    _ = _ := by simp
  have hsize : H.card ≤ k := Nat.le_of_mul_le_mul_right (hcost.trans (by simpa [A] using hl)) hk
  refine ⟨H, fun v => ?_⟩
  have hstay : (if v ∈ H then 0 else A.count v) ≤ k := by
    split_ifs with hv
    · omega
    · by_contra! h
      exact hv (mem_filter.mpr ⟨List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega)), h⟩)
  let M := l.filter fun p => decide (p.1 ∈ H ∧ p.2 = v)
  have hsub : M.toFinset ⊆ H ×ˢ {v} := by
    intro p hp
    obtain ⟨_, h⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    obtain ⟨h₁,h₂⟩ := of_decide_eq_true h
    exact mem_product.mpr ⟨h₁, mem_singleton.mpr h₂⟩
  have hmove : M.length ≤ H.card := by
    have hnd : M.Nodup := hn.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    simpa only [card_product, card_singleton, mul_one] using card_le_card hsub
  have h := count_pick_bound H v l
  change _ ≤ (if v ∈ H then 0 else A.count v) + M.length at h
  omega

private theorem nodup_side {ws : List Wire} (hd : ws.Pairwise fun p q => Disjoint p.edges q.edges)
    (f : Wire → ℕ × ℕ) (hf : ∀ p : Wire, s((f p).1, (f p).2) ∈ p.edges) : (ws.map f).Nodup := by
  apply List.pairwise_map.mpr
  apply hd.imp
  intro p q hd he
  have hx := hf p
  rw [he] at hx
  exact disjoint_left.mp hd hx (hf q)

private theorem load_eq (ss : List Segment) (Q : Vertices) (R : Edges) (v : ℕ) :
    terminalLoad (ss.map (Segment.req R Q)) v = (ss.map Segment.x).count v + (ss.map Segment.y).count v := by
  induction ss with
  | nil => simp [terminalLoad]
  | cons p ps ih =>
    change ([p.y,p.x] ++ _).count v = _
    rw [List.count_append]
    change [p.y,p.x].count v + terminalLoad (ps.map (Segment.req R Q)) v = _
    rw [ih]
    simp only [List.count_cons, List.count_nil, List.map_cons]; omega

/-- One simultaneous trim on the two sides. Short paths were already set
aside. The thresholds are selected for the full family, regardless of banks. -/
theorem trim_family {ws : List Wire} {E : Edges} {j k : ℕ} (h : Cover Wire.edges E ws j)
    (hk : 0 < k) (hl : ws.length ≤ k*k) : ∃ H J : Vertices,
      Cover Segment.edges E (ws.map (Wire.trim H J)) (j + 2*ws.length) ∧
      ∀ (Q : Vertices) (R : Edges) v,
        terminalLoad ((ws.map (Wire.trim H J)).map (Segment.req R Q)) v ≤ 4*k := by
  obtain ⟨H,hH⟩ := choose_terminals (ws.map Wire.left) (nodup_side h.disj _ Wire.edge_left_mem) hk
    (by simpa using hl)
  obtain ⟨J,hJ⟩ := choose_terminals (ws.map Wire.right) (nodup_side h.disj _ Wire.edge_right_mem) hk
    (by simpa using hl)
  refine ⟨H,J,h.trim _ (Wire.trim H J) 2 (Wire.trim_sub H J) (Wire.trim_miss H J), fun Q R v => ?_⟩
  rw [load_eq]
  have h₁ : ((ws.map (Wire.trim H J)).map Segment.x).count v ≤ 2*k := by
    simpa only [List.map_map, Function.comp_def, Wire.trim] using hH v
  have h₂ : ((ws.map (Wire.trim H J)).map Segment.y).count v ≤ 2*k := by
    simpa only [List.map_map, Function.comp_def, Wire.trim] using hJ v
  omega

end CyclePartition.Expander
