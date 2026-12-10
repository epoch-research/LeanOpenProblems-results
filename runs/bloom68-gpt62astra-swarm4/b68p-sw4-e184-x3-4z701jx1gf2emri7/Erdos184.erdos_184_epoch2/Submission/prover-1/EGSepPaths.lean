import Submission.EGExtractDefs

/-!
# Paths for the bounded-circumference separator

The current DFS vertex is `v`; the older ancestors are listed from nearest to farthest.
Inside a connected set we can return to `v` without meeting any older ancestor. An edge
from the set to a far ancestor would therefore complete a long *simple* cycle.
-/

namespace Erdos184.EG.Separator

variable {V : Type*}

/-- Adjacency in the edge language used by `Short`. -/
abbrev Adj (E : Edges V) (x y : V) : Prop := s(x, y) ∈ E

theorem adj_symm {E : Edges V} {x y : V} (h : Adj E x y) : Adj E y x := by
  change s(y, x) ∈ E
  rwa [← Sym2.eq_swap (a := x) (b := y)]

/-- Internally simple paths between every two vertices of a domain. -/
def Joined (E : Edges V) (C : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∃ t : List V,
    (x :: t).getLast? = some y ∧ (x :: t).Nodup ∧ (x :: t).IsChain (Adj E) ∧
    ∀ z ∈ x :: t, z ∈ C

private theorem walkEdges_subset {E : Edges V} (p : List V) (hp : p.IsChain (Adj E)) :
    walkEdges p ⊆ E := by
  classical
  induction p using List.twoStepInduction with
  | nil => simp [walkEdges]
  | singleton x => simp [walkEdges]
  | cons_cons x y t _ ih =>
    have htail := ih y hp.tail
    simpa only [walkEdges, List.tail_cons, List.zip_cons_cons, List.map_cons,
      List.toFinset_cons, Finset.insert_subset_iff] using And.intro hp.rel htail

/-- A neighbor on the ancestor path belongs to its first `k` entries. -/
theorem neighbor_mem_take {C : Finset V} {E : Edges V} {k : ℕ} (hk : 2 ≤ k)
    (hshort : Short E k) (hconn : Joined E C) {v x y : V} (hv : v ∈ C)
    (hx : x ∈ C) (hxy : Adj E x y) {p : List V} (hy : y ∈ p) (hnd : p.Nodup)
    (hc : (v :: p).IsChain (Adj E)) (hd : ∀ z ∈ p, z ∉ C) : y ∈ p.take k := by
  classical
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hy
  obtain ⟨t, hlast, htnd, htc, htC⟩ := hconn x hx v hv
  have hpc : (v :: (a ++ [y])).IsChain (Adj E) := (List.isChain_cons_split.mp hc).1
  have hpn : (a ++ [y]).Nodup := List.Nodup.of_append_left (l₂ := b) (by simpa using hnd)
  have hcycleN : ((x :: t) ++ (a ++ [y])).Nodup := by
    apply htnd.append hpn
    apply List.disjoint_left.mpr
    intro z hz hz'
    have hz'' : z ∈ (a ++ [y]) ++ b := List.mem_append.mpr (.inl hz')
    exact hd z (by simpa only [List.append_assoc, List.singleton_append] using hz'') (htC z hz)
  have hpath : ((x :: t) ++ (a ++ [y])).IsChain (Adj E) := by
    apply htc.append hpc.tail
    intro w hw z hz
    rw [hlast] at hw
    obtain rfl : v = w := Option.mem_some_iff.mp hw
    exact hpc.rel_head? hz
  have hcycleE : cycleEdges ((x :: t) ++ (a ++ [y])) ⊆ E := by
    apply walkEdges_subset
    have hone : (((x :: t) ++ (a ++ [y])).take 1) = [x] := rfl
    rw [hone]
    apply hpath.append (.singleton _)
    intro w hw z hz
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_concat] at hw
    obtain rfl : y = w := Option.mem_some_iff.mp hw
    obtain rfl : x = z := by simpa using hz
    exact adj_symm hxy
  have hlen : a.length < k := by
    by_contra! hfar
    have h3 : 3 ≤ ((x :: t) ++ (a ++ [y])).length := by simp; omega
    have hbound := hshort _ hcycleN h3 hcycleE
    simp at hbound
    omega
  apply List.mem_take_iff_getElem.mpr
  exact ⟨a.length, by simp; omega, by simp⟩

end Erdos184.EG.Separator
