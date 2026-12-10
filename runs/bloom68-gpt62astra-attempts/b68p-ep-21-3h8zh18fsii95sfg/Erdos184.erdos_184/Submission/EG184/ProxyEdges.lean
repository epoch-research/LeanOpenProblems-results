import Submission.EG184.Jobs

/-!
# The two edge ledgers of a proxy

`liftEdge` records the real edge, while `incidentTag` charges one tag for each edge
incident to `none`. Both are functions of an **unordered** edge. Their `filterMap`s
are additive, and on the entire proxy they recover the prescribed multisets exactly.
-/

open SimpleGraph

namespace EG184.Proxy

variable {V W : Type*}

/-- The proxy edge indexed by an exterior vertex (present only when it has a tag). -/
def spoke (w : W) : Sym2 (Option W) := s(none, some w)

/-- No default vertex is needed, even when the target type is empty. This partial
map is defined on every actual proxy edge. -/
def liftEdge (f : W → V) (a : W → Option V) : Sym2 (Option W) → Option (Sym2 V) :=
  Sym2.lift ⟨fun
    | some u, some v => some s(f u, f v)
    | none, some w | some w, none => (a w).map (fun x ↦ s(x, f w))
    | none, none => none,
    by rintro (_|u) (_|v) <;> first | rfl | exact congrArg some Sym2.eq_swap⟩

/-- Only proxy spokes contribute to the endpoint allowance. -/
def incidentTag (a : W → Option V) : Sym2 (Option W) → Option V :=
  Sym2.lift ⟨fun
    | none, some w | some w, none => a w
    | _, _ => none,
    by rintro (_|u) (_|v) <;> rfl⟩

@[simp] theorem liftEdge_spoke (f : W → V) (a : W → Option V) (w : W) :
    liftEdge f a (spoke w) = (a w).map (fun x ↦ s(x, f w)) := rfl

@[simp] theorem incidentTag_spoke (a : W → Option V) (w : W) :
    incidentTag a (spoke w) = a w := rfl

theorem liftEdge_defined {H : SimpleGraph W} (f : W → V) {a : W → Option V}
    {e : Sym2 (Option W)} (he : e ∈ (proxy H a).edgeSet) : ∃ t, liftEdge f a e = some t := by
  induction e using Sym2.ind with
  | h i j =>
    cases i with
    | none =>
      cases j with
      | none => exact False.elim he
      | some w =>
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp he
        exact ⟨s(x,f w), by simp [liftEdge, hx]⟩
    | some u =>
      cases j with
      | none =>
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp he
        exact ⟨s(x,f u), by simp [liftEdge, hx]⟩
      | some v => exact ⟨s(f u,f v), rfl⟩

theorem lift_interior (f : W → V) (a : W → Option V) (s : Multiset (Sym2 W)) :
    (s.map (Sym2.map some)).filterMap (liftEdge f a) = s.map (Sym2.map f) := by
  have h : liftEdge f a ∘ Sym2.map some = some ∘ Sym2.map f :=
    funext (Sym2.ind fun _ _ ↦ rfl)
  rw [Multiset.filterMap_map, h, Multiset.filterMap_eq_map]

theorem tags_interior (a : W → Option V) (s : Multiset (Sym2 W)) :
    (s.map (Sym2.map some)).filterMap (incidentTag a) = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  simp only [Multiset.mem_filterMap, Multiset.mem_map, not_exists, not_and]
  rintro _ _ ⟨e, _, rfl⟩
  induction e using Sym2.ind with | h _ _ => exact nofun

/-- First partition *before* lifting: the two summands lie in `Sym2 (Option W)`.
Indexing the second by tagged exterior vertices uses each spoke exactly once. -/
private theorem edge_split [Fintype W] (H : SimpleGraph W) (a : W → Option V)
    [Fintype H.edgeSet] [Fintype (proxy H a).edgeSet] :
    (proxy H a).edgeFinset.val = H.edgeFinset.val.map (Sym2.map some) +
      (Finset.univ.filter (fun w ↦ (a w).isSome)).val.map spoke := by
  classical
  let i : Sym2 W ↪ Sym2 (Option W) := Function.Embedding.some.sym2Map
  let j : W ↪ Sym2 (Option W) := Function.Embedding.some.trans (Sym2.mkEmbedding none)
  change _ = (H.edgeFinset.map i).val + ((Finset.univ.filter _).map j).val
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h u v =>
    simp only [Multiset.count_add, Multiset.count_eq_of_nodup (Finset.nodup _), Finset.mem_val,
      Finset.mem_map, Sym2.exists, mem_edgeFinset, mem_edgeSet, Finset.mem_filter, Finset.mem_univ,
      true_and]
    change (if (proxy H a).Adj u v then 1 else 0) =
      (if ∃ x y, H.Adj x y ∧ s(some x,some y) = s(u,v) then 1 else 0) +
      (if ∃ w, (a w).isSome = true ∧ s(none,some w) = s(u,v) then 1 else 0)
    have both (u v : W) : (∃ x y, H.Adj x y ∧ (x = u ∧ y = v ∨ x = v ∧ y = u)) ↔ H.Adj u v := by
      constructor
      · rintro ⟨x,y,h, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
        · exact h
        · exact h.symm
      · exact fun h ↦ ⟨u,v,h,.inl ⟨rfl,rfl⟩⟩
    cases u <;> cases v <;> simp [proxy, both] <;> grind only

/-- The exact ledger for both the real edges and the tags. No nodup assumption
on the *values* of the tags is made. -/
theorem edge_ledgers [Fintype W] (H : SimpleGraph W) (f : W → V) (a : W → Option V)
    [Fintype H.edgeSet] [Fintype (proxy H a).edgeSet] :
    (proxy H a).edgeFinset.val.filterMap (liftEdge f a) =
        H.edgeFinset.val.map (Sym2.map f) + tagEdges f a ∧
      (proxy H a).edgeFinset.val.filterMap (incidentTag a) = tagList a := by
  rw [edge_split, Multiset.filterMap_add, lift_interior, Multiset.filterMap_add, tags_interior,
      zero_add]
  simp only [Multiset.filterMap_map, Finset.filter_val, Multiset.filterMap_filter, tagEdges, tagList]
  constructor
  · congr 2
    funext w
    cases h : a w <;> simp [h]
  · congr 1
    funext w
    cases h : a w <;> simp [h]

end EG184.Proxy
