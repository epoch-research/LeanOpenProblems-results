import Submission.BackboneLinks

/-! # Exact ledgers for folded paths and links

For load, keep two different currencies: the two original path ends, and one
unit per selected incident link. Only after summing over labels do we apply
the path-partition endpoint bound and the oracle's global link cap.
-/

namespace EG184.Backbone

/-- Count the last and first ports with multiplicity, in the order of `ofFragments_end_sum`. -/
def pathEnds (v : ℕ) (l : List ℕ) : ℕ :=
  (if l.getLast? = some v then 1 else 0) + (if l.head? = some v then 1 else 0)

theorem pathEnds_pair {a b : ℕ} (hn : a ≠ b) (v : ℕ) :
    pathEnds v [a,b] = (if a = v ∨ b = v then 1 else 0) := by
  change ((if some b = some v then 1 else 0) + (if some a = some v then 1 else 0)) = _
  simp only [Option.some.injEq]
  by_cases ha : a = v <;> by_cases hb : b = v <;> simp_all

theorem sum_pathEnds (v : ℕ) (P : List (List ℕ)) :
    (P.map (pathEnds v)).sum = P.countP (fun l => l.head? == some v) +
      P.countP (fun l => l.getLast? == some v) := by
  induction P with
  | nil => rfl
  | cons l P ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [pathEnds, List.countP_cons, beq_iff_eq]; omega

theorem fragments_load (Q : Frame.Fragments) (v : ℕ) :
    (Frame.ofFragments Q).load v = (Q.paths.map (pathEnds v)).sum := by
  let mark (x : ℕ) := if x = v then 1 else 0
  change (∑ i : (Frame.ofFragments Q).Gap, (mark ((Frame.ofFragments Q).src i) +
    mark ((Frame.ofFragments Q).dst i))) = _
  rw [Frame.ofFragments_end_sum Q, ← Finset.sum_add_distrib,
    ← Fin.sum_univ_fun_getElem Q.paths (pathEnds v)]
  apply Finset.sum_congr rfl; intro i _
  have hn := Q.nonempty _ (Q.paths.get_mem i)
  change _ = pathEnds v (Q.paths.get i)
  simp only [pathEnds, List.getLast?_eq_some_getLast hn, List.head?_eq_some_head hn,
    Option.some.injEq, mark]

/-- Each label contributes one frame; summing its exact fixed edges and exact
end charges also works for no labels or for no link positions. -/
theorem framing_of_labels {g : Region} {m : ℕ} {p : Fin m → List ℕ}
    {r : (i : Fin m) → Route g (p i)} (s : Selection r) (hm : m ≤ 2*g.s)
    (edges : (∑ i, (↑(pathEdges (p i)) : Multiset Edge)) = g.backbone.val)
    (end_cap : ∀ v, (∑ i, pathEnds v (p i)) ≤ 6) (f : Fin m → Frame)
    (local_ok : ∀ i, LocalFrame g (f i))
    (fixed : ∀ i, (f i).fixedEdges = (↑(pathEdges (p i)) : Multiset Edge) +
      ∑ j, {ed (s.a ⟨i,j⟩) (s.b ⟨i,j⟩)})
    (load : ∀ i v, (f i).load v = pathEnds v (p i) +
      ∑ j, if s.a ⟨i,j⟩ = v ∨ s.b ⟨i,j⟩ = v then 1 else 0) :
    ∃ B : Framing (g.backbone.val + s.links.val), B.price ≤ 2*g.s ∧ B.OK g (g.D+6) := by
  let fs := List.ofFn f
  have account : (fs.map Frame.fixedEdges).sum = g.backbone.val + s.links.val := by
    simp only [fs, List.map_ofFn, List.sum_ofFn, Function.comp_apply, fixed, Finset.sum_add_distrib,
      edges, ← s.sum_edges, Fintype.sum_sigma]
  let B : Framing (g.backbone.val + s.links.val) := ⟨fs, 0, 0, cost_nil, by simpa using account⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · simpa only [B, fs, Framing.price, Nat.zero_add, List.length_ofFn] using hm
  · intro frame hf; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf; exact local_ok i
  · intro v _
    have cap : (∑ t : Occ r, if s.a t = v ∨ s.b t = v then 1 else 0) ≤ g.D := by
      simpa only [Finset.sum_boole, Nat.cast_id] using s.cap v
    rw [Fintype.sum_sigma] at cap
    have ends := end_cap v
    simp only [B, Framing.load, fs, List.map_ofFn, List.sum_ofFn, Function.comp_apply, load,
      Finset.sum_add_distrib]
    omega

end EG184.Backbone
