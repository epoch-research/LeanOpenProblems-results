import Submission.EG.Defs

/-! # Concatenating cyclic blocks

`CyclicWord.ring_flatMap` accounts for the edges as an **ordered list**: each
block contributes its internal edges and one edge to the next block. It does
not require disjoint blocks. `CyclicWord.nodup_flatMap` is the corresponding
vertex-simplicity criterion.
-/
namespace EG.CyclicWord

/-- Splitting a line between two nonempty words exposes exactly one connector. -/
theorem line_append {p q : List ℕ} {x y : ℕ}
    (hp : p.getLast? = some x) (hq : q.head? = some y) :
    line (p ++ q) = line p ++ [s(x,y)] ++ line q := by
  cases q with
  | nil => simp at hq
  | cons z zs =>
    obtain rfl : z = y := Option.some.inj hq
    induction p with
    | nil => simp at hp
    | cons a as ih =>
      cases as with
      | nil =>
        obtain rfl : a = x := Option.some.inj hp
        rfl
      | cons b bs =>
        change s(a,b) :: line ((b :: bs) ++ z :: zs) = s(a,b) :: _
        exact congrArg (s(a,b) :: ·) (ih hp)

private theorem head_append {p q : List ℕ} {x : ℕ} (h : p.head? = some x) :
    (p ++ q).head? = some x := by cases p <;> simp_all

/-- A final sentinel supplies the last connector while peeling off the blocks
from the front. -/
private theorem line_blocks {α : Type*} (w : α → List ℕ) (a b : α → ℕ) (f : α → α)
    (l : List α) (z : α) (ha : ∀ i ∈ l, (w i).head? = some (a i))
    (hb : ∀ i ∈ l, (w i).getLast? = some (b i))
    (hc : (l ++ [z]).IsChain (fun i j => f i = j)) :
    line (l.flatMap w ++ [a z]) = l.flatMap fun i => line (w i) ++ [s(b i,a (f i))] := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have htail := (List.isChain_cons.mp hc).2
    have hr : (l.flatMap w ++ [a z]).head? = some (a (f i)) := by
      cases l with
      | nil => rw [(List.isChain_cons_cons.mp hc).1]; rfl
      | cons j js =>
        rw [(List.isChain_cons_cons.mp hc).1, List.flatMap_cons, List.append_assoc]
        exact head_append (ha j (by simp))
    rw [List.flatMap_cons, List.append_assoc, line_append (hb i (by simp)) hr,
      ih (fun j hj => ha j (.tail _ hj)) (fun j hj => hb j (.tail _ hj)) htail,
      List.flatMap_cons]

/-- Exact edge-word identity for a cyclic list of nonempty blocks. The
connector after the last block goes to the first block; a single block has
its usual closing edge. -/
theorem ring_flatMap {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (w : α → List ℕ) (a b : α → ℕ) (ha : ∀ i ∈ l, (w i).head? = some (a i))
    (hb : ∀ i ∈ l, (w i).getLast? = some (b i)) :
    ring (l.flatMap w) = l.flatMap fun i => line (w i) ++ [s(b i,a (l.formPerm i))] := by
  cases l with
  | nil => rfl
  | cons i l =>
    let L := i :: l
    have hc : (L ++ [i]).IsChain (fun u v => L.formPerm u = v) := by
      refine List.IsChain.append ?_ (by simp) ?_
      · rw [List.isChain_iff_getElem]
        exact fun n hn => L.formPerm_apply_lt_getElem hl n hn
      · simp [L, List.getLast?_eq_some_getLast (List.cons_ne_nil i l)]
    have hh : (L.flatMap w).head? = some (a i) := head_append (ha i (by simp))
    have hr : ring (L.flatMap w) = line (L.flatMap w ++ [a i]) := by
      cases hw : L.flatMap w with
      | nil => simp [hw] at hh
      | cons x xs =>
        rw [hw] at hh
        rw [← Option.some.inj hh]
        rfl
    exact hr.trans (line_blocks w a b L.formPerm L i ha hb hc)

/-- Duplicate-free index list, simple blocks and disjoint supports suffice
for vertex-simplicity of the whole word. -/
theorem nodup_flatMap {α β : Type*} [DecidableEq β] {l : List α} {w : α → List β}
    (hl : l.Nodup) (hs : ∀ i ∈ l, (w i).Nodup)
    (hd : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (w i).toFinset (w j).toFinset) :
    (l.flatMap w).Nodup := by
  apply List.nodup_flatMap.mpr ⟨hs, ?_⟩
  exact hl.imp_of_mem fun hi hj hij v hv hv' => Finset.disjoint_left.mp (hd _ hi _ hj hij)
    (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hv')

end EG.CyclicWord
