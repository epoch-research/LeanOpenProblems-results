import Submission.Basic

/-!
# Inserting an edge into a family of rooted paths

Only the head of a path is used as a movable endpoint. If the edge to insert would revisit
an internal vertex, reverse the prefix up to that vertex, freeing a replacement edge. The
remaining family is strictly smaller; the old head was not a neighbour of the pivot, so no
neighbour required by the recursive insertion loses its supply of heads.
-/

namespace EG.RootedPaths

variable {V : Type*}

/-- A nonempty simple vertex list; a single vertex is allowed during construction. -/
structure Route (V : Type*) where
  head : V
  tail : List V
  nodup : (head :: tail).Nodup

def Route.edges (p : Route V) : Multiset (Sym2 V) := ↑(links (p.head :: p.tail))

def edges (P : Multiset (Route V)) : Multiset (Sym2 V) := P.bind Route.edges

def heads (P : Multiset (Route V)) : Multiset V := P.map Route.head

@[simp] theorem edges_cons (p : Route V) (P : Multiset (Route V)) :
    edges (p ::ₘ P) = p.edges + edges P := Multiset.cons_bind ..

@[simp] theorem heads_cons (p : Route V) (P : Multiset (Route V)) :
    heads (p ::ₘ P) = p.head ::ₘ heads P := Multiset.map_cons ..

private theorem links_join (l : List V) (a b : V) (r : List V) :
    links (l ++ a :: b :: r) = links (l ++ [a]) ++ s(a,b) :: links (b :: r) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l => simpa only [List.cons_append, links, List.cons.injEq, true_and] using
                    congrArg (List.cons s(x,y)) ih

private theorem links_reverse (l : List V) : links l.reverse = (links l).reverse := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
      change links (t.reverse ++ y :: x :: []) = (s(x,y) :: links (y :: t)).reverse
      rw [links_join, List.reverse_cons, ← ih, List.reverse_cons]
      rw [Sym2.eq_swap (a := y) (b := x)]
      rfl

/-- The multiset form of cutting at the last edge of a prefix. -/
private theorem edges_join (l : List V) (a b : V) (r : List V) :
    (↑(links (l ++ a :: b :: r)) : Multiset (Sym2 V)) =
      s(b,a) ::ₘ (↑(links (l ++ [a])) + ↑(links (b :: r))) := by
  rw [links_join, ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.add_cons,
    Sym2.eq_swap (a := a) (b := b)]

/-- Reverse the part of `p` strictly before `u`. This changes the edge before `u`, but no
other unoriented edge. -/
private theorem rotate_at (p : Route V) (u : V) (hu : u ∈ p.tail) :
    ∃ (q : Route V) (A : Multiset (Sym2 V)), q.head ≠ u ∧
      p.edges = s(u,q.head) ::ₘ A ∧ q.edges = s(u,p.head) ::ₘ A := by
  obtain ⟨x,t,ht⟩ := p
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hu
  let pre := x :: l
  have hpre : pre.reverse ≠ [] := by simp [pre]
  obtain ⟨w,k,hk⟩ := List.exists_cons_of_ne_nil hpre
  have hk' : pre = k.reverse ++ [w] := by simpa using congrArg List.reverse hk
  have hnd : (pre.reverse ++ u :: r).Nodup :=
    ((List.reverse_perm pre).append_right (u :: r)).nodup_iff.mpr ht
  have hnd' : (w :: (k ++ u :: r)).Nodup := by simpa only [hk, List.cons_append] using hnd
  let q : Route V := ⟨w,k ++ u :: r,hnd'⟩
  refine ⟨q, ↑(links pre) + ↑(links (u :: r)), ?_, ?_, ?_⟩
  · intro heq
    exact (List.nodup_cons.mp hnd').1 (by simp [show w = u from heq])
  · change (↑(links (pre ++ u :: r)) : Multiset (Sym2 V)) = s(u,w) ::ₘ _
    rw [hk', List.append_assoc]
    exact edges_join k.reverse w u r
  · change (↑(links ((w :: k) ++ u :: r)) : Multiset (Sym2 V)) = s(u,x) ::ₘ _
    rw [← hk]
    have he : (links pre.reverse : Multiset (Sym2 V)) = (links pre : Multiset (Sym2 V)) := by
      rw [links_reverse]
      exact Quot.sound (List.reverse_perm _)
    rw [← he]
    change (↑(links ((x :: l).reverse ++ u :: r)) : Multiset (Sym2 V)) = _
    simp only [pre, List.reverse_cons, List.append_assoc]
    exact edges_join l.reverse x u r

/-- Insert a missing edge `ux`, moving one head from `x` to `u`. Every old neighbour of
`u` must have a head, not necessarily on a path through `u`. -/
theorem augment (P : Multiset (Route V)) {u x : V} (hux : u ≠ x)
    (hnew : s(u,x) ∉ edges P) (hd : (edges P).Nodup) (hx : x ∈ heads P)
    (supply : ∀ w, s(u,w) ∈ edges P → w ∈ heads P) :
    ∃ Q, edges Q = s(u,x) ::ₘ edges P ∧ x ::ₘ heads Q = u ::ₘ heads P := by
  classical
  induction P using Multiset.strongInductionOn generalizing x with
  | _ P ih =>
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hp
    simp only [edges_cons, heads_cons] at hnew hd supply ⊢
    by_cases hit : u ∈ p.tail
    · obtain ⟨q,A,hqu,hpA,hqA⟩ := rotate_at p u hit
      have hm : s(u,q.head) ∈ p.edges := hpA ▸ Multiset.mem_cons_self ..
      -- The path removed had head `p.head`, which is not an old neighbour of `u`.
      have keep (w : V) (hw : s(u,w) ∈ p.edges + edges R) : w ∈ heads R := by
        apply (Multiset.mem_cons.mp (supply w hw)).resolve_left
        intro heq
        exact hnew (heq ▸ hw)
      obtain ⟨T,hT,ht⟩ := ih R (Multiset.lt_cons_self ..) hqu.symm
        (Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hd) hm)
        (Multiset.nodup_add.mp hd).2.1
        (keep _ (Multiset.mem_add.mpr (.inl hm)))
        (fun w hw => keep w (Multiset.mem_add.mpr (.inr hw)))
      refine ⟨q ::ₘ T, ?_, ?_⟩
      · simp only [edges_cons, hqA, hpA, hT, Multiset.cons_add, Multiset.add_cons]
        exact Multiset.cons_swap ..
      · rw [heads_cons, ht, Multiset.cons_swap]
    · have hu : u ∉ p.head :: p.tail := by simp [hux,hit]
      let q : Route V := ⟨u,p.head :: p.tail,List.nodup_cons.mpr ⟨hu,p.nodup⟩⟩
      refine ⟨q ::ₘ R, ?_, ?_⟩
      · rw [edges_cons]
        change (s(u,p.head) ::ₘ p.edges) + edges R = _
        exact Multiset.cons_add ..
      · rw [heads_cons]
        exact Multiset.cons_swap ..

end EG.RootedPaths
