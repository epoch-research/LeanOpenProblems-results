import Submission.PathData

/-! Outward branches of a vertex sequence at a pivot, and exact local edge/end updates. -/

namespace Erdos184Paths

variable {V : Type*}

/-- The two lists looking outwards from (but excluding) the first occurrence of `u`.
`false` points toward the first vertex, `true` toward the last vertex. -/
def branch [DecidableEq V] (l : List V) (u : V) (b : Bool) : List V :=
  if b then (l.dropWhile (fun x => decide (x ≠ u))).tail
  else (l.takeWhile (fun x => decide (x ≠ u))).reverse

/-- The first vertex on the branch, with an arbitrary fallback on an empty branch. -/
def neigh [DecidableEq V] [Inhabited V] (l : List V) (u : V) (b : Bool) : V :=
  (branch l u b).headD default

/-- The endpoint occurrences of one list (a singleton list contributes twice). -/
def endAtMultiset [Inhabited V] (l : List V) : Multiset V :=
  {endAt l false} + {endAt l true}

private theorem edgeBag_single (u : V) : edgeBag [u] = 0 := rfl

private theorem edgeBag_cons_cons (x y : V) (t : List V) :
    edgeBag (x :: y :: t) = {s(x,y)} + edgeBag (y :: t) := rfl

/-- Splitting at the pivot counts all edges, with both sides oriented outwards. -/
private theorem edgeBag_split (u : V) (a c : List V) :
    edgeBag (a.reverse ++ u :: c) = edgeBag (u :: a) + edgeBag (u :: c) := by
  induction a generalizing u c with
  | nil => simp [edgeBag_single]
  | cons x a ih =>
    rw [List.reverse_cons, List.append_assoc]
    change edgeBag (a.reverse ++ x :: u :: c) = edgeBag (u :: x :: a) + edgeBag (u :: c)
    rw [ih, edgeBag_cons_cons x u, edgeBag_cons_cons u x, Sym2.eq_swap (a := x) (b := u)]
    ac_rfl

private theorem edgeBag_rev (l : List V) : edgeBag l.reverse = edgeBag l := by
  cases l with
  | nil => rfl
  | cons u a => simpa [List.reverse_cons, edgeBag_single] using edgeBag_split u a []

private theorem edgeBag_prepend [Inhabited V] (u : V) {a : List V} (ha : a ≠ []) :
    edgeBag (u :: a) = {s(u,a.headD default)} + edgeBag a := by
  cases a with
  | nil => contradiction
  | cons x t => exact edgeBag_cons_cons u x t

private theorem endAt_split [Inhabited V] (u : V) (f : Bool → List V) (b : Bool) :
    endAt ((f false).reverse ++ u :: f true) b = (f b).getLastD u := by
  cases b with
  | false => cases q : (f false).getLast? <;> simp [endAt, q]
  | true =>
    simp only [endAt, if_true, List.getLastD_eq_getLast?, List.getLast?_append_cons,
      List.getLast?_cons, Option.getD_some]

/-- The pivot and its two outward branches reconstruct the original list, without a
nodup assumption. -/
theorem branch_decomp [DecidableEq V] {l : List V} {u : V} (H : u ∈ l) :
    l = (branch l u false).reverse ++ u :: branch l u true := by
  let p (x : V) := decide (x ≠ u)
  have hd : l.dropWhile p = u :: (l.dropWhile p).tail := by
    induction l with
    | nil => simp at H
    | cons x xs ih =>
      by_cases hx : x = u
      · subst x; simp [p]
      · have hu : u ∈ xs := (List.mem_cons.mp H).resolve_left (Ne.symm hx)
        simpa [List.dropWhile_cons, p, hx] using ih hu
  calc
    l = l.takeWhile p ++ l.dropWhile p := List.takeWhile_append_dropWhile.symm
    _ = l.takeWhile p ++ u :: (l.dropWhile p).tail := congrArg (l.takeWhile p ++ ·) hd
    _ = _ := by simp [branch, p]

theorem edgeBag_branch_split [DecidableEq V] {l : List V} {u : V} (H : u ∈ l) :
    edgeBag l = edgeBag (u :: branch l u false) + edgeBag (u :: branch l u true) :=
  (congrArg edgeBag (branch_decomp H)).trans (edgeBag_split ..)

section BranchFacts
variable [DecidableEq V] [Inhabited V] {l : List V} {u : V} {b c : Bool}

/-- With the pivot as fallback, the branch end formula also covers an empty branch. -/
theorem endAt_eq_branch_getLastD (H : u ∈ l) (b : Bool) :
    endAt l b = (branch l u b).getLastD u :=
  (congrArg (fun L => endAt L b) (branch_decomp H)).trans (endAt_split u (branch l u) b)

theorem branch_getLast_eq_endAt (H : u ∈ l) (hb : branch l u b ≠ []) :
    (branch l u b).getLast hb = endAt l b := by
  rw [endAt_eq_branch_getLastD H, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hb]
  rfl

theorem branch_ne_nil_of_endAt_ne (H : u ∈ l) (he : endAt l b ≠ u) : branch l u b ≠ [] := by
  intro hempty
  exact he (by rw [endAt_eq_branch_getLastD H, hempty]; rfl)

theorem neigh_mem_branch (hb : branch l u b ≠ []) : neigh l u b ∈ branch l u b := by
  cases h : branch l u b with
  | nil => exact (hb h).elim
  | cons x t => simp [neigh, h]

omit [Inhabited V] in
theorem pivot_not_mem_branch (H : u ∈ l) (hd : l.Nodup) (b : Bool) : u ∉ branch l u b := by
  have h := List.nodup_append.mp (branch_decomp H ▸ hd)
  cases b with
  | false => exact fun hm => h.2.2 u (List.mem_reverse.mpr hm) u (.head _) rfl
  | true => exact (List.nodup_cons.mp h.2.1).1

theorem neigh_ne_pivot (H : u ∈ l) (hd : l.Nodup) (hb : branch l u b ≠ []) :
    neigh l u b ≠ u := by
  intro e
  exact pivot_not_mem_branch H hd b (by simpa only [e] using neigh_mem_branch hb)

theorem edge_neigh_mem (H : u ∈ l) (hb : branch l u b ≠ []) :
    s(u,neigh l u b) ∈ edgeBag l := by
  have hm : s(u,neigh l u b) ∈ edgeBag (u :: branch l u b) := by
    rw [edgeBag_prepend u hb]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _))
  rw [edgeBag_branch_split H, Multiset.mem_add]
  cases b
  · exact .inl hm
  · exact .inr hm

/-- A blocked endpoint different from the pivot determines an actual edge incident to the pivot. -/
theorem blocked_token (H : u ∈ l) (hd : l.Nodup) (he : endAt l b ≠ u) :
    branch l u b ≠ [] ∧ neigh l u b ≠ u ∧ s(u,neigh l u b) ∈ edgeBag l := by
  have hb := branch_ne_nil_of_endAt_ne H he
  exact ⟨hb, neigh_ne_pivot H hd hb, edge_neigh_mem H hb⟩

/-- Distinct nonempty sides give distinct neighbors even when the sides belong to the same path. -/
theorem neigh_ne_other (H : u ∈ l) (hd : l.Nodup) (hbc : b ≠ c)
    (hb : branch l u b ≠ []) (hc : branch l u c ≠ []) : neigh l u b ≠ neigh l u c := by
  have cross := (List.nodup_append.mp (branch_decomp H ▸ hd)).2.2
  have aux (hf : branch l u false ≠ []) (ht : branch l u true ≠ []) :
      neigh l u false ≠ neigh l u true :=
    cross _ (List.mem_reverse.mpr (neigh_mem_branch hf)) _ (.tail _ (neigh_mem_branch ht))
  cases b <;> cases c
  · exact (hbc rfl).elim
  · exact aux hb hc
  · exact Ne.symm (aux hc hb)
  · exact (hbc rfl).elim

end BranchFacts

private def turn (a : List V) (r : Bool) : List V := if r then a.reverse else a

/-- Reverse precisely the indicated outward branches, with the pivot left in place. -/
def reverseBranches [DecidableEq V] (l : List V) (u : V) (h : Bool → Bool) : List V :=
  (turn (branch l u false) (h false)).reverse ++ u :: turn (branch l u true) (h true)

theorem reverseBranches_ne_nil [DecidableEq V] (l : List V) (u : V) (h : Bool → Bool) :
    reverseBranches l u h ≠ [] := by simp [reverseBranches]

theorem reverseBranches_perm [DecidableEq V] {l : List V} {u : V} (H : u ∈ l) (h : Bool → Bool) :
    (reverseBranches l u h).Perm l := by
  have hp (a : List V) (r : Bool) : (turn a r).Perm a := by cases r <;> simp [turn]
  have hq (a : List V) (r : Bool) : (turn a r).reverse.Perm a.reverse :=
    (List.reverse_perm _).trans ((hp a r).trans (List.reverse_perm a).symm)
  have hh : (reverseBranches l u h).Perm ((branch l u false).reverse ++ u :: branch l u true) :=
    List.Perm.append_cons u (hq _ _) (hp _ _)
  rwa [← branch_decomp H] at hh

private theorem side_edge_balance [Inhabited V] (u : V) (a : List V) (r : Bool)
    (valid : r = true → a ≠ []) :
    edgeBag (u :: turn a r) + (if r then {s(u,a.headD default)} else 0) =
      edgeBag (u :: a) + (if r then {s(u,a.getLastD u)} else 0) := by
  cases r with
  | false => simp [turn]
  | true =>
    have ha := valid rfl
    have e : a.reverse.headD default = a.getLastD u := by simp [List.getLast?_eq_some_getLast ha]
    simp only [turn, if_true]
    rw [edgeBag_prepend u (show a.reverse ≠ [] by simpa using ha), edgeBag_prepend u ha,
      edgeBag_rev, e]
    ac_rfl

private theorem side_end_balance [Inhabited V] (u : V) (a : List V) (r : Bool)
    (valid : r = true → a ≠ []) :
    ({(turn a r).getLastD u} : Multiset V) + (if r then {a.getLastD u} else 0) =
      {a.getLastD u} + (if r then {a.headD default} else 0) := by
  cases r with
  | false => simp [turn]
  | true =>
    have e : a.reverse.getLastD u = a.headD default := by simp [List.head?_eq_some_head (valid rfl)]
    simp only [turn, if_true, e]
    exact add_comm ..

/-- Sum two local balances and put just the flagged terms in the correction sums. -/
private theorem balance_two {M : Type*} [AddCommMonoid M] (h : Bool → Bool)
    (x y take give : Bool → M)
    (hb : ∀ b, x b + (if h b then take b else 0) = y b + (if h b then give b else 0)) :
    x false + x true + ∑ b ∈ Finset.univ.filter (fun b => h b = true), take b =
      y false + y true + ∑ b ∈ Finset.univ.filter (fun b => h b = true), give b := by
  simp only [Finset.sum_filter, Fintype.sum_bool]
  simpa only [add_assoc, add_comm, add_left_comm] using congrArg₂ (· + ·) (hb false) (hb true)

section Reverse
variable [DecidableEq V] [Inhabited V] {l : List V} {u : V}

/-- Each selected side removes the pivot/neighbor edge and adds the pivot/old-end edge. -/
theorem reverseBranches_edges (H : u ∈ l) (h : Bool → Bool)
    (valid : ∀ b, h b = true → branch l u b ≠ []) :
    edgeBag (reverseBranches l u h) +
        ∑ b ∈ Finset.univ.filter (fun b => h b = true), ({s(u,neigh l u b)} : Multiset (Sym2 V)) =
      edgeBag l +
        ∑ b ∈ Finset.univ.filter (fun b => h b = true), ({s(u,endAt l b)} : Multiset (Sym2 V)) := by
  let f := branch l u
  let g := fun b => turn (f b) (h b)
  have E : edgeBag (reverseBranches l u h) = edgeBag (u :: g false) + edgeBag (u :: g true) :=
    edgeBag_split u (g false) (g true)
  simp only [E, edgeBag_branch_split H, endAt_eq_branch_getLastD H]
  exact balance_two h (fun b => edgeBag (u :: g b)) (fun b => edgeBag (u :: f b))
    (fun b => {s(u,neigh l u b)}) (fun b => {s(u,(f b).getLastD u)})
    (fun b => side_edge_balance u (f b) (h b) (valid b))

/-- Each selected old endpoint becomes its former neighbor of the pivot. -/
theorem reverseBranches_ends (H : u ∈ l) (h : Bool → Bool)
    (valid : ∀ b, h b = true → branch l u b ≠ []) :
    endAtMultiset (reverseBranches l u h) +
        ∑ b ∈ Finset.univ.filter (fun b => h b = true), ({endAt l b} : Multiset V) =
      endAtMultiset l +
        ∑ b ∈ Finset.univ.filter (fun b => h b = true), ({neigh l u b} : Multiset V) := by
  let f := branch l u
  let g := fun b => turn (f b) (h b)
  have e (b : Bool) : endAt (reverseBranches l u h) b = (g b).getLastD u := endAt_split u g b
  simp only [endAtMultiset, e, endAt_eq_branch_getLastD H]
  exact balance_two h (fun b => {(g b).getLastD u}) (fun b => {(f b).getLastD u})
    (fun b => {(f b).getLastD u}) (fun b => {neigh l u b})
    (fun b => side_end_balance u (f b) (h b) (valid b))

/-- Simultaneous reversal on zero, one, or both nonempty branches. -/
theorem exists_reverse_branches (H : u ∈ l) (hd : l.Nodup) (h : Bool → Bool)
    (valid : ∀ b, h b = true → branch l u b ≠ []) :
    ∃ l' : List V, l' ≠ [] ∧ l'.Nodup ∧
      edgeBag l' +
          ∑ b ∈ Finset.univ.filter (fun b => h b = true), ({s(u,neigh l u b)} : Multiset (Sym2 V)) =
        edgeBag l +
          ∑ b ∈ Finset.univ.filter (fun b => h b = true), ({s(u,endAt l b)} : Multiset (Sym2 V)) ∧
      endAtMultiset l' +
          ∑ b ∈ Finset.univ.filter (fun b => h b = true), ({endAt l b} : Multiset V) =
        endAtMultiset l +
          ∑ b ∈ Finset.univ.filter (fun b => h b = true), ({neigh l u b} : Multiset V) :=
  ⟨reverseBranches l u h, reverseBranches_ne_nil l u h, (reverseBranches_perm H h).nodup_iff.mpr hd,
    reverseBranches_edges H h valid, reverseBranches_ends H h valid⟩

end Reverse

/-- On a path missing the pivot, attach it at the indicated end, adding one edge and moving
one endpoint occurrence to the pivot. -/
theorem exists_attach [Inhabited V] {l : List V} {u : V} (hne : l ≠ []) (hd : l.Nodup)
    (hu : u ∉ l) (b : Bool) : ∃ l' : List V, l' ≠ [] ∧ l'.Nodup ∧
      edgeBag l' = edgeBag l + {s(u,endAt l b)} ∧
      endAtMultiset l' + {endAt l b} = endAtMultiset l + {u} := by
  cases b with
  | false =>
    refine ⟨u :: l, List.cons_ne_nil u l, List.nodup_cons.mpr ⟨hu, hd⟩,
      (edgeBag_prepend u hne).trans (add_comm ..), ?_⟩
    have keep : endAt (u :: l) true = endAt l true := by
      simp [endAt, List.getLast?_cons_of_ne_nil hne]
    have newEnd : endAt (u :: l) false = u := rfl
    simp only [endAtMultiset, keep, newEnd]
    ac_rfl
  | true =>
    refine ⟨l ++ [u], by simp, by simpa [List.concat_eq_append] using List.Nodup.concat hu hd, ?_, ?_⟩
    · calc
        edgeBag (l ++ [u]) = edgeBag (u :: l.reverse) := by
          simpa only [List.reverse_cons, List.reverse_reverse] using edgeBag_rev (u :: l.reverse)
        _ = {s(u,l.reverse.headD default)} + edgeBag l.reverse :=
          edgeBag_prepend u (by simpa using hne)
        _ = _ := by rw [edgeBag_rev, add_comm]; simp [endAt]
    · have keep : endAt (l ++ [u]) false = endAt l false := by
        simp [endAt, List.head?_append_of_ne_nil l hne]
      have newEnd : endAt (l ++ [u]) true = u := by simp [endAt]
      simp only [endAtMultiset, keep, newEnd]
      ac_rfl

end Erdos184Paths
