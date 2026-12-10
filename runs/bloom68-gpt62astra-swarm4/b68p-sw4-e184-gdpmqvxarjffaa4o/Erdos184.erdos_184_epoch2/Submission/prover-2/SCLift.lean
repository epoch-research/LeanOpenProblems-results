import Submission.SCDefs

/-! # Lifting a projected cycle by subdividing each of its edges -/

namespace EG.SC

variable {V : Type*}

/-- The edge out of each entry of `l`, using `z` as the successor of the last entry. -/
private def links (z : V) : List V → List (Sym2 V)
  | [] => []
  | x :: t => s(x, t.headD z) :: links z t

/-- For each of those edges, list its starting vertex and then its middle vertex. -/
private def weave (f : Sym2 V → V) (z : V) : List V → List V
  | [] => []
  | x :: t => x :: f s(x, t.headD z) :: weave f z t

private theorem endpoint_of_mem_links {z x : V} {l : List V} {p : Sym2 V}
    (hp : p ∈ links z l) (hx : x ∈ p) : x ∈ l ++ [z] := by
  induction l with
  | nil => simp [links] at hp
  | cons a t ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · simp
      · cases t <;> simp
    · exact List.mem_cons_of_mem _ (ih h)

private theorem links_nodup {z : V} {l : List V} (h : (l ++ [z]).Nodup) :
    (links z l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    apply List.nodup_cons.mpr
    exact ⟨fun he ↦ h.notMem (endpoint_of_mem_links he (Sym2.mem_mk_left _ _)), ih h.tail⟩

/-- The closed path repeats `a`, but its first edge cannot reappear: after the edge
    from `b` to `c`, even the endpoint `b` is absent. This is where length ≥ 3 matters. -/
private theorem closed_links_nodup (a : V) (t : List V) (h : (a :: t).Nodup)
    (hlen : 3 ≤ (a :: t).length) : (links a (a :: t)).Nodup := by
  rcases t with _ | ⟨b, _ | ⟨c, t⟩⟩
  · simp at hlen
  · simp at hlen
  have hr : ((b :: c :: t) ++ [a]).Nodup := (List.perm_append_singleton _ _).symm.nodup h
  refine List.nodup_cons.mpr ⟨?_, links_nodup hr⟩
  intro he
  rcases List.mem_cons.mp he with he | he
  · have ha : a ∈ s(b,c) := he ▸ Sym2.mem_mk_left a b
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> simp at h
  · exact hr.notMem (endpoint_of_mem_links he (Sym2.mem_mk_right a b))

private theorem weave_perm (f : Sym2 V → V) (z : V) (l : List V) :
    (weave f z l).Perm (l ++ (links z l).map f) := by
  induction l with
  | nil => rfl
  | cons x t ih => exact List.Perm.cons _ (List.perm_cons_append_cons _ ih)

private theorem weave_nodup {f : Sym2 V → V} {z : V} {l : List V} (hl : l.Nodup)
    (he : (links z l).Nodup) (hi : ∀ p ∈ links z l, ∀ q ∈ links z l, f p = f q → p = q)
    (hout : ∀ p ∈ links z l, f p ∉ l) : (weave f z l).Nodup := by
  apply (weave_perm f z l).symm.nodup
  refine List.nodup_append.mpr ⟨hl, he.map_on hi, ?_⟩
  rintro x hx y hy rfl
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  exact hout p hp hx

variable [DecidableEq V]

private theorem links_toFinset (z : V) (l : List V) :
    (links z l).toFinset = pathEdges (l ++ [z]) := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [links, List.toFinset_cons, ih]
    cases t <;> rfl

/-- Inserting one projected edge contributes exactly the two edges through its middle vertex. -/
private theorem selection_legs_insert (x y : V) (C : Finset (Sym2 V)) (f : Sym2 V → V) :
    (selection (insert s(x,y) C) f).biUnion legs = insert s(x, f s(x,y))
      (insert s(f s(x,y), y) ((selection C f).biUnion legs)) := by
  simp [selection, legs, Sym2.toFinset_mk_eq, Finset.insert_union, Finset.singleton_union,
    Sym2.eq_swap (a := f s(x,y)) (b := x)]

private theorem weave_edges (f : Sym2 V → V) (z : V) (l : List V) :
    (selection (links z l).toFinset f).biUnion legs = pathEdges ((weave f z l) ++ [z]) := by
  induction l with
  | nil => simp [links, selection, weave, pathEdges]
  | cons x t ih =>
    rw [links, List.toFinset_cons, selection_legs_insert, ih]
    cases t <;> rfl

/-- Subdividing a projected cycle at distinct fresh vertices gives a cycle of actual edges. -/
theorem lift_good (l : List V) (f : Sym2 V → V) (hl : l.Nodup) (hlen : 3 ≤ l.length)
    (hinj : Set.InjOn f (cycEdges l : Set _)) (hout : ∀ p ∈ cycEdges l, f p ∉ l) :
    Good ((selection (cycEdges l) f).biUnion legs) := by
  cases l with
  | nil => simp at hlen
  | cons a t =>
    let l := a :: t
    have hC : (links a l).toFinset = cycEdges l := links_toFinset a l
    have hmem {p : Sym2 V} (hp : p ∈ links a l) : p ∈ cycEdges l := by
      rw [← hC]
      exact List.mem_toFinset.mpr hp
    refine Or.inr ⟨weave f a l, weave_nodup hl (closed_links_nodup a t hl hlen) ?_ ?_, ?_, ?_⟩
    · exact fun _ hp _ hq ↦ hinj (hmem hp) (hmem hq)
    · exact fun p hp ↦ hout p (hmem hp)
    · rw [(weave_perm f a l).length_eq, List.length_append]
      exact hlen.trans (Nat.le_add_right _ _)
    · change (selection (cycEdges l) f).biUnion legs = pathEdges ((weave f a l) ++ [a])
      rw [← hC]
      exact weave_edges f a l

/-- A segment has at most two actual edges, even if its projected edge is diagonal. -/
theorem legs_card_le (a : V × Sym2 V) : (legs a).card ≤ 2 := by
  calc
    (legs a).card ≤ a.2.toFinset.card := Finset.card_image_le
    _ ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide

end EG.SC
