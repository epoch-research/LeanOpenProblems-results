import Submission.Basic

/-! # Longest paths and end rotations

We store the last vertex separately. A rotation at `x` replaces the part
`x, z, t, y` by `x, y, reverse t, z`. The part *before* `x` may be empty.
-/

namespace EG.Rotation

variable {V : Type*} {U : Finset V} {E : ES V}

abbrev Adj (E : ES V) (a b : V) : Prop := s(a,b) ∈ E

theorem adj_symm {a b : V} (h : Adj E a b) : Adj E b a := by
  change s(b,a) ∈ E
  rwa [Sym2.eq_swap (a := b) (b := a)]

structure Path (U : Finset V) (E : ES V) (l : List V) : Prop where
  nodup : l.Nodup
  supported : ∀ x ∈ l, x ∈ U
  chain : l.IsChain (Adj E)

structure Longest (U : Finset V) (E : ES V) (p : List V) (v : V) : Prop where
  path : Path U E (p ++ [v])
  max_length : ∀ (q : List V) (y : V), Path U E (q ++ [y]) → q.length ≤ p.length

theorem exists_longest (hne : U.Nonempty) : ∃ p v, Longest U E p v := by
  classical
  let P (n : ℕ) := ∃ (p : List V) (v : V), Path U E (p ++ [v]) ∧ p.length = n
  obtain ⟨a, ha⟩ := hne
  have h₀ : P 0 := ⟨[], a, ⟨by simp, by simpa using ha, .singleton _⟩, rfl⟩
  obtain ⟨p, v, hp, hlen⟩ := Nat.findGreatest_spec (n := U.card) (Nat.zero_le _) h₀
  refine ⟨p, v, hp, fun q y hq => ?_⟩
  have hs : (q ++ [y]).toFinset ⊆ U := fun x hx => hq.supported x (List.mem_toFinset.mp hx)
  have hb := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hq.nodup] at hb
  simp only [List.length_append, List.length_singleton] at hb
  rw [hlen]
  exact Nat.le_findGreatest (by omega) (show P q.length from ⟨q, y, hq, rfl⟩)

/-- All neighbors of a longest path's endpoint are on the path, before the end. -/
theorem Longest.mem_init {q : List V} {y x : V} (h : Longest U E q y)
    (hG : Good U E) (e : Adj E y x) : x ∈ q := by
  by_contra hout
  have hxy := (hG y x e).1.symm
  have hx : x ∉ q ++ [y] := by simp [hout, hxy]
  have ext : Path U E ((q ++ [y]) ++ [x]) := by
    refine ⟨List.Nodup.append h.path.nodup (by simp) (List.disjoint_singleton.mpr hx), ?_, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hin | heq
      · exact h.path.supported b hin
      · obtain rfl := List.mem_singleton.mp heq
        exact (hG _ _ e).2.2
    · simpa only [List.append_assoc, List.singleton_append] using
        (List.isChain_append_cons_cons.mpr ⟨h.path.chain, e, List.isChain_singleton x⟩)
  simpa using h.max_length (q ++ [y]) x ext

/-- Paths obtainable by rotations with the same first vertex. -/
inductive Reach (E : ES V) (p : List V) (v : V) : List V → V → Prop where
  | base : Reach E p v p v
  | turn {l t : List V} {x z y : V} (prev : Reach E p v (l ++ x :: z :: t) y)
      (edge : Adj E x y) : Reach E p v (l ++ x :: y :: t.reverse) z

variable {p q : List V} {v y : V}

/-- The permutation in a single step is reversal of the suffix after the pivot. -/
private theorem turn_perm (l t : List V) (x y z : V) :
    ((l ++ x :: y :: t.reverse) ++ [z]).Perm ((l ++ x :: z :: t) ++ [y]) := by
  simpa [List.append_assoc] using
    (List.reverse_perm (z :: (t ++ [y]))).append_left (l ++ [x])

/-- The same reversal works for *any* symmetric relation satisfied by the
old path, provided that the new edge satisfies it. -/
theorem turn_chain {R : V → V → Prop} (hs : ∀ a b, R a b → R b a)
    {l t : List V} {x z y : V} (h : ((l ++ x :: z :: t) ++ [y]).IsChain R)
    (hxy : R x y) : ((l ++ x :: y :: t.reverse) ++ [z]).IsChain R := by
  simp only [List.append_assoc, List.cons_append, List.isChain_append_cons_cons] at h ⊢
  refine ⟨h.1, hxy, ?_⟩
  have hr := List.isChain_reverse.mpr (h.2.2.imp hs)
  simpa using hr

theorem Reach.perm (h : Reach E p v q y) : (q ++ [y]).Perm (p ++ [v]) := by
  induction h with
  | base => exact List.Perm.refl _
  | turn prev edge ih => exact (turn_perm ..).trans ih

theorem Reach.chain (h : Reach E p v q y) (hc : (p ++ [v]).IsChain (Adj E)) :
    (q ++ [y]).IsChain (Adj E) := by
  induction h with
  | base => exact hc
  | turn prev edge ih => exact turn_chain (fun _ _ => adj_symm) ih edge

theorem Reach.longest (h : Reach E p v q y) (hp : Longest U E p v) : Longest U E q y := by
  have hlen : q.length = p.length := by simpa using h.perm.length_eq
  refine ⟨⟨h.perm.nodup_iff.mpr hp.path.nodup, ?_, h.chain hp.path.chain⟩, ?_⟩
  · exact fun x hx => hp.path.supported x (h.perm.mem_iff.mp hx)
  · simpa [hlen] using hp.max_length

noncomputable def ends (E : ES V) (p : List V) (v : V) : Finset V := by
  classical
  exact (p ++ [v]).toFinset.filter (fun y => ∃ q, Reach E p v q y)

theorem mem_ends : y ∈ ends E p v ↔ ∃ q, Reach E p v q y := by
  classical
  rw [ends, Finset.mem_filter]
  refine ⟨And.right, fun ⟨q, h⟩ => ⟨?_, q, h⟩⟩
  exact List.mem_toFinset.mpr (h.perm.mem_iff.mp (by simp))

theorem Reach.end_mem (h : Reach E p v q y) : y ∈ ends E p v := mem_ends.mpr ⟨q, h⟩

/-- Consequence of edge persistence, in a form symmetric in the two path
neighbors: if either belongs to `A`, the other must belong to `B`. -/
def Controlled (A B : Finset V) (a b : V) : Prop :=
  (a ∈ A → b ∈ B) ∧ (b ∈ A → a ∈ B)

/-- When the pivot loses its old path neighbor `z`, that neighbor becomes an
attainable end. Thus the old edge certifies that the pivot is in `B`.
The other vertex of the new edge is the old end and hence in `B` too. -/
theorem Reach.controlled {B : Finset V} (h : Reach E p v q y)
    (hAB : ends E p v ⊆ B) (hc : (p ++ [v]).IsChain (Controlled (ends E p v) B)) :
    (q ++ [y]).IsChain (Controlled (ends E p v) B) := by
  induction h with
  | base => exact hc
  | @turn l t x z y prev edge ih =>
    have hz := (prev.turn edge).end_mem
    have hxz := List.isChain_iff_forall_rel_of_append_cons_cons.mp ih
      (show (l ++ x :: z :: t) ++ [y] = l ++ x :: z :: (t ++ [y]) by simp)
    exact turn_chain (fun _ _ h => And.symm h) ih
      ⟨fun _ => hAB prev.end_mem, fun _ => hxz.2 hz⟩

end EG.Rotation
