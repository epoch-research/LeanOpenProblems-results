import Submission.E184.LiftPiece

/-! # Reading alternating turns from an ordinary bipartite `Cost`

A slot `(b,r)` encodes the unordered edge `{inl b, inr r}`. In a cycle
of these edges the colors alternate. Rotate once if necessary and parse the
list from a right vertex, two vertices per turn, retaining the closing edge.
-/

namespace Erdos184.EG.Lift

variable {L R : Type*}

/-- Realization of an ordered incidence as an unordered edge in the disjoint sum. -/
def bipEdge (p : L × R) : Sym2 (L ⊕ R) := s(Sum.inl p.1, Sum.inr p.2)

lemma bipEdge_injective : Function.Injective (bipEdge (L := L) (R := R)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [bipEdge, Sym2.eq_iff] using h

private def Cross : L ⊕ R → L ⊕ R → Prop
  | .inl _, .inr _ | .inr _, .inl _ => True
  | _, _ => False

private def encode (ts : List (Turn L R)) : List (L ⊕ R) :=
  ts.flatMap fun t ↦ [Sum.inr t.src, Sum.inl t.bank]

private lemma parse (x y : R) (l : List (L ⊕ R))
    (h : (Sum.inr x :: l ++ [Sum.inr y]).IsChain Cross) :
    ∃ ts : List (Turn L R), Linked ts x y ∧ encode ts = Sum.inr x :: l := by
  cases l with
  | nil => exact False.elim h.rel
  | cons a l =>
    cases a with
    | inr a => exact False.elim h.rel
    | inl b =>
      cases l with
      | nil => exact ⟨[⟨b,(x,y)⟩], ⟨rfl,rfl⟩, rfl⟩
      | cons a l =>
        cases a with
        | inl a => exact False.elim h.tail.rel
        | inr r =>
          obtain ⟨ts,hl,he⟩ := parse r y l h.tail.tail
          refine ⟨⟨b,(x,r)⟩ :: ts, ⟨rfl,hl⟩, ?_⟩
          change Sum.inr x :: Sum.inl b :: encode ts = _
          rw [he]

private lemma linked_head {ts : List (Turn L R)} {x y : R} (h : Linked ts x y) :
    x ∈ ts.map Turn.src ++ [y] := by
  cases ts with
  | nil => simp [show x = y from h]
  | cons t ts => simp [h.1]

private lemma distinct_open {ts : List (Turn L R)} {x y : R} (h : Linked ts x y)
    (hn : (ts.map Turn.src ++ [y]).Nodup) : ∀ t ∈ ts, t.src ≠ t.dst := by
  induction ts generalizing x with
  | nil => simp
  | cons t ts ih =>
    have hf := List.nodup_cons.mp hn
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact fun he ↦ hf.1 (he ▸ linked_head h.2)
    · exact ih h.2 hf.2 u hu

private lemma distinct_closed {ts : List (Turn L R)} {x : R} (h : Linked ts x x)
    (hl : 2 ≤ ts.length) (hn : (ts.map Turn.src).Nodup) : ∀ t ∈ ts, t.src ≠ t.dst := by
  cases ts with
  | nil => simp at hl
  | cons t ts =>
    have hx : t.src = x := h.1
    have ht := h.2
    have hn' : (ts.map Turn.src ++ [x]).Nodup := by
      apply List.nodup_append_comm.mpr
      simpa [← hx] using hn
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · cases ts with
      | nil => simp at hl
      | cons v ts =>
        have he : v.src = u.dst := ht.1
        exact fun he' ↦ (List.nodup_cons.mp hn).1 (by simp [← he, he'])
    · exact distinct_open ht hn' u hu

private lemma length_encode (ts : List (Turn L R)) : (encode ts).length = 2 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => change (Sum.inr t.src :: Sum.inl t.bank :: encode ts).length = _; simp [ih]; omega

private lemma colors_nodup {ts : List (Turn L R)} (h : (encode ts).Nodup) :
    (ts.map Turn.bank).Nodup ∧ (ts.map Turn.src).Nodup := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    change (Sum.inr t.src :: Sum.inl t.bank :: encode ts).Nodup at h
    obtain ⟨ha,h⟩ := List.nodup_cons.mp h
    obtain ⟨hb,h⟩ := List.nodup_cons.mp h
    obtain ⟨hb',ha'⟩ := ih h
    refine ⟨List.nodup_cons.mpr ⟨?_,hb'⟩, List.nodup_cons.mpr ⟨?_,ha'⟩⟩
    · intro hm
      obtain ⟨u,hu,he⟩ := List.mem_map.mp hm
      exact hb (List.mem_flatMap.mpr ⟨u,hu,by simp [he]⟩)
    · intro hm
      obtain ⟨u,hu,he⟩ := List.mem_map.mp hm
      exact ha (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u,hu,by simp [he]⟩))

variable [DecidableEq L] [DecidableEq R]

private lemma cross_of_mem {E : Finset (L × R)} {x y : L ⊕ R} (h : s(x,y) ∈ E.image bipEdge) :
    Cross x y := by
  obtain ⟨⟨a,b⟩,_,he⟩ := Finset.mem_image.mp h
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> trivial

private lemma cross_chain {E : Finset (L × R)} :
    ∀ l : List (L ⊕ R), pathEdges l ⊆ E.image bipEdge → l.IsChain Cross
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: b :: l, h => .cons_cons (cross_of_mem (h (Finset.mem_insert_self ..)))
      (cross_chain (b :: l) ((Finset.subset_insert ..).trans h))

/-- The last row of a walk is included for computing path edges, but is not
part of `encode ts`. This identity also holds for an open chain. -/
private lemma encode_edges {ts : List (Turn L R)} {x y : R} (hc : Linked ts x y) :
    pathEdges (encode ts ++ [Sum.inr y]) = (ts.toFinset.biUnion Turn.slots).image bipEdge := by
  induction ts generalizing x with
  | nil => simp [encode]
  | cons t ts ih =>
    have ht := ih hc.2
    have hw : ∃ ws, encode ts ++ [Sum.inr y] = Sum.inr t.dst :: ws := by
      cases ts with
      | nil => exact ⟨[], by simp [encode, show t.dst = y from hc.2]⟩
      | cons v vs => exact ⟨_, by change Sum.inr v.src :: _ = _; rw [hc.2.1]⟩
    obtain ⟨ws,hw⟩ := hw
    change pathEdges (Sum.inr t.src :: Sum.inl t.bank :: (encode ts ++ [Sum.inr y])) = _
    rw [hw, pathEdges_cons_cons, pathEdges_cons_cons, ← hw, ht]
    simp [Turn.slots, bipEdge, Sym2.eq_swap (a := Sum.inr t.src) (b := Sum.inl t.bank)]

private lemma cycle_rotate {a b : L ⊕ R} (l : List (L ⊕ R)) :
    cycleEdges ((b :: l) ++ [a]) = cycleEdges (a :: b :: l) := by
  have hw := pathEdges_join (b :: l) a [b]
  simpa [cycleEdges, List.append_assoc, Finset.union_insert] using hw

private lemma read_right {E : Finset (L × R)} (r : R) (l : List (L ⊕ R))
    (hn : (Sum.inr r :: l).Nodup) (hl : 3 ≤ (Sum.inr r :: l).length)
    (hs : cycleEdges (Sum.inr r :: l) ⊆ E.image bipEdge) :
    ∃ q : QPiece L R, q.Good ∧ q.slots.image bipEdge = cycleEdges (Sum.inr r :: l) := by
  have hchain := cross_chain _ hs
  obtain ⟨ts,hlink,he⟩ := parse r r l hchain
  have hn' := colors_nodup (he ▸ hn)
  have hlen : 2 ≤ ts.length := by have hz := length_encode ts; rw [he] at hz; omega
  refine ⟨.cycle ts, ⟨⟨r,hlink⟩,hlen,hn'.1,hn'.2,distinct_closed hlink hlen hn'.2⟩, ?_⟩
  have h := encode_edges hlink
  rw [he] at h
  exact h.symm

private lemma read_piece {E : Finset (L × R)} {s : ESet (L ⊕ R)} (hp : IsPiece s)
    (hs : s ⊆ E.image bipEdge) : ∃ q : QPiece L R, q.Good ∧ q.slots.image bipEdge = s := by
  rcases hp with ⟨u,v,_,rfl⟩ | ⟨l,hn,hl,rfl⟩
  · obtain ⟨⟨b,r⟩,_,he⟩ := Finset.mem_image.mp (hs (Finset.mem_singleton_self _))
    exact ⟨.single b r, trivial, by simp [QPiece.slots, he]⟩
  · match l with
    | [] => simp at hl
    | [.inl _] => simp at hl
    | .inr r :: l => exact read_right r l hn hl hs
    | .inl b :: a :: l =>
      cases a with
      | inl c => exact False.elim (cross_of_mem (hs (Finset.mem_insert_self ..)))
      | inr r =>
        have he := cycle_rotate (a := Sum.inl b) (b := Sum.inr r) l
        rw [← he] at hs ⊢
        simp only [List.cons_append] at hs ⊢
        apply read_right (E := E) r (l ++ [Sum.inl b])
        · simpa only [List.cons_append] using
            (List.nodup_append_comm (l₁ := Sum.inr r :: l) (l₂ := [Sum.inl b])).mpr hn
        · simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hl
        · exact hs

/-- **Bipartite conversion**, without cost loss and without any finiteness
assumption on the ambient left and right types. -/
theorem QCost.of_cost {E : Finset (L × R)} {k : ℕ} (h : Cost (E.image bipEdge) k) : QCost E k := by
  classical
  obtain ⟨D,hD,hd,hcov,hk⟩ := h
  have one (s) (hs : s ∈ D) := read_piece (hD s hs) (hcov ▸ Finset.subset_biUnion_of_mem id hs)
  let : Nonempty (QPiece L R) := ⟨.cycle []⟩
  choose! q hq he using one
  refine ⟨D.image q, ?_, ?_, ?_, Finset.card_image_le.trans hk⟩
  · intro p hp
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
    exact hq s hs
  · intro p hp p' hp' hne
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨s',hs',rfl⟩ := Finset.mem_image.mp hp'
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    have ha := Finset.mem_image_of_mem bipEdge ht
    have hb := Finset.mem_image_of_mem bipEdge ht'
    rw [he s hs] at ha
    rw [he s' hs'] at hb
    exact Finset.disjoint_left.mp (hd hs hs' (fun e ↦ hne (congrArg q e))) ha hb
  · apply Finset.image_injective bipEdge_injective
    rw [Finset.image_biUnion, Finset.biUnion_image, ← hcov]
    exact Finset.biUnion_congr rfl he

section Relabel
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

private lemma pathEdges_map (g : X → Y) : ∀ l : List X,
    pathEdges (l.map g) = (pathEdges l).image (Sym2.map g)
  | [] => by simp
  | [x] => by simp
  | x :: z :: l => by simp only [List.map_cons, pathEdges_cons_cons, Finset.image_insert,
      Sym2.map_mk, ← pathEdges_map g (z :: l)]

private lemma cycleEdges_map (g : X → Y) (l : List X) :
    cycleEdges (l.map g) = (cycleEdges l).image (Sym2.map g) := by
  cases l with
  | nil => simp [cycleEdges]
  | cons x xs => simpa [cycleEdges] using pathEdges_map g ((x :: xs) ++ [x])

/-- Push forward a `Cost` along any injective vertex map. In particular the finite
active subtypes of the two sides can be included in larger ambient types. -/
theorem cost_image {E : ESet X} {k : ℕ} (h : Cost E k) (g : X → Y) (hg : Function.Injective g) :
    Cost (E.image (Sym2.map g)) k := by
  classical
  obtain ⟨D,hp,hd,hc,hk⟩ := h
  let m (s : ESet X) := s.image (Sym2.map g)
  refine ⟨D.image m, ?_, ?_, ?_, Finset.card_image_le.trans hk⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    rcases hp s hs with ⟨x,y,hxy,rfl⟩ | ⟨l,hn,hl,rfl⟩
    · exact Or.inl ⟨g x,g y,hg.ne hxy,by simp [m]⟩
    · exact Or.inr ⟨l.map g,hn.map hg,by simpa using hl,(cycleEdges_map g l).symm⟩
  · intro t ht t' ht' hne
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨s',hs',rfl⟩ := Finset.mem_image.mp ht'
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp he'
    obtain rfl := Sym2.map.injective hg hba
    exact Finset.disjoint_left.mp (hd hs hs' (fun h ↦ hne (congrArg m h))) ha hb
  · rw [← hc, Finset.image_biUnion, Finset.biUnion_image]
    rfl

end Relabel
end Erdos184.EG.Lift
