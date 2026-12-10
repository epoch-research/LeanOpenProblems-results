import Submission.EGGlobalDefs

/-! # Longest paths and the Pósa endpoint bound -/

namespace EG

variable {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)}

/-- A finite nonempty edge set has a longest path, even if the ambient vertex type is infinite. -/
theorem exists_longest (he : E.Nonempty) : ∃ p, Longest E p := by
  classical
  obtain ⟨e, heE⟩ := he
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
  have hvE : v ∈ verts E := Finset.mem_biUnion.mpr ⟨e, heE, hv⟩
  let P (k : ℕ) := ∃ q : List V, q.length = k ∧ q.Nodup ∧ q.IsChain (adj E) ∧
    q.toFinset ⊆ verts E
  have h1 : P 1 := ⟨[v], rfl, by simp, .singleton _, by simpa using hvE⟩
  have hb : 1 ≤ (verts E).card := Finset.card_pos.mpr ⟨v, hvE⟩
  obtain ⟨p, hk, hnd, hc, hvp⟩ := Nat.findGreatest_spec (P := P) hb h1
  have hpos := Nat.le_findGreatest (P := P) hb h1
  refine ⟨p, ?_, hnd, hc, hvp, ?_⟩
  · rintro rfl
    simp at hk
    omega
  · intro q hq hqc hqv
    have hlen := Finset.card_le_card hqv
    rw [List.toFinset_card_of_nodup hq] at hlen
    rw [hk]
    exact Nat.le_findGreatest hlen (show P q.length from ⟨q, rfl, hq, hqc, hqv⟩)

section

omit [DecidableEq V]

private theorem adj_flip {u w : V} (h : adj E u w) : adj E w u := by
  change s(w, u) ∈ E
  rwa [Sym2.eq_swap (a := w) (b := u)]

/-- For a symmetric chain condition, reversing a prefix only requires checking the new bridge. -/
private theorem chain_turn {R : V → V → Prop} (hsymm : ∀ ⦃u w⦄, R u w → R w u)
    {v z : V} {a b : List V} (hc : ((v :: a) ++ z :: b).IsChain R) (hbridge : R v z) :
    ((v :: a).reverse ++ z :: b).IsChain R := by
  refine List.IsChain.append ?_ hc.right_of_append ?_
  · exact List.isChain_reverse.mpr (hc.left_of_append.imp fun _ _ h ↦ hsymm h)
  · simpa only [List.getLast?_reverse, List.head?_cons, Option.mem_some_iff,
      forall_eq'] using hbridge

/-- Rotations preserve the multiset of vertices. -/
theorem perm_of_rotations {p q : List V} (h : Relation.ReflTransGen (Rot E) p q) :
    p.Perm q := by
  induction h with
  | refl => rfl
  | tail _ hrot ih =>
    cases hrot with
    | turn v a z b ha hz =>
      exact ih.trans ((List.reverse_perm _).symm.append_right _)

private theorem chain_of_rotations {p q : List V} (hc : p.IsChain (adj E))
    (h : Relation.ReflTransGen (Rot E) p q) : q.IsChain (adj E) := by
  induction h with
  | refl => exact hc
  | tail _ hrot ih =>
    cases hrot with
    | turn v a z b ha hz => exact chain_turn (R := adj E) (fun {_ _} h' ↦ adj_flip h') ih hz

end

/-- Every rotation of a longest path, and every path reached by iterating rotations, is longest. -/
theorem Longest.of_rotations {p q : List V} (hp : Longest E p)
    (h : Relation.ReflTransGen (Rot E) p q) : Longest E q := by
  obtain ⟨hne, hnd, hc, hv, hmax⟩ := hp
  have hperm := perm_of_rotations h
  refine ⟨?_, hperm.nodup hnd, chain_of_rotations hc h, ?_, ?_⟩
  · rintro rfl
    exact hne (List.length_eq_zero_iff.mp hperm.length_eq)
  · rwa [← List.toFinset_eq_of_perm p q hperm]
  · intro r hr hrc hrv
    exact (hmax r hr hrc hrv).trans_eq hperm.length_eq

/-- A reachable head belongs to the endpoint finset: membership in the original list follows
from the fact that rotations permute its vertices. -/
theorem mem_ends_of_rotations {p t : List V} {x : V}
    (h : Relation.ReflTransGen (Rot E) p (x :: t)) : x ∈ ends E p := by
  classical
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, ⟨t, h⟩⟩
  exact (perm_of_rotations h).mem_iff.mpr List.mem_cons_self

/-- The original head witnesses nonemptiness of the endpoint set. -/
theorem Longest.ends_nonempty {p : List V} (hp : Longest E p) : (ends E p).Nonempty := by
  obtain ⟨v, t, rfl⟩ := List.exists_cons_of_ne_nil hp.1
  exact ⟨v, mem_ends_of_rotations (t := t) .refl⟩

/-- The endpoints of rotations are supported on the vertices of the graph. -/
theorem Longest.ends_subset_verts {p : List V} (hp : Longest E p) : ends E p ⊆ verts E := by
  classical
  exact (Finset.filter_subset _ _).trans hp.2.2.2.1

private theorem neighbor_on_path {x z : V} {t : List V} (hp : Longest E (x :: t))
    (hz : z ∈ verts E) (hadj : adj E x z) : z ∈ x :: t := by
  by_contra habs
  have hnd := List.nodup_cons.mpr ⟨habs, hp.2.1⟩
  have hc := hp.2.2.1.cons_cons (adj_flip hadj)
  have hv : (z :: x :: t).toFinset ⊆ verts E := by
    rw [List.toFinset_cons, Finset.insert_subset_iff]
    exact ⟨hz, hp.2.2.2.1⟩
  have hlen := hp.2.2.2.2 (z :: x :: t) hnd hc hv
  simp at hlen

private theorem head_mem_ends_of_rotations {p q : List V}
    (h : Relation.ReflTransGen (Rot E) p q) (hne : q ≠ []) : q.head hne ∈ ends E p := by
  cases q with
  | nil => contradiction
  | cons x t => exact mem_ends_of_rotations h

/-- The vertex immediately preceding a pivot is a reachable endpoint. If the prefix is a
singleton, it is already the current endpoint, and no rotation is needed. -/
private theorem predecessor_mem_ends {p a b : List V} {v w : V}
    (hr : Relation.ReflTransGen (Rot E) p ((v :: a) ++ w :: b)) (hadj : adj E v w) :
    (v :: a).getLast (List.cons_ne_nil _ _) ∈ ends E p := by
  have hr' : Relation.ReflTransGen (Rot E) p ((v :: a).reverse ++ w :: b) := by
    by_cases ha : a = []
    · simpa [ha] using hr
    · exact hr.tail (.turn v a w b ha hadj)
  have hrev : (v :: a).reverse ≠ [] := by simp
  simpa only [List.head_append_left hrev, List.head_reverse] using
    head_mem_ends_of_rotations hr' (by simp)

/-- A symmetric chain condition: an edge may not join `z` to an element of `S`. -/
private def separated (S : Finset V) (z u w : V) : Prop :=
  (u ∈ S → w ≠ z) ∧ (w ∈ S → u ≠ z)

/-- The key rotation invariant. If the original path separates `z` from all reachable heads,
so does every rotated path. A rotation at `z` itself is impossible: the predecessor of its
pivot becomes a reachable head, contradicting separation on the path *before* that rotation. -/
private theorem separated_of_rotations {p q : List V} {z : V} (hz : z ∉ ends E p)
    (h₀ : p.IsChain (separated (ends E p) z)) (h : Relation.ReflTransGen (Rot E) p q) :
    q.IsChain (separated (ends E p) z) := by
  induction h with
  | refl => exact h₀
  | tail hr hrot ih =>
    cases hrot with
    | turn v a w b ha hadj =>
      have hv : v ∈ ends E p := mem_ends_of_rotations (t := a ++ w :: b) hr
      have hu := predecessor_mem_ends hr hadj
      have hbridge := ih.rel_getLast_head_of_append (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      have hw : w ≠ z := hbridge.1 hu
      have hvz : v ≠ z := fun e ↦ hz (e ▸ hv)
      exact chain_turn (R := separated (ends E p) z) (fun {_ _} h' ↦ ⟨h'.2, h'.1⟩) ih
        ⟨fun _ ↦ hw, fun _ ↦ hvz⟩

/-- On a list without repetitions `nextOr` finds the successor at any displayed pair. -/
private theorem nextOr_of_pair {p l t : List V} {u w : V} (hn : p.Nodup)
    (e : p = l ++ u :: w :: t) : p.nextOr u u = w := by
  subst p
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨hv, hnd⟩ := List.nodup_cons.mp hn
    have huv : u ≠ v := by rintro rfl; exact hv (by simp)
    rw [List.cons_append, List.nextOr_cons_of_ne _ _ _ _ huv]
    exact ih hnd

private theorem separated_original {p : List V} {S : Finset V} {z : V} (hn : p.Nodup)
    (hf : z ∉ S.image (fun x ↦ p.nextOr x x)) (hb : z ∉ S.image (fun x ↦ p.reverse.nextOr x x)) :
    p.IsChain (separated S z) := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro u w l t e
  have e' : p.reverse = t.reverse ++ w :: u :: l.reverse := by
    simp [e, List.reverse_append, List.reverse_cons, List.append_assoc]
  constructor
  · intro hu hwz
    exact hf (Finset.mem_image.mpr ⟨u, hu, (nextOr_of_pair hn e).trans hwz⟩)
  · intro hw huz
    exact hb (Finset.mem_image.mpr ⟨w, hw, (nextOr_of_pair (List.nodup_reverse.mpr hn) e').trans huz⟩)

private theorem ball_subset_path_neighbors (hs : simple E) {p : List V} (hp : Longest E p) :
    ball E (ends E p) ⊆ ((ends E p ∪ (ends E p).image (fun x ↦ p.nextOr x x)) ∪
      (ends E p).image (fun x ↦ p.reverse.nextOr x x)) ∪ {p.getLast hp.1} := by
  classical
  intro z hz
  rw [Finset.mem_union, Finset.mem_singleton]
  by_cases hlast : z = p.getLast hp.1
  · exact Or.inr hlast
  left
  by_contra hbad
  simp only [Finset.mem_union, not_or] at hbad
  obtain ⟨⟨hzS, hf⟩, hb⟩ := hbad
  obtain ⟨hzV, x, hxS, hxz⟩ := Finset.mem_filter.mp ((Finset.mem_union.mp hz).resolve_left hzS)
  obtain ⟨t, hr⟩ := (Finset.mem_filter.mp hxS).2
  have hmem := neighbor_on_path (hp.of_rotations hr) hzV hxz
  have hzx : z ≠ x := by rintro rfl; exact hs z hxz
  obtain ⟨a, b, rfl, _⟩ := List.eq_append_cons_of_mem ((List.mem_cons.mp hmem).resolve_left hzx)
  have hr' : Relation.ReflTransGen (Rot E) p ((x :: a) ++ z :: b) := hr
  have hc := separated_of_rotations hzS (separated_original hp.2.1 hf hb) hr'
  have hbridge := hc.rel_getLast_head_of_append (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
  exact hbridge.1 (predecessor_mem_ends hr' hxz) rfl

/-- The closed neighborhood of the reachable heads of a longest path has size at most four
times the number of reachable heads. The two images account for successors and predecessors
on the original path; we reserve one additional place for its fixed last vertex. -/
theorem posa_card (hs : simple E) {p : List V} (hp : Longest E p) :
    (ball E (ends E p)).card ≤ 4 * (ends E p).card := by
  let S := ends E p
  let F := S.image (fun x ↦ p.nextOr x x)
  let B := S.image (fun x ↦ p.reverse.nextOr x x)
  let T : Finset V := {p.getLast hp.1}
  have hsub : ball E S ⊆ ((S ∪ F) ∪ B) ∪ T := ball_subset_path_neighbors hs hp
  have hball := Finset.card_le_card hsub
  have hSF := Finset.card_union_le S F
  have hSFB := Finset.card_union_le (S ∪ F) B
  have htotal := Finset.card_union_le ((S ∪ F) ∪ B) T
  have hF : F.card ≤ S.card := Finset.card_image_le
  have hB : B.card ≤ S.card := Finset.card_image_le
  have hT : T.card = 1 := Finset.card_singleton _
  have hpos : 0 < S.card := Finset.card_pos.mpr hp.ends_nonempty
  change (ball E S).card ≤ 4 * S.card
  omega

end EG
