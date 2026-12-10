import Submission.EGOneDefs
import Submission.EGPathPack

/-! # Chopping a linear path packing into guests with ends in a vertex cover

Split off exactly `D` edges at a time, retaining the common pivot in both chunks.
Each raw chunk costs one unit of the piece budget, even if trimming leaves no edge.
Trimming drops at most one vertex per end because every edge meets the cover.
-/

namespace EG.One
open PathPack
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private theorem vertex_of_edge {p : List V} {e : Sym2 V} {x : V}
    (he : e ∈ edges p) (hx : x ∈ e) : x ∈ p := by
  match p with
  | [] | [_] => simp [edges] at he
  | a :: b :: t =>
    rw [edges, Multiset.mem_add, Multiset.mem_singleton] at he
    rcases he with rfl | he
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    · exact .tail _ (vertex_of_edge he hx)

omit [DecidableEq V] in
private theorem edges_nodup {p : List V} (hp : p.Nodup) : (edges p).Nodup := by
  match p with
  | [] | [_] => simp [edges]
  | a :: b :: t =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hp
    rw [edges, Multiset.singleton_add, Multiset.nodup_cons]
    exact ⟨fun h ↦ ha (vertex_of_edge h (Sym2.mem_mk_left a b)), edges_nodup ht⟩

omit [DecidableEq V] in
private theorem edges_card (p : List V) : (edges p).card = p.length - 1 := by
  match p with
  | [] | [_] => simp [edges]
  | a :: b :: t => simp [edges, edges_card (b :: t), Nat.add_comm]

private theorem path_card {p : List V} (hp : p.Nodup) : (pathEdges p).card = p.length - 1 := by
  rw [← edges_toFinset, Multiset.toFinset_card_of_nodup (edges_nodup hp), edges_card]

private theorem pivot_partition (a b : List V) (x : V) (hp : (a ++ x :: b).Nodup) :
    pathEdges (a ++ x :: b) = pathEdges (a ++ [x]) ∪ pathEdges (x :: b) ∧
    Disjoint (pathEdges (a ++ [x])) (pathEdges (x :: b)) := by
  have e := edges_pivot a b x
  have h := edges_nodup hp
  rw [e] at h
  exact ⟨by simpa using congrArg Multiset.toFinset e,
    by simpa using Multiset.disjoint_toFinset.mpr (Multiset.nodup_add.mp h).2.2⟩

/-- Trim just the front. A surviving last vertex is still the old last vertex. -/
private theorem clip_front (S : Finset V) (p : List V) (hn : p.Nodup) (hc : cover (pathEdges p) S) :
    ∃ q : List V, q.Nodup ∧ q.length ≤ p.length ∧ p.length ≤ q.length + 1 ∧
      pathEdges q ⊆ pathEdges p ∧ (∀ x, q.head? = some x → x ∈ S) ∧
      ∀ x, q.getLast? = some x → p.getLast? = some x := by
  cases p with
  | nil => exact ⟨[], by simp⟩
  | cons a t =>
    by_cases ha : a ∈ S
    · exact ⟨a :: t, hn, le_rfl, Nat.le_succ _, by rfl, by simp [ha], fun _ h ↦ h⟩
    cases t with
    | nil => exact ⟨[], by simp [pathEdges]⟩
    | cons b t =>
      obtain ⟨v, hv, he⟩ := hc s(a,b) (by simp [pathEdges])
      have hb : b ∈ S := by
        rcases Sym2.mem_iff.mp he with rfl | rfl
        · exact (ha hv).elim
        · exact hv
      exact ⟨b :: t, (List.nodup_cons.mp hn).2, Nat.le_succ _, le_rfl,
        Finset.subset_insert .., by simp [hb], by simp⟩

/-- A packing in a particular edge set. The budget `k` counts raw chunks, not just
those which survive trimming, so a discarded chunk is still charged for its loss. -/
private structure Pieces (S : Finset V) (D : ℕ) (E : Finset (Sym2 V))
    (P : Finset (List V)) (k : ℕ) : Prop where
  ok : ∀ p ∈ P, p.Nodup ∧ 2 ≤ p.length ∧ p.length ≤ D + 1 ∧
    ∀ x, p.head? = some x ∨ p.getLast? = some x → x ∈ S
  inside : P.biUnion pathEdges ⊆ E
  disj : (P : Set (List V)).PairwiseDisjoint pathEdges
  count : P.card ≤ k
  retained : E.card ≤ (P.biUnion pathEdges).card + 2 * k

private theorem Pieces.union {S : Finset V} {D k j : ℕ} {E F : Finset (Sym2 V)}
    {P Q : Finset (List V)} (h : Pieces S D E P k) (g : Pieces S D F Q j) (hd : Disjoint E F) :
    Pieces S D (E ∪ F) (P ∪ Q) (k + j) := by
  have sub {p} (hp : p ∈ P) := (Finset.subset_biUnion_of_mem pathEdges hp).trans h.inside
  have sub' {q} (hq : q ∈ Q) := (Finset.subset_biUnion_of_mem pathEdges hq).trans g.inside
  refine ⟨?_, ?_, ?_, (Finset.card_union_le ..).trans (Nat.add_le_add h.count g.count), ?_⟩
  · intro p hp
    exact (Finset.mem_union.mp hp).elim (h.ok p) (g.ok p)
  · rw [Finset.union_biUnion]; exact Finset.union_subset_union h.inside g.inside
  · intro p hp q hq ne
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · exact h.disj hp hq ne
    · exact hd.mono (sub hp) (sub' hq)
    · exact hd.symm.mono (sub' hp) (sub hq)
    · exact g.disj hp hq ne
  · rw [Finset.card_union_of_disjoint hd, Finset.union_biUnion,
      Finset.card_union_of_disjoint (hd.mono h.inside g.inside)]
    have := h.retained; have := g.retained; omega

/-- A single short chunk: trim it on both sides, then discard it if it has no edge. -/
private theorem short_chunk (S : Finset V) (D : ℕ) (p : List V) (hp : p.Nodup)
    (hlen : p.length ≤ D + 1) (hc : cover (pathEdges p) S) :
    ∃ P, Pieces S D (pathEdges p) P 1 := by
  obtain ⟨t, ht, htp, hpt, hEt, hhead, _⟩ := clip_front S p hp hc
  have rev : pathEdges t.reverse = pathEdges t := by simp [← edges_toFinset]
  have hc' : cover (pathEdges t.reverse) S := by
    rw [rev]; exact fun e he ↦ hc e (hEt he)
  obtain ⟨q, hq, hqt, htq, hEq, hfront, hback⟩ := clip_front S t.reverse (by simpa using ht) hc'
  rw [rev] at hEq
  simp only [List.length_reverse] at hqt htq
  have hlen' : q.length ≤ D + 1 := hqt.trans (htp.trans hlen)
  have loss : (pathEdges p).card ≤ (pathEdges q).card + 2 := by
    rw [path_card hp, path_card hq]; omega
  by_cases htwo : 2 ≤ q.length
  · refine ⟨{q}, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.mem_singleton, forall_eq]
      refine ⟨hq, htwo, hlen', fun x h ↦ h.elim (hfront x) (fun h ↦ hhead x ?_)⟩
      simpa using hback x h
    · simpa using hEq.trans hEt
    · simp
    · simp
    · simpa using loss
  · have hz : (pathEdges q).card = 0 := by rw [path_card hq]; omega
    exact ⟨∅, by simp, by simp, by simp, by simp, by simpa [hz] using loss⟩

omit [DecidableEq V] in
private theorem split_form (p : List V) (D : ℕ) (h : D < p.length) :
    ∃ (a : List V) (x : V) (b : List V), p = a ++ x :: b ∧ a.length = D := by
  obtain ⟨x, b, he⟩ := List.exists_cons_of_ne_nil (mt List.drop_eq_nil_iff.mp h.not_ge)
  exact ⟨p.take D, x, b, by rw [← he, List.take_append_drop], List.length_take_of_le h.le⟩

/-- Peel off full chunks of `D` edges. Only the last chunk needs a budget allowance
not paid out of the edge count of this path. -/
private theorem chop_path (S : Finset V) (D : ℕ) (hD : 1 ≤ D) (p : List V)
    (hp : p.Nodup) (hc : cover (pathEdges p) S) :
    ∃ P k, Pieces S D (pathEdges p) P k ∧ k * D ≤ (pathEdges p).card + D := by
  by_cases hshort : p.length ≤ D + 1
  · obtain ⟨P, hP⟩ := short_chunk S D p hp hshort hc
    exact ⟨P, 1, hP, by simp⟩
  obtain ⟨a, x, b, rfl, hlen⟩ := split_form p D (by omega)
  have ha : (a ++ [x]).Nodup := List.Nodup.of_append_left
    (show ((a ++ [x]) ++ b).Nodup by simpa [List.append_assoc] using hp)
  have hb := (List.nodup_append'.mp hp).2.1
  obtain ⟨he, hd⟩ := pivot_partition a b x hp
  rw [he] at hc ⊢
  obtain ⟨P, hP⟩ := short_chunk S D (a ++ [x]) ha (by simp [hlen])
    (fun e h ↦ hc e (Finset.mem_union_left _ h))
  obtain ⟨Q, k, hQ, hk⟩ := chop_path S D hD (x :: b) hb (fun e h ↦ hc e (Finset.mem_union_right _ h))
  refine ⟨P ∪ Q, 1 + k, hP.union hQ hd, ?_⟩
  rw [add_mul, one_mul, Finset.card_union_of_disjoint hd, path_card ha]
  simp only [List.length_append, hlen, List.length_singleton, Nat.add_sub_cancel]
  omega
termination_by p.length
decreasing_by simp_all only [List.length_append, List.length_cons]; omega

/-- Sum the individual budgets over an edge-disjoint family of paths. -/
private theorem chop_pack (S : Finset V) (D : ℕ) (hD : 1 ≤ D) (A : Finset (List V))
    (hn : ∀ p ∈ A, p.Nodup) (hd : (A : Set (List V)).PairwiseDisjoint pathEdges)
    (hc : cover (A.biUnion pathEdges) S) :
    ∃ P k, Pieces S D (A.biUnion pathEdges) P k ∧
      k * D ≤ (A.biUnion pathEdges).card + A.card * D := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, 0, ⟨by simp, by simp, by simp, by simp, by simp⟩, by simp⟩
  | @insert p A hp ih =>
    have hmem := Finset.mem_insert_self p A
    have inc := Finset.subset_insert p A
    have dis : Disjoint (pathEdges p) (A.biUnion pathEdges) :=
      (Finset.disjoint_biUnion_right ..).mpr fun q hq ↦ hd hmem (inc hq) (fun he ↦ hp (he.symm ▸ hq))
    rw [Finset.biUnion_insert] at hc ⊢
    obtain ⟨P, j, hP, hj⟩ := chop_path S D hD p (hn p hmem) (fun e he ↦ hc e (Finset.mem_union_left _ he))
    obtain ⟨Q, k, hQ, hk⟩ := ih (fun q hq ↦ hn q (inc hq)) (fun _ ha _ hb ne ↦ hd (inc ha) (inc hb) ne)
      (fun e he ↦ hc e (Finset.mem_union_right _ he))
    refine ⟨P ∪ Q, j + k, hP.union hQ dis, ?_⟩
    rw [Finset.card_union_of_disjoint dis, Finset.card_insert_of_notMem hp, add_mul, add_mul, one_mul]
    omega

/-- A path with at least one edge has an incident edge at every one of its vertices. -/
private theorem exists_incident (p : List V) (x : V) (hlen : 2 ≤ p.length) (hx : x ∈ p) :
    ∃ e ∈ pathEdges p, x ∈ e := by
  match p with
  | [] | [_] => simp at hlen
  | a :: b :: t =>
    by_cases hab : x = a ∨ x = b
    · exact ⟨s(a,b), by simp [pathEdges], Sym2.mem_iff.mpr hab⟩
    have hx' := (List.mem_cons.mp hx).resolve_left (fun h ↦ hab (.inl h))
    have hpos := List.length_pos_of_mem ((List.mem_cons.mp hx').resolve_left (fun h ↦ hab (.inr h)))
    obtain ⟨e, he, hxe⟩ := exists_incident (b :: t) x (Nat.succ_le_succ hpos) hx'
    exact ⟨e, Finset.mem_insert_of_mem he, hxe⟩

/-- Select one incident edge per occurrence. Different paths cannot select the same edge. -/
private theorem occ_bound (E : Finset (Sym2 V)) (P : Finset (List V)) (x : V)
    (hlen : ∀ p ∈ P, 2 ≤ p.length) (hi : P.biUnion pathEdges ⊆ E)
    (hd : (P : Set (List V)).PairwiseDisjoint pathEdges) :
    (P.filter (fun p ↦ x ∈ p)).card ≤ deg E x := by
  classical
  let A := P.filter (fun p ↦ x ∈ p)
  let B := E.filter (fun e ↦ x ∈ e)
  have sel (p : A) : ∃ e : B, e.val ∈ pathEdges p.val := by
    obtain ⟨hp, hx⟩ := Finset.mem_filter.mp p.property
    obtain ⟨e, he, hxe⟩ := exists_incident p.val x (hlen _ hp) hx
    exact ⟨⟨e, Finset.mem_filter.mpr ⟨hi (Finset.mem_biUnion.mpr ⟨_, hp, he⟩), hxe⟩⟩, he⟩
  choose f hf using sel
  have inj : Function.Injective f := by
    intro a b heq; apply Subtype.ext; by_contra ne
    have dis := hd (Finset.mem_filter.mp a.property).1 (Finset.mem_filter.mp b.property).1 ne
    exact Finset.disjoint_left.mp dis (hf a) (heq ▸ hf b)
  simpa [A, B, deg] using Fintype.card_le_of_injective f inj

/-- Sharper accounting for the guest packing: at most `2*n` raw chunks, each
losing at most two edges, and at most `D+1` vertices in each surviving path. -/
theorem guest_pack_tight (F : Finset (Sym2 V)) (S : Finset V) (n D : ℕ)
    (hs : simple F) (hc : cover F S) (hv : (verts F).card ≤ n) (hD : 1 ≤ D)
    (hm : F.card ≤ n * D) (hmax : ∀ v, deg F v ≤ D) :
    ∃ P : Finset (List V), Guests F S P D (D + 1) ∧ P.card ≤ 2 * n ∧
      (F \ P.biUnion pathEdges).card ≤ 4 * n := by
  obtain ⟨A, hcA, hA, hdA, heA, _⟩ := linear_path_pack F hs
  obtain ⟨P, k, hP, hk⟩ := chop_pack S D hD A (fun p hp ↦ (hA p hp).1) hdA (heA ▸ hc)
  rw [heA] at hP hk
  have hk' : k ≤ 2 * n := by
    apply Nat.le_of_mul_le_mul_right _ hD
    calc k * D ≤ F.card + A.card * D := hk
      _ ≤ n * D + n * D := Nat.add_le_add hm (Nat.mul_le_mul_right D (hcA.trans hv))
      _ = (2 * n) * D := by ring
  have htwo := fun p hp ↦ (hP.ok p hp).2.1
  refine ⟨P, ⟨fun p hp ↦ ⟨(hP.ok p hp).1, htwo p hp⟩, fun p hp ↦ (hP.ok p hp).2.2.1,
    hP.inside, hP.disj, fun p hp ↦ (hP.ok p hp).2.2.2,
    fun x ↦ (occ_bound F P x htwo hP.inside hP.disj).trans (hmax x)⟩, hP.count.trans hk', ?_⟩
  rw [Finset.card_sdiff_of_subset hP.inside]
  have := hP.retained; omega

/-- Pack bounded-length simple guest paths with both endpoints in `S`. -/
theorem guest_pack (F : Finset (Sym2 V)) (S : Finset V) (n D : ℕ)
    (hs : simple F) (hc : cover F S) (hv : (verts F).card ≤ n) (hD : 1 ≤ D)
    (hm : F.card ≤ n * D) (hmax : ∀ v, deg F v ≤ D) :
    ∃ P : Finset (List V), Guests F S P D (2 * D + 2) ∧ P.card ≤ 10 * n ∧
      (F \ P.biUnion pathEdges).card ≤ 20 * n := by
  obtain ⟨P, hP, hcard, hleft⟩ := guest_pack_tight F S n D hs hc hv hD hm hmax
  exact ⟨P, ⟨hP.proper, fun p hp ↦ (hP.len p hp).trans (by omega), hP.inside, hP.disj,
    hP.ends, hP.occ⟩, by omega, by omega⟩

end EG.One
