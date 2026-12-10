import Submission.CircPartitionPath

/-! A local separator obtained by rotating the moving end of a longest path.
The closed neighbourhood of the reachable ends has order at most three times
the number of ends, and all the ends belong to one bounded window. -/
namespace EG184.CircSep

open Finset Kernel

/-- The vertices needed for all edges incident to `S`. -/
def hull (E : ES) (S : Block) : Block := S ∪ S.biUnion (nb E)

lemma mem_hull_of_edge {E : ES} {S : Block} {x y : ℕ} (hx : x ∈ S) (he : s(x,y) ∈ E) :
    y ∈ hull E S := mem_union_right _ (mem_biUnion.mpr ⟨x, hx, mem_nb.mpr he⟩)

open scoped Classical in
private noncomputable def tips (E : ES) (p : List ℕ) : Block :=
  p.toFinset.filter fun a => ∃ l, Reach E p (a :: l)

private lemma Reach.tip_mem {E : ES} {p : List ℕ} {a : ℕ} {l : List ℕ} (h : Reach E p (a :: l)) :
    a ∈ tips E p := by
  classical
  exact mem_filter.mpr ⟨List.mem_toFinset.mpr (h.perm.subset (by simp)), _, h⟩

/-- Ends and their neighbours on the *original* path. -/
private noncomputable abbrev rim (E : ES) (p : List ℕ) := hull (pathEdges p) (tips E p)

private def Tracked (E : ES) (p : List ℕ) (e : Sym2 ℕ) : Prop :=
  e ∈ pathEdges p ∨ ∀ v ∈ e, v ∈ rim E p

private lemma Tracked.other {E : ES} {p : List ℕ} {x y : ℕ} (h : Tracked E p s(x,y))
    (hx : x ∈ tips E p) : y ∈ rim E p := by
  rcases h with he | hr
  · exact mem_hull_of_edge hx he
  · exact hr _ (Sym2.mem_mk_right ..)

/-- Each newly introduced edge lies entirely in the rim: the pivot was
on a previously tracked edge with the *new* moving end. -/
private lemma Reach.tracked {E : ES} {p q : List ℕ} (h : Reach E p q) :
    ∀ e ∈ pathEdges q, Tracked E p e := by
  induction h with
  | start => exact fun _ he => Or.inl he
  | @turn a b y u t hr hadj ih =>
    have hb : b ∈ tips E p := (hr.turn hadj).tip_mem
    have hy := (ih _ (pivot_edge a b y u t)).other hb
    intro e he
    rcases mem_insert.mp (turn_edges a b y u t he) with rfl | he
    · right
      intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact mem_union_left _ hr.tip_mem
      · exact hy
    · exact ih _ he

/-- If a neighbour of a reachable end lies on its path, it is in the rim:
rotate at that neighbour (nothing needs to move for a one-step prefix). -/
private lemma neighbour_in_rim {E : ES} {p : List ℕ} {a y : ℕ} {l : List ℕ}
    (hr : Reach E p (a :: l)) (hy : y ∈ a :: l) (hxy : s(a,y) ∈ E) : y ∈ rim E p := by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact mem_union_left _ hr.tip_mem
  obtain ⟨q, t, rfl, -⟩ := List.eq_append_cons_of_mem hy
  by_cases hq : q = []
  · subst q
    apply Tracked.other _ hr.tip_mem
    apply hr.tracked
    change s(a,y) ∈ walkE a (y :: t)
    simp
  · obtain ⟨u, b, rfl⟩ : ∃ (u : List ℕ) (b : ℕ), q = u ++ [b] :=
      ⟨_, _, (List.dropLast_append_getLast hq).symm⟩
    have hr' : Reach E p (a :: (u ++ b :: y :: t)) := by simpa using hr
    exact (hr'.tracked _ (pivot_edge a b y u t)).other (hr'.turn hxy).tip_mem

private structure Good (E : ES) (A : Block) (p : List ℕ) : Prop where
  nodup : p.Nodup
  within : p.toFinset ⊆ A
  edges : pathEdges p ⊆ E

private lemma Good.rotate {E : ES} {A : Block} {p q : List ℕ} (gp : Good E A p) (h : Reach E p q) :
    Good E A q := by
  refine ⟨h.perm.nodup_iff.mpr gp.nodup, ?_, h.edges gp.edges⟩
  intro x hx
  exact gp.within (List.mem_toFinset.mpr (h.perm.subset (List.mem_toFinset.mp hx)))

private lemma longest (E : ES) (A : Block) (hA : A.Nonempty) :
    ∃ a l, Good E A (a :: l) ∧ ∀ b t, Good E A (b :: t) → (b :: t).length ≤ (a :: l).length := by
  classical
  let P (n : ℕ) : Prop := ∃ a l, Good E A (a :: l) ∧ (a :: l).length = n
  obtain ⟨x, hx⟩ := hA
  have gone : Good E A [x] := ⟨by simp, by simpa using hx, by change walkE x [] ⊆ E; simp⟩
  have h1 : 1 ≤ A.card := card_pos.mpr ⟨x, hx⟩
  have hfound : P (Nat.findGreatest P A.card) := Nat.findGreatest_spec h1 ⟨x, [], gone, rfl⟩
  obtain ⟨a, l, gp, hlen⟩ := hfound
  refine ⟨a, l, gp, ?_⟩
  intro b t gq
  rw [hlen]
  apply Nat.le_findGreatest ?_ (show P _ from ⟨b, t, gq, rfl⟩)
  rw [← List.toFinset_card_of_nodup gq.nodup]
  exact card_le_card gq.within

private lemma neighbour_on_path {E : ES} {A : Block} {p : List ℕ} {a : ℕ} {l : List ℕ}
    (hA : verts E ⊆ A) (gp : Good E A p) (hmax : ∀ b t, Good E A (b :: t) → (b :: t).length ≤ p.length)
    (hr : Reach E p (a :: l)) {y : ℕ} (hy : s(a,y) ∈ E) : y ∈ a :: l := by
  by_contra hmiss
  have gq := gp.rotate hr
  have gext : Good E A (y :: a :: l) := by
    refine ⟨List.nodup_cons.mpr ⟨hmiss, gq.nodup⟩, ?_, ?_⟩
    · rw [List.toFinset_cons]; exact insert_subset (hA (right_v hy)) gq.within
    · change walkE y (a :: l) ⊆ E
      rw [walk_cons]; exact insert_subset (swap_mem.mp hy) gq.edges
  have hh := hmax y _ gext
  rw [List.length_cons, hr.perm.length_eq] at hh
  omega

/-- There is a nonempty set whose entire closed neighbourhood can be paid
for by the set itself and fits inside the prescribed order bound. -/
theorem separator (E : ES) (A : Block) (L : ℕ) (ha : A.Nonempty) (hA : verts E ⊆ A)
    (hL : 2 ≤ L) (hc : ∀ C ⊆ E, Circ C → C.card ≤ L) :
    ∃ S : Block, S.Nonempty ∧ S ⊆ A ∧ (hull E S).card ≤ 3*L ∧ (hull E S).card ≤ 3*S.card := by
  classical
  obtain ⟨a, l, gp, hmax⟩ := longest E A ha
  let S := tips E (a :: l)
  have hne : S.Nonempty := ⟨a, (Reach.start : Reach E (a :: l) (a :: l)).tip_mem⟩
  have hSA : S ⊆ A := (filter_subset ..).trans gp.within
  have hwin : S ⊆ ((a :: l).take L).toFinset := by
    intro x hx
    obtain ⟨t, hr⟩ := (mem_filter.mp hx).2
    rw [← hr.window hc gp.nodup gp.edges, List.take_cons (by omega)]
    simp
  have hsmall : S.card ≤ L :=
    (card_le_card hwin).trans ((List.toFinset_card_le _).trans (List.length_take_le ..))
  have himage : S.biUnion (nb E) ⊆ rim E (a :: l) := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := mem_biUnion.mp hy
    obtain ⟨t, hr⟩ := (mem_filter.mp hx).2
    have he := mem_nb.mp hy
    exact neighbour_in_rim hr (neighbour_on_path hA gp hmax hr he) he
  have hrim : hull E S ⊆ rim E (a :: l) := union_subset subset_union_left himage
  have hdeg := card_biUnion_le_card_mul S (nb (walkE a l)) 2 (fun x _ => path_degree a x l gp.nodup)
  have hsize : (hull E S).card ≤ 3*S.card := calc
    _ ≤ (rim E (a :: l)).card := card_le_card hrim
    _ ≤ S.card + (S.biUnion (nb (walkE a l))).card := card_union_le ..
    _ ≤ _ := by omega
  exact ⟨S, hne, hSA, by omega, hsize⟩

end EG184.CircSep
