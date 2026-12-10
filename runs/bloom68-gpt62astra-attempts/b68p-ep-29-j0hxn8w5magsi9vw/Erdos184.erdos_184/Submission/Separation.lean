import FormalConjecturesUtil

/-!
# Small separators from the absence of long cycles

`exists_balanced_separation` gives two nonadjacent sides, each of order at least
`⌈|W|/4⌉`, off a separator of size at most `t` when `8*t ≤ |W|`.
`exists_sparse_piece_split` iterates the split and gives an edge partition
with explicit bounds on the piece count, total order and shared vertices.
No finiteness is needed outside the input finset `W`.

We use depth first search on `W`. A stack is
listed newest first. A batch of completed branches at one stack frame can only
have outside neighbors among its first `t` ancestors: at discovery, an edge to
a more distant ancestor would close a long simple cycle. We combine batches at
*the same frame*, not batches finished at arbitrary times during DFS.
-/

namespace EG184

open SimpleGraph

variable {V : Type*}

/-- Every simple cycle has strictly fewer than `t` edges. -/
def NoLongCycles (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ ⦃v : V⦄ (p : G.Walk v v), p.IsCycle → p.length < t

/-- Every neighbor in `W` of a vertex of `D` is in `D` or on the given list. -/
private def Guarded (G : SimpleGraph V) (W D : Finset V) (l : List V) : Prop :=
  ∀ y ∈ D, ∀ x ∈ W, G.Adj y x → x ∈ D ∨ x ∈ l

private def ShortBackEdges (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ {w : V} {l : List V}, (w :: l).Nodup → (w :: l).IsChain G.Adj →
    ∀ x ∈ l, G.Adj w x → x ∈ l.take t

private def HasBatch (G : SimpleGraph V) (W : Finset V) (t k : ℕ) : Prop :=
  ∃ D ⊆ W, k ≤ D.card ∧ D.card < 2 * k ∧ ∃ l : List V, l.length ≤ t ∧ Guarded G W D l

private theorem mem_take_cons_cases {x w : V} {l : List V} {t : ℕ}
    (hx : x ∈ (w :: l).take t) : x = w ∨ x ∈ l.take t := by
  cases t with
  | zero => simp at hx
  | succ t =>
    rcases List.mem_cons.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr (List.take_subset_take_left l (Nat.le_succ t) h)

/-- Search `R` from stack `l`. If there is no large batch, return a small
one with its full boundary behind the clipped stack. It exhausts all available
neighbors of the stack tip (all available vertices if the stack is empty). -/
private theorem dfs_batch {G : SimpleGraph V} {W : Finset V} {t k : ℕ}
    (hb : ShortBackEdges G t) (hk : 0 < k) (R : Finset V) (l : List V)
    (hRW : R ⊆ W) (hn : l.Nodup) (hf : ∀ x ∈ R, x ∉ l) (hg : Guarded G W R l) :
    HasBatch G W t k ∨ ∃ D ⊆ R, D.card < k ∧ Guarded G W D (l.take t) ∧
      ∀ x ∈ R, (x :: l).IsChain G.Adj → x ∈ D := by
  classical
  induction R using Finset.strongInductionOn generalizing l with
  | _ R ih =>
    by_cases hpush : ∃ w ∈ R, (w :: l).IsChain G.Adj
    · obtain ⟨w, hw, hwchain⟩ := hpush
      have hwn : (w :: l).Nodup := List.nodup_cons.mpr ⟨hf _ hw, hn⟩
      have hg' : Guarded G W (R.erase w) (w :: l) := by
        intro y hy x hx hxy
        rcases hg y (Finset.mem_of_mem_erase hy) x hx hxy with h | h
        · by_cases hxw : x = w
          · exact Or.inr (List.mem_cons.mpr (.inl hxw))
          · exact Or.inl (Finset.mem_erase.mpr ⟨hxw, h⟩)
        · exact Or.inr (List.mem_cons_of_mem _ h)
      rcases ih (R.erase w) (Finset.erase_ssubset hw) (w :: l)
          ((Finset.erase_subset ..).trans hRW) hwn (by
            intro x hx
            obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
            simp [hne, hf x hmem]) hg' with done | ⟨D, hD, hd, hguard, hsat⟩
      · exact Or.inl done
      -- Pop `w`: its descendants and `w` now form one finished branch.
      let C := insert w D
      have hCR : C ⊆ R := Finset.insert_subset hw (hD.trans (Finset.erase_subset ..))
      have hC : Guarded G W C (l.take t) := by
        intro y hy x hx hyx
        rcases Finset.mem_insert.mp hy with rfl | hy
        · rcases hg y hw x hx hyx with hxR | hxl
          · have hxmem := hsat x (Finset.mem_erase.mpr ⟨hyx.ne.symm, hxR⟩)
                (.cons_cons hyx.symm hwchain)
            exact Or.inl (Finset.mem_insert_of_mem hxmem)
          · exact Or.inr (hb hwn hwchain x hxl hyx)
        · rcases hguard y hy x hx hyx with h | h
          · exact Or.inl (Finset.mem_insert_of_mem h)
          · rcases mem_take_cons_cases h with rfl | h
            · exact Or.inl (Finset.mem_insert_self ..)
            · exact Or.inr h
      -- Continue at the same frame with everything not in this branch.
      have hg'' : Guarded G W (R \ C) l := by
        intro y hy x hx hyx
        obtain ⟨hyR, hyn⟩ := Finset.mem_sdiff.mp hy
        rcases hg y hyR x hx hyx with hxR | hxl
        · left
          refine Finset.mem_sdiff.mpr ⟨hxR, fun hxC => ?_⟩
          rcases hC x hxC y (hRW hyR) hyx.symm with h | h
          · exact hyn h
          · exact hf y hyR (List.take_subset t l h)
        · exact Or.inr hxl
      rcases ih (R \ C) (Finset.sdiff_ssubset hCR (Finset.insert_nonempty ..)) l
          (Finset.sdiff_subset.trans hRW) hn (fun x hx => hf x (Finset.sdiff_subset hx)) hg''
          with done | ⟨E, hE, he, hguardE, hsatE⟩
      · exact Or.inl done
      have huR : C ∪ E ⊆ R := Finset.union_subset hCR (hE.trans Finset.sdiff_subset)
      have hu : Guarded G W (C ∪ E) (l.take t) := by
        intro y hy x hx hyx
        rcases Finset.mem_union.mp hy with hy | hy
        · exact (hC y hy x hx hyx).imp_left (Finset.mem_union_left _)
        · exact (hguardE y hy x hx hyx).imp_left (Finset.mem_union_right _)
      by_cases hlarge : k ≤ (C ∪ E).card
      · left
        have hc := Finset.card_insert_le w D
        have hce := Finset.card_union_le C E
        change C.card ≤ D.card + 1 at hc
        exact ⟨C ∪ E, huR.trans hRW, hlarge, by omega, l.take t, by simp, hu⟩
      · right
        refine ⟨C ∪ E, huR, by omega, hu, ?_⟩
        intro x hx hchain
        by_cases h : x ∈ C
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (hsatE x (Finset.mem_sdiff.mpr ⟨hx, h⟩) hchain)
    · right
      refine ⟨∅, Finset.empty_subset _, by simpa using hk, ?_, ?_⟩
      · simp [Guarded]
      · exact fun x hx hchain => (hpush ⟨x, hx, hchain⟩).elim

private theorem exists_batch {G : SimpleGraph V} {W : Finset V} {t k : ℕ}
    (hb : ShortBackEdges G t) (hk : 0 < k) (hkW : k ≤ W.card) : HasBatch G W t k := by
  rcases dfs_batch hb hk W [] (Finset.Subset.rfl) (by simp) (by simp)
      (fun _ _ x hx _ => Or.inl hx) with done | ⟨D, _, hd, _, hsat⟩
  · exact done
  · have hWD : W ⊆ D := fun x hx => hsat x hx (.singleton x)
    have := Finset.card_le_card hWD
    omega

/-- Close the initial segment of the stack by the backedge. The length of that
segment is one plus the index of its last vertex in the list of ancestors. -/
private theorem shortBackEdges_of_noLongCycles {G : SimpleGraph V} {t : ℕ}
    (ht : 3 ≤ t) (hc : NoLongCycles G t) : ShortBackEdges G t := by
  classical
  intro w l hn hchain x hx hax
  rw [List.mem_take_iff_idxOf_lt hx]
  by_contra! hfar
  let p := Walk.ofSupport (w :: l) (by simp) hchain
  have hs : p.support = w :: l := Walk.support_ofSupport ..
  have hp : p.IsPath := p.isPath_def.mpr (by rwa [hs])
  have hxp : x ∈ p.support := by rw [hs]; exact List.mem_cons_of_mem w hx
  let q : G.Walk w x := p.takeUntil x hxp
  have hq : q.IsPath := hp.takeUntil hxp
  have hl : q.length = l.idxOf x + 1 := calc
    q.length = p.support.idxOf x := p.length_takeUntil hxp
    _ = l.idxOf x + 1 := by rw [hs, List.idxOf_cons_ne l hax.ne]
  have hcyc : (Walk.cons hax.symm q).IsCycle := by
    refine (q.cons_isCycle_iff hax.symm).mpr ⟨hq, fun he => ?_⟩
    have := hq.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
    omega
  have := hc _ hcyc
  rw [Walk.length_cons, hl] at this
  omega

open scoped Classical in
/-- A partition of `W` into the separator `X` and two sides with no edge
between them. Edges within `X` are allowed. -/
structure IsSeparation (G : SimpleGraph V) (W X A B : Finset V) : Prop where
  cover : X ∪ A ∪ B = W
  disjointXA : Disjoint X A
  disjointXB : Disjoint X B
  disjointAB : Disjoint A B
  noCross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

/-- Orders of the three parts add without multiplicity. -/
theorem IsSeparation.card_eq {G : SimpleGraph V} {W X A B : Finset V}
    (hs : IsSeparation G W X A B) : W.card = X.card + A.card + B.card := by
  classical
  rw [← hs.cover, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨hs.disjointXB, hs.disjointAB⟩), Finset.card_union_of_disjoint hs.disjointXA]

/-- At any target scale `1 ≤ k ≤ |W|`, isolate between `k` and `2*k-1`
vertices behind a separator of size at most `t`. -/
theorem exists_separation_at_scale (G : SimpleGraph V) (W : Finset V) {t k : ℕ}
    (ht : 3 ≤ t) (hc : NoLongCycles G t) (hk : 0 < k) (hkW : k ≤ W.card) :
    ∃ X A B : Finset V, IsSeparation G W X A B ∧ X.card ≤ t ∧
      k ≤ A.card ∧ A.card < 2 * k := by
  classical
  obtain ⟨A, hAW, hlo, hhi, l, hlen, hg⟩ := exists_batch
    (shortBackEdges_of_noLongCycles ht hc) hk hkW
  let X := (W ∩ l.toFinset) \ A
  let B := W \ (X ∪ A)
  have hXW : X ⊆ W := Finset.sdiff_subset.trans Finset.inter_subset_left
  have hXl : X ⊆ l.toFinset := Finset.sdiff_subset.trans Finset.inter_subset_right
  have hsmall := (Finset.card_le_card hXl).trans (l.toFinset_card_le.trans hlen)
  have hXA : Disjoint X A := Finset.sdiff_disjoint
  have hU : X ∪ A ⊆ W := Finset.union_subset hXW hAW
  have hd : Disjoint (X ∪ A) B := Finset.disjoint_sdiff
  refine ⟨X, A, B, ⟨Finset.union_sdiff_of_subset hU, hXA, hd.mono_left Finset.subset_union_left,
    hd.mono_left Finset.subset_union_right, ?_⟩, hsmall, hlo, hhi⟩
  intro a ha b hb hadj
  obtain ⟨hbW, hout⟩ := Finset.mem_sdiff.mp hb
  have hbA : b ∉ A := fun h => hout (Finset.mem_union_right _ h)
  rcases hg a ha b hbW hadj with h | h
  · exact hbA h
  · exact hout (Finset.mem_union_left A (Finset.mem_sdiff.mpr
      ⟨Finset.mem_inter.mpr ⟨hbW, List.mem_toFinset.mpr h⟩, hbA⟩))

/-- **Balanced separator.** Deleting at most `t` vertices from `W` leaves two
nonadjacent sides each of size at least `⌈|W|/4⌉`, provided `8*t ≤ |W|`.
Take `W = Finset.univ` for the whole finite graph. -/
theorem exists_balanced_separation (G : SimpleGraph V) (W : Finset V) {t : ℕ}
    (ht : 3 ≤ t) (hc : NoLongCycles G t) (hsize : 8 * t ≤ W.card) :
    ∃ X A B : Finset V, IsSeparation G W X A B ∧ X.card ≤ t ∧
      W.card ≤ 4 * A.card ∧ W.card ≤ 4 * B.card := by
  let k := (W.card + 3) / 4
  obtain ⟨X, A, B, hs, hX, hlo, hhi⟩ := exists_separation_at_scale G W ht hc (k := k)
    (by dsimp [k]; omega) (by dsimp [k]; omega)
  have hsum := hs.card_eq
  dsimp only [k] at hlo hhi
  exact ⟨X, A, B, hs, hX, by omega, by omega⟩

/- Recursive splitting. -/

/-- A vertex and edge cover by indexed bags. In particular, isolated vertices
are not discarded. Bags are allowed to overlap. -/
structure IsPieceCover (G : SimpleGraph V) (W : Finset V) {b : ℕ}
    (P : Fin b → Finset V) : Prop where
  inside : ∀ i, P i ⊆ W
  vertex : ∀ x ∈ W, ∃ i, x ∈ P i
  edge : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∃ i, x ∈ P i ∧ y ∈ P i

private theorem single_cover (G : SimpleGraph V) (W : Finset V) :
    IsPieceCover G W (fun _ : Fin 1 => W) :=
  ⟨fun _ => Finset.Subset.rfl, fun _ hx => ⟨0, hx⟩, fun _ hx _ hy _ => ⟨0, hx, hy⟩⟩

open scoped Classical in
private theorem IsSeparation.children_union {G : SimpleGraph V} {W X A B : Finset V}
    (hs : IsSeparation G W X A B) : (X ∪ A) ∪ (X ∪ B) = W := by
  rw [← hs.cover]
  ext
  simp only [Finset.mem_union]
  tauto

open scoped Classical in
private theorem IsSeparation.edge_in_child {G : SimpleGraph V} {W X A B : Finset V}
    (hs : IsSeparation G W X A B) {x y : V} (hx : x ∈ W) (hy : y ∈ W) (hxy : G.Adj x y) :
    (x ∈ X ∪ A ∧ y ∈ X ∪ A) ∨ (x ∈ X ∪ B ∧ y ∈ X ∪ B) := by
  have hab : ¬(x ∈ A ∧ y ∈ B) := fun h => hs.noCross x h.1 y h.2 hxy
  have hba : ¬(x ∈ B ∧ y ∈ A) := fun h => hs.noCross y h.2 x h.1 hxy.symm
  rw [← hs.cover] at hx hy
  simp only [Finset.mem_union] at hx hy ⊢
  tauto

open scoped Classical in
private theorem join_covers {G : SimpleGraph V} {W X A B : Finset V}
    (hs : IsSeparation G W X A B) {b c : ℕ} {P : Fin b → Finset V} {Q : Fin c → Finset V}
    (hp : IsPieceCover G (X ∪ A) P) (hq : IsPieceCover G (X ∪ B) Q) :
    IsPieceCover G W (Fin.addCases P Q) := by
  constructor
  · intro i
    rw [← hs.children_union]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using (hp.inside j).trans (Finset.subset_union_left (s₂ := X ∪ B))
    · simpa using (hq.inside j).trans (Finset.subset_union_right (s₁ := X ∪ A))
  · intro x hx
    rw [← hs.children_union, Finset.mem_union] at hx
    rcases hx with h | h
    · obtain ⟨i, hi⟩ := hp.vertex x h
      exact ⟨i.castAdd c, by simpa using hi⟩
    · obtain ⟨i, hi⟩ := hq.vertex x h
      exact ⟨i.natAdd b, by simpa using hi⟩
  · intro x hx y hy hxy
    rcases hs.edge_in_child hx hy hxy with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain ⟨i, hi⟩ := hp.edge x h y h' hxy
      exact ⟨i.castAdd c, by simpa using hi⟩
    · obtain ⟨i, hi⟩ := hq.edge x h y h' hxy
      exact ⟨i.natAdd b, by simpa using hi⟩

/-- Split while over budget. Every split adds at most `t` vertex occurrences
across its two children. The final inequality charges this once per fork,
not once per level of recursion. -/
private theorem split_rec {G : SimpleGraph V} {t m : ℕ} (ht : 3 ≤ t)
    (hc : NoLongCycles G t) (hm : 8 * t ≤ m) (W : Finset V) (hlo : m ≤ 4 * W.card) :
    ∃ (b : ℕ) (P : Fin b → Finset V), IsPieceCover G W P ∧
      (∀ i, m ≤ 4 * (P i).card ∧ (P i).card ≤ m) ∧
      (∑ i, (P i).card) + t ≤ W.card + b * t := by
  classical
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases hstop : W.card ≤ m
    · exact ⟨1, fun _ => W, single_cover G W, fun _ => ⟨hlo, hstop⟩, by simp⟩
    obtain ⟨X, A, B, hs, htX, ha, hb⟩ := exists_balanced_separation G W ht hc (by omega)
    let L := X ∪ A
    let R := X ∪ B
    have hLW : L ⊆ W := hs.children_union ▸ Finset.subset_union_left
    have hRW : R ⊆ W := hs.children_union ▸ Finset.subset_union_right
    have hl : L.card = X.card + A.card := Finset.card_union_of_disjoint hs.disjointXA
    have hr : R.card = X.card + B.card := Finset.card_union_of_disjoint hs.disjointXB
    have htot := hs.card_eq
    have hL : L ⊂ W := ssubset_of_subset_of_ne hLW fun e => by
      have := congrArg Finset.card e; omega
    have hR : R ⊂ W := ssubset_of_subset_of_ne hRW fun e => by
      have := congrArg Finset.card e; omega
    obtain ⟨b, P, hp, hpSize, hpSum⟩ := ih L hL (by omega)
    obtain ⟨c, Q, hq, hqSize, hqSum⟩ := ih R hR (by omega)
    refine ⟨b + c, Fin.addCases P Q, join_covers hs hp hq, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using hpSize j
      · simpa using hqSize j
    · rw [Fin.sum_univ_add, Nat.add_mul]
      simp only [Fin.addCases_left, Fin.addCases_right]
      omega

open scoped Classical in
/-- The (unordered) edges internal to a finite vertex set. This needs no
finiteness assumption on the ambient type. -/
noncomputable def edgesWithin (G : SimpleGraph V) (W : Finset V) : Finset (Sym2 V) :=
  W.sym2.filter (· ∈ G.edgeSet)

@[simp] theorem mk_mem_edgesWithin {G : SimpleGraph V} {W : Finset V} {x y : V} :
    s(x, y) ∈ edgesWithin G W ↔ x ∈ W ∧ y ∈ W ∧ G.Adj x y := by
  simp [edgesWithin, and_assoc]

open scoped Classical in
@[simp] theorem edgesWithin_univ [Fintype V] (G : SimpleGraph V) :
    edgesWithin G Finset.univ = G.edgeFinset := by
  ext e
  simp [edgesWithin, Finset.sym2_univ]

open scoped Classical in
/-- A cover together with a genuine partition of the edges among its bags.
An edge internal to a duplicated separator is assigned to only one bag. -/
structure IsPieceSplit (G : SimpleGraph V) (W : Finset V) {b : ℕ}
    (P : Fin b → Finset V) (E : Fin b → Finset (Sym2 V)) : Prop extends IsPieceCover G W P where
  supported : ∀ i, E i ⊆ (P i).sym2
  disjointEdges : Pairwise fun i j => Disjoint (E i) (E j)
  edgeUnion : Finset.univ.biUnion E = edgesWithin G W

/-- An edge cover suffices: assign each edge to one witnessing bag, and take
fibers of this assignment. -/
theorem IsPieceCover.exists_edge_partition {G : SimpleGraph V} {W : Finset V}
    {b : ℕ} {P : Fin b → Finset V} (h : IsPieceCover G W P) :
    ∃ E : Fin b → Finset (Sym2 V), IsPieceSplit G W P E := by
  classical
  have owns : ∀ e ∈ edgesWithin G W, ∃ i, e ∈ (P i).sym2 := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      obtain ⟨hx, hy, hxy⟩ := mk_mem_edgesWithin.mp he
      obtain ⟨i, hi⟩ := h.edge x hx y hy hxy
      exact ⟨i, Finset.mk_mem_sym2_iff.mpr hi⟩
  choose owner home using owns
  let E (i : Fin b) := (edgesWithin G W).filter fun e => ∃ he, owner e he = i
  refine ⟨E, ⟨h, ?_, ?_, ?_⟩⟩
  · intro i e he
    obtain ⟨_, he', rfl⟩ := Finset.mem_filter.mp he
    exact home e he'
  · intro i j hij
    refine Finset.disjoint_left.mpr fun e hi hj => ?_
    obtain ⟨_, _, hai⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, _, haj⟩ := Finset.mem_filter.mp hj
    exact hij (hai.symm.trans haj)
  · ext e
    constructor
    · intro he
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp hi).1
    · intro he
      exact Finset.mem_biUnion.mpr ⟨owner e he, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨he, he, rfl⟩⟩

open scoped Classical in
/-- Indices of the pieces containing `x`. -/
noncomputable def pieceIndices {b : ℕ} (P : Fin b → Finset V) (x : V) : Finset (Fin b) :=
  Finset.univ.filter fun i => x ∈ P i

@[simp] theorem mem_pieceIndices {b : ℕ} {P : Fin b → Finset V} {x : V} {i : Fin b} :
    i ∈ pieceIndices P x ↔ x ∈ P i := by simp [pieceIndices]

/-- Exactly the vertices of `W` occurring in at least two different pieces. -/
noncomputable def sharedPieceVertices (W : Finset V) {b : ℕ} (P : Fin b → Finset V) : Finset V :=
  W.filter fun x => 1 < (pieceIndices P x).card

private theorem IsPieceCover.indices_nonempty {G : SimpleGraph V} {W : Finset V}
    {b : ℕ} {P : Fin b → Finset V} (h : IsPieceCover G W P) {x : V} (hx : x ∈ W) :
    (pieceIndices P x).Nonempty := by
  obtain ⟨i, hi⟩ := h.vertex x hx
  exact ⟨i, mem_pieceIndices.mpr hi⟩

/-- Every non-shared vertex belongs to exactly one piece. -/
theorem IsPieceCover.unique_of_not_shared {G : SimpleGraph V} {W : Finset V}
    {b : ℕ} {P : Fin b → Finset V} (h : IsPieceCover G W P) {x : V} (hx : x ∈ W)
    (hn : x ∉ sharedPieceVertices W P) : ∃! i, x ∈ P i := by
  classical
  have hp := Finset.card_pos.mpr (h.indices_nonempty hx)
  have hle : ¬1 < (pieceIndices P x).card := fun hh => hn (Finset.mem_filter.mpr ⟨hx, hh⟩)
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show (pieceIndices P x).card = 1 by omega)
  refine ⟨i, mem_pieceIndices.mp ?_, fun j hj => ?_⟩
  · rw [hi]; exact Finset.mem_singleton_self _
  · have hj' := mem_pieceIndices.mpr hj
    simpa only [hi, Finset.mem_singleton] using hj'

/-- A non-shared vertex and *all* its incident internal edges are in the same
piece, even though separator edges may admit several possible owners. -/
theorem IsPieceSplit.unique_incident_piece {G : SimpleGraph V} {W : Finset V} {b : ℕ}
    {P : Fin b → Finset V} {E : Fin b → Finset (Sym2 V)} (h : IsPieceSplit G W P E)
    {x : V} (hx : x ∈ W) (hn : x ∉ sharedPieceVertices W P) :
    ∃! i, x ∈ P i ∧ ∀ e ∈ edgesWithin G W, x ∈ e → e ∈ E i := by
  classical
  obtain ⟨i, hi, hu⟩ := h.toIsPieceCover.unique_of_not_shared hx hn
  refine ⟨i, ⟨hi, ?_⟩, fun j hj => hu j hj.1⟩
  intro e he hxe
  rw [← h.edgeUnion] at he
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp he
  have hji := hu j (Finset.mem_sym2_iff.mp (h.supported j hj) x hxe)
  exact hji ▸ hj

/-- Double counting vertex occurrences. Every vertex contributes at least
one occurrence; each shared vertex contributes at least one extra. -/
theorem IsPieceCover.order_add_shared_le {G : SimpleGraph V} {W : Finset V}
    {b : ℕ} {P : Fin b → Finset V} (h : IsPieceCover G W P) :
    W.card + (sharedPieceVertices W P).card ≤ ∑ i, (P i).card := by
  classical
  have heq : ∑ x ∈ W, (pieceIndices P x).card = ∑ i, (P i).card := calc
    _ = ∑ x ∈ W, ∑ i : Fin b, if x ∈ P i then 1 else 0 := by
      simp only [pieceIndices, Finset.card_filter]
    _ = ∑ i : Fin b, ∑ x ∈ W, if x ∈ P i then 1 else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => by
      simp [Finset.inter_eq_right.mpr (h.inside i)]
  rw [← heq, sharedPieceVertices, Finset.card_filter, Finset.card_eq_sum_ones W,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  have := Finset.card_pos.mpr (h.indices_nonempty hx)
  split_ifs <;> omega

/-- **Recursive sparse piece split.** If `8*t ≤ m ≤ |W|`, split the internal
edges of `W` into at most `8*|W|/m` pieces on at most `m` vertices each. Every
vertex occurs, and `|W| + |shared| ≤ total order ≤ |W| + 8*|W|*t/m`.
All the bounds use natural numbers (in particular, the quotients round down).
The slightly weaker lower-size hypothesis `m ≤ 4*|W|` already suffices. -/
theorem exists_sparse_piece_split (G : SimpleGraph V) (W : Finset V) {t m : ℕ}
    (ht : 3 ≤ t) (hc : NoLongCycles G t) (hm : 8 * t ≤ m) (hW : m ≤ 4 * W.card) :
    ∃ (b : ℕ) (P : Fin b → Finset V) (E : Fin b → Finset (Sym2 V)),
      IsPieceSplit G W P E ∧ (∀ i, m ≤ 4 * (P i).card ∧ (P i).card ≤ m) ∧
      b ≤ 8 * W.card / m ∧ W.card + (sharedPieceVertices W P).card ≤ (∑ i, (P i).card) ∧
      (∑ i, (P i).card) ≤ W.card + 8 * W.card * t / m := by
  classical
  obtain ⟨b, P, hP, hsize, hsum⟩ := split_rec ht hc hm W hW
  obtain ⟨E, hE⟩ := hP.exists_edge_partition
  have hlow : b * m ≤ 4 * ∑ i, (P i).card := calc
    _ = ∑ _ : Fin b, m := by simp
    _ ≤ ∑ i, 4 * (P i).card := Finset.sum_le_sum fun i _ => (hsize i).1
    _ = _ := (Finset.mul_sum ..).symm
  have hbt : 8 * (b * t) ≤ b * m := by simpa [Nat.mul_left_comm] using Nat.mul_le_mul_left b hm
  have hcount : b * m ≤ 8 * W.card := by omega
  have hmpos : 0 < m := by omega
  have hdup : b * t ≤ 8 * W.card * t / m := (Nat.le_div_iff_mul_le hmpos).mpr <| calc
    b * t * m = b * m * t := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right t hcount
  exact ⟨b, P, E, hE, hsize, (Nat.le_div_iff_mul_le hmpos).mpr hcount,
    hP.order_add_shared_le, by omega⟩

end EG184
