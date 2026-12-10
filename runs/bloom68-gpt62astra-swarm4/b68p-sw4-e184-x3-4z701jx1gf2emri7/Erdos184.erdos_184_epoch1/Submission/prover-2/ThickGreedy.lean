import Submission.ThickAPI

/-! # Greedy closure of thick main words

Ban vertices that have already spent their degree budget on connectors. Only
endpoints and the current private book can override the ban. We charge those
exceptions to path indices, while charging the size of the ban to edges.
-/

namespace E184.Thick

/-- Count incidences in both directions before charging saturated vertices. -/
private theorem saturated_cost {W : Nodes} {U : Edges} (hU : IsGraph W U) (sat : ℕ) :
    sat * (W.filter fun z => sat ≤ (nbrs W U z).card).card ≤ 2 * U.card := by
  classical
  let A := W.filter fun z => sat ≤ (nbrs W U z).card
  let meets := fun (z : ℕ) (e : Edge) => z ∈ e
  have degree (z : ℕ) : (nbrs W U z).card = (U.bipartiteAbove meets z).card := by
    have him : U.bipartiteAbove meets z = (nbrs W U z).image (fun y => s(z,y)) := by
      ext e
      constructor
      · intro he
        obtain ⟨he, hz⟩ := (Finset.mem_bipartiteAbove meets).mp he
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hz
        exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨(hU he).2.1, he⟩, rfl⟩
      · intro he
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_bipartiteAbove meets).mpr ⟨(Finset.mem_filter.mp hy).2, Sym2.mem_mk_left ..⟩
    rw [him, Finset.card_image_of_injective _ (fun _ _ h => Sym2.congr_right.mp h)]
  have endpoints (e : Edge) (he : e ∈ U) : (W.bipartiteBelow meets e).card = 2 := by
    obtain ⟨x, y⟩ := e
    obtain ⟨hx, hy, hxy⟩ := hU he
    have hpair : W.bipartiteBelow meets s(x,y) = {x,y} := by
      ext z
      simp only [Finset.mem_bipartiteBelow, meets, Sym2.mem_iff, Finset.mem_insert,
        Finset.mem_singleton]
      grind
    rw [hpair, Finset.card_pair hxy]
  calc
    sat * A.card = ∑ _z ∈ A, sat := by simp [Nat.mul_comm]
    _ ≤ ∑ z ∈ A, (nbrs W U z).card := Finset.sum_le_sum fun _ hz => (Finset.mem_filter.mp hz).2
    _ ≤ ∑ z ∈ W, (nbrs W U z).card := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
    _ = ∑ z ∈ W, (U.bipartiteAbove meets z).card := Finset.sum_congr rfl fun z _ => degree z
    _ = ∑ e ∈ U, (W.bipartiteBelow meets e).card := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow meets
    _ = ∑ _e ∈ U, 2 := Finset.sum_congr rfl endpoints
    _ = 2 * U.card := by simp [Nat.mul_comm]

private theorem nbrs_union (W : Nodes) (A B : Edges) (z : ℕ) :
    nbrs W (A ∪ B) z = nbrs W A z ∪ nbrs W B z := by
  ext y
  simp [nbrs, and_or_left]

private theorem left_mem_word {p : List ℕ} {x y : ℕ} (h : s(x,y) ∈ pedges p) : x ∈ p := by
  induction p with
  | nil => simp at h
  | cons a p ih =>
    cases p with
    | nil => simp at h
    | cons b p =>
      rw [pedges_cons_cons, Finset.mem_insert] at h
      rcases h with h | h
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · exact List.mem_cons_of_mem _ (ih h)

private theorem deg_head (W : Nodes) (a : ℕ) (p : List ℕ) (hp : (a :: p).Nodup) :
    (nbrs W (pedges (a :: p)) a).card ≤ 1 := by
  cases p with
  | nil => simp [nbrs]
  | cons b s =>
    have hsub : nbrs W (pedges (a :: b :: s)) a ⊆ {b} := by
      intro u hu
      have he := (Finset.mem_filter.mp hu).2
      rw [pedges_cons_cons, Finset.mem_insert] at he
      rcases he with ha | htail
      · exact Finset.mem_singleton.mpr (Sym2.congr_right.mp ha)
      · exact ((List.nodup_cons.mp hp).1 (left_mem_word htail)).elim
    simpa using Finset.card_le_card hsub

/-- A simple connector costs at most two neighbors at any one vertex. -/
private theorem word_degree (W : Nodes) {p : List ℕ} (hn : p.Nodup) (x : ℕ) :
    (nbrs W (pedges p) x).card ≤ 2 := by
  induction p with
  | nil => simp [nbrs]
  | cons a p ih =>
    cases p with
    | nil => simp [nbrs]
    | cons b s =>
      by_cases hxa : x = a
      · subst x
        exact (deg_head W a _ hn).trans (by decide)
      have ht := (List.nodup_cons.mp hn).2
      by_cases hxb : x = b
      · subst x
        have hs : nbrs W (pedges (a :: b :: s)) b ⊆ insert a (nbrs W (pedges (b :: s)) b) := by
          intro u hu
          obtain ⟨hu, he⟩ := Finset.mem_filter.mp hu
          rw [pedges_cons_cons, Finset.mem_insert] at he
          rcases he with h | h
          · rcases Sym2.eq_iff.mp h with h | h
            · exact (hxa h.1).elim
            · exact Finset.mem_insert.mpr (Or.inl h.2)
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hu, h⟩)
        exact (Finset.card_le_card hs).trans ((Finset.card_insert_le ..).trans
          (Nat.add_le_add_right (deg_head W b s ht) 1))
      · have hs : nbrs W (pedges (a :: b :: s)) x ⊆ nbrs W (pedges (b :: s)) x := by
          intro u hu
          obtain ⟨hu, he⟩ := Finset.mem_filter.mp hu
          rw [pedges_cons_cons, Finset.mem_insert] at he
          rcases he with h | h
          · rcases Sym2.eq_iff.mp h with h | h
            · exact (hxa h.1).elim
            · exact (hxb h.1).elim
          · exact Finset.mem_filter.mpr ⟨hu, h⟩
        exact (Finset.card_le_card hs).trans (ih ht)

private theorem word_cost {p : List ℕ} : (pedges p).card ≤ p.length - 1 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b s =>
      rw [pedges_cons_cons]
      have h := Finset.card_insert_le s(a,b) (pedges (b :: s))
      simp only [List.length_cons] at ih ⊢
      omega

private theorem split_ends {p : List ℕ} {x y : ℕ} (hx : p.head? = some x) (hy : p.getLast? = some y)
    (hxy : x ≠ y) : ∃ m, p = (x :: m) ++ [y] := by
  cases p with
  | nil => simp at hx
  | cons a p =>
    have hxa : a = x := Option.some.inj hx
    subst a
    cases p with
    | nil => exact (hxy (Option.some.inj hy)).elim
    | cons b s =>
      have hlast : (b :: s).getLast? = some y := List.getLast?_cons_cons.symm.trans hy
      exact ⟨(b :: s).dropLast, congrArg (x :: ·) (List.dropLast_append_getLast? y hlast).symm⟩

private theorem wordEdges_joint (u : List ℕ) (z : ℕ) (v : List ℕ) :
    wordEdges (u ++ z :: v) = wordEdges (u ++ [z]) ++ wordEdges (z :: v) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases u with
    | nil => rfl
    | cons b u => exact congrArg (s(a,b) :: ·) ih

/-- Glue at the common ends. If both interiors were empty, both words would use
the same undirected edge, contrary to edge disjointness. -/
private theorem close_main_word {p q : List ℕ} {x y : ℕ} (hp : p.Nodup) (hq : q.Nodup)
    (hx : p.head? = some x) (hy : p.getLast? = some y) (hz : q.head? = some y) (hw : q.getLast? = some x)
    (hxy : x ≠ y) (hd : Disjoint (pedges p) (pedges q))
    (hinter : ∀ z ∈ p, z ∈ q → z = x ∨ z = y) : CyclePiece (pedges p ∪ pedges q) := by
  obtain ⟨m, rfl⟩ := split_ends hx hy hxy
  obtain ⟨n, rfl⟩ := split_ends hz hw hxy.symm
  refine ⟨(x :: m) ++ (y :: n), List.nodup_append'.mpr ⟨hp.of_append_left, hq.of_append_left, ?_⟩, ?_, ?_⟩
  · intro z hm hn
    rcases hinter z (List.mem_append_left _ hm) (List.mem_append_left _ hn) with rfl | rfl
    · exact (List.nodup_append'.mp hq).2.2 hn (by simp)
    · exact (List.nodup_append'.mp hp).2.2 hm (by simp)
  · by_contra! h
    simp only [List.length_append, List.length_cons] at h
    have hm : m = [] := List.length_eq_zero_iff.mp (by omega)
    have hn : n = [] := List.length_eq_zero_iff.mp (by omega)
    subst m; subst n
    have hmem : s(x,y) ∈ pedges ((x :: []) ++ [y]) := by simp
    exact Finset.disjoint_left.mp hd hmem (by rw [Sym2.eq_swap]; simp)
  · change pedges ((x :: m) ++ [y]) ∪ pedges ((y :: n) ++ [x]) = pedges (((x :: m) ++ (y :: n)) ++ [x])
    rw [List.append_assoc]
    exact (congrArg List.toFinset (wordEdges_joint (x :: m) y (n ++ [x])) |>.trans (List.toFinset_append ..)).symm

variable {J : Type*} [Fintype J] [DecidableEq J]
variable {W : Nodes} {E I R : Edges} {χ : ℕ → Fin 3} {L t D sat : ℕ}

open scoped Classical in
private theorem exceptional_count (P : Words (J := J) W E χ) (V : Books W R χ P.c L)
    (S : Finset J) {z : ℕ} (hz : z ∈ W) :
    (S.filter fun j => exceptional P V j z).card ≤ 15 + L := by
  let ends := Finset.univ.filter (fun j => P.x j = z ∨ P.y j = z)
  let books := Finset.univ.filter (fun j => z ∈ covered W (V.B j))
  have hs : (S.filter fun j => exceptional P V j z) ⊆ ends ∪ books := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h.symm⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (P.ends z hz) (V.load z hz)))

open scoped Classical in
/-- The connectors for the indices processed so far, with their cost certificates. -/
private structure Packed (P : Words (J := J) W E χ) (V : Books W R χ P.c L)
    (I : Edges) (D sat : ℕ) (S : Finset J) (used : Edges) : Prop where
  sub : used ⊆ I ∪ S.biUnion V.B
  parts : HasParts (S.biUnion (fun j => pedges (P.word j)) ∪ used) S.card
  cost : used.card ≤ D * S.card
  deg : ∀ z ∈ W, (nbrs W used z).card ≤ sat + 2 + 2 * (S.filter fun j => exceptional P V j z).card

open scoped Classical in
/-- Ordinary vertices can grow only from below saturation; exceptional vertices
can spend two more incidences, charged to the newly processed index. -/
private theorem extend_degree (P : Words (J := J) W E χ) (V : Books W R χ P.c L)
    {S : Finset J} {used : Edges} {j : J} {q : List ℕ} (hj : j ∉ S)
    (hprev : ∀ z ∈ W, (nbrs W used z).card ≤ sat + 2 + 2 * (S.filter fun i => exceptional P V i z).card)
    (hinc : ∀ z, (nbrs W (pedges q) z).card ≤ 2)
    (hordinary : ∀ z ∈ q, z ∈ W → ¬exceptional P V j z → (nbrs W used z).card < sat) :
    ∀ z ∈ W, (nbrs W (used ∪ pedges q) z).card ≤
      sat + 2 + 2 * ((insert j S).filter fun i => exceptional P V i z).card := by
  intro z hz
  rw [nbrs_union, Finset.filter_insert]
  have hsum := Finset.card_union_le (nbrs W used z) (nbrs W (pedges q) z)
  have htwo := hinc z
  have hold := hprev z hz
  by_cases he : exceptional P V j z
  · rw [if_pos he, Finset.card_insert_of_notMem (fun h => hj (Finset.mem_filter.mp h).1)]
    omega
  · rw [if_neg he]
    by_cases hm : z ∈ q
    · have hlow := hordinary z hm hz he
      omega
    · have hn : nbrs W (pedges q) z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hy =>
        hm (left_mem_word (Finset.mem_filter.mp hy).2)
      simpa only [hn, Finset.union_empty] using hold

private theorem greedy_pack (P : Words (J := J) W E χ) (V : Books W R χ P.c L)
    (hI : IsGraph W I) (hR : IsGraph W R) (hEI : Disjoint E I) (hER : Disjoint E R)
    (hIR : Disjoint I R) (hsat : 0 < sat) (hspace : 2 * D * Fintype.card J ≤ sat * t)
    (hdegree : sat + 2 + 2 * (15 + L) ≤ t)
    (route : ∀ j (ban : Nodes) (used : Edges), ban.card ≤ t → (∀ z ∈ W, (nbrs W used z).card ≤ t) →
      ShortLink ((I \ used) ∪ V.B j) ((col W χ (P.c j) \ ban) ∪ covered W (V.B j)) (P.y j) (P.x j) D)
    (S : Finset J) : ∃ used, Packed P V I D sat S used := by
  classical
  have hsep : Disjoint E (I ∪ R) := Finset.disjoint_union_right.mpr ⟨hEI, hER⟩
  have wordSub (j : J) : pedges (P.word j) ⊆ E := by
    exact (Finset.subset_biUnion_of_mem (fun i => pedges (P.word i)) (Finset.mem_univ j)).trans P.span.le
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.empty_subset _, ?_, by simp, by simp [nbrs]⟩
    exact ⟨[], by simp [Tiles], by simp, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨used, hu⟩ := ih
    have hus : used ⊆ I ∪ R := hu.sub.trans (Finset.union_subset_union_right
      (Finset.biUnion_subset.mpr fun i _ => V.sub i))
    have hgu : IsGraph W used := by
      intro x y he
      exact (Finset.mem_union.mp (hus he)).elim (fun h => hI h) (fun h => hR h)
    let ban := W.filter fun z => sat ≤ (nbrs W used z).card
    have hb : ban.card ≤ t := by
      refine Nat.le_of_mul_le_mul_left ?_ hsat
      calc
        sat * ban.card ≤ 2 * used.card := saturated_cost hgu sat
        _ ≤ 2 * (D * S.card) := Nat.mul_le_mul_left _ hu.cost
        _ = 2 * D * S.card := (Nat.mul_assoc ..).symm
        _ ≤ 2 * D * Fintype.card J := Nat.mul_le_mul_left _ S.card_le_univ
        _ ≤ sat * t := hspace
    have hd : ∀ z ∈ W, (nbrs W used z).card ≤ t := by
      intro z hz
      have := hu.deg z hz
      have := exceptional_count P V S hz
      omega
    obtain ⟨q, hqn, hstart, hend, hlen, hverts, hedges⟩ := route j ban used hb hd
    have hclass (z : ℕ) (h : z ∈ q) : z = P.y j ∨ z = P.x j ∨
        z ∈ col W χ (P.c j) \ ban ∨ z ∈ covered W (V.B j) := by
      simpa only [Finset.mem_insert, Finset.mem_union] using hverts (List.mem_toFinset.mpr h)
    have hinter (z : ℕ) (hp : z ∈ P.word j) (hq : z ∈ q) : z = P.x j ∨ z = P.y j := by
      rcases hclass z hq with hy | hx | hc | hb'
      · exact Or.inr hy
      · exact Or.inl hx
      · exact ((P.inside j z hp).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).2).elim
      · obtain ⟨e, he, hze⟩ := (Finset.mem_filter.mp hb').2
        exact ((P.inside j z hp).2 (V.color j e he z hze)).elim
    have hqs : pedges q ⊆ I ∪ R := hedges.trans (Finset.union_subset_union Finset.sdiff_subset (V.sub j))
    have cycle := close_main_word (P.nodup j) hqn (P.start j) (P.finish j) hstart hend (P.distinct j)
      (Disjoint.mono (wordSub j) hqs hsep) hinter
    have hpiece : Piece (pedges (P.word j) ∪ pedges q) := Or.inl cycle
    have hone : HasParts (pedges (P.word j) ∪ pedges q) 1 :=
      ⟨[pedges (P.word j) ∪ pedges q], by simp [Tiles], by simpa using hpiece, by simp⟩
    have bookFresh : Disjoint (S.biUnion V.B) (V.B j) := (Finset.disjoint_biUnion_left ..).mpr
      fun i hi => V.separate (fun hij => hj (hij ▸ hi))
    have routeFresh : Disjoint used (pedges q) := by
      apply Finset.disjoint_left.mpr
      intro e hu' hq'
      rcases Finset.mem_union.mp (hedges hq') with h | h
      · exact (Finset.mem_sdiff.mp h).2 hu'
      · rcases Finset.mem_union.mp (hu.sub hu') with hI' | hb'
        · exact Finset.disjoint_left.mp hIR hI' (V.sub j h)
        · exact Finset.disjoint_left.mp bookFresh hb' h
    have mainFresh : Disjoint (S.biUnion fun i => pedges (P.word i)) (pedges (P.word j)) :=
      (Finset.disjoint_biUnion_left ..).mpr fun i hi => P.separate (fun hij => hj (hij ▸ hi))
    have sepParts := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨mainFresh, Disjoint.mono (Finset.biUnion_subset.mpr fun i _ => wordSub i) hqs hsep⟩,
      Finset.disjoint_union_right.mpr ⟨(Disjoint.mono (wordSub j) hus hsep).symm, routeFresh⟩⟩
    refine ⟨used ∪ pedges q, ?_, ?_, ?_, ?_⟩
    · rw [Finset.biUnion_insert]
      exact Finset.union_subset (hu.sub.trans (Finset.union_subset_union_right Finset.subset_union_right))
        (hedges.trans (Finset.union_subset_union Finset.sdiff_subset Finset.subset_union_left))
    · simpa only [Finset.biUnion_insert, Finset.card_insert_of_notMem hj, Finset.union_assoc,
        Finset.union_left_comm, Finset.union_comm] using hasParts_union hu.parts hone sepParts
    · rw [Finset.card_insert_of_notMem hj, Nat.mul_add, Nat.mul_one]
      exact (Finset.card_union_le ..).trans (Nat.add_le_add hu.cost
        ((word_cost (p := q)).trans (by omega)))
    · apply extend_degree P V hj hu.deg (word_degree W hqn)
      intro z hzq hz he
      rcases hclass z hzq with hy | hx | hc | hb'
      · exact (he (Or.inr (Or.inl hy))).elim
      · exact (he (Or.inl hx)).elim
      · exact Nat.lt_of_not_ge fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨hz, h⟩)
      · exact (he (Or.inr (Or.inr hb'))).elim

/-- Close every main word, using private books and fresh internal edges. The
internal degree loss includes only boundedly many endpoint and book exceptions. -/
theorem greedy_mainResult (P : Words (J := J) W E χ) (V : Books W R χ P.c L)
    (_hE : IsGraph W E) (hI : IsGraph W I) (hR : IsGraph W R)
    (hEI : Disjoint E I) (hER : Disjoint E R) (hIR : Disjoint I R)
    (hsat : 0 < sat) (hspace : 2 * D * Fintype.card J ≤ sat * t)
    (hdegree : sat + 2 + 2 * (15 + L) ≤ t)
    (route : ∀ j (ban : Nodes) (used : Edges), ban.card ≤ t → (∀ z ∈ W, (nbrs W used z).card ≤ t) →
      ShortLink ((I \ used) ∪ V.B j) ((col W χ (P.c j) \ ban) ∪ covered W (V.B j)) (P.y j) (P.x j) D) :
    MainResult W E I R (Fintype.card J) (sat + 2 + 2 * (15 + L)) := by
  classical
  obtain ⟨used, hu⟩ := greedy_pack P V hI hR hEI hER hIR hsat hspace hdegree route Finset.univ
  have hus : used ⊆ I ∪ R := hu.sub.trans (Finset.union_subset_union_right
    (Finset.biUnion_subset.mpr fun i _ => V.sub i))
  have hsplit : (used ∩ I) ∪ (used ∩ R) = used := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hus]
  refine ⟨used ∩ I, used ∩ R, Finset.inter_subset_right, Finset.inter_subset_right, ?_, ?_⟩
  · intro z hz
    have hs : nbrs W (used ∩ I) z ⊆ nbrs W used z := fun _ hy => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hy).1, Finset.inter_subset_left (Finset.mem_filter.mp hy).2⟩
    have h := hu.deg z hz
    have hc := exceptional_count P V Finset.univ hz
    exact (Finset.card_le_card hs).trans (by omega)
  · rw [Finset.union_assoc, hsplit]
    simpa only [P.span, Finset.card_univ] using hu.parts

end E184.Thick
