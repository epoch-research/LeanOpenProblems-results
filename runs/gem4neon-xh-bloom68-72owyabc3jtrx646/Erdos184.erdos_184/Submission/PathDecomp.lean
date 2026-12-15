import Submission.Basic

/-!
# Path Decompositions, Fan's Lemma, Strong Path Decomposition, and CFS14 Sparse Ends

Provides:
- `IsPathDecomp`, `isEndpoint`, `endMult` and basic degree/endpoint accounting
- `fan2`: Fan's Lemma for adding a single edge towards `u`
- `strong_path_decomp`, `exists_path_decomp_le_card`, `exists_path_decomp_supported`
- `sparseends`: CFS14 Lemma bounding endpoint multiplicities by `√(2|P|)` via deleting `≤ 2|P|` edges
-/

open SimpleGraph Finset

namespace Erdos184

section PathDecompDefs

/-- `P` is a simple path decomposition of `G` if every `p ∈ P` is a simple path of length ≥ 1
(`2 ≤ p.length`, `p.Nodup`, `p.IsChain G.Adj`), their edge sets are pairwise disjoint, and their
union is `G.edgeSet`. -/
def IsPathDecomp {V : Type*} (G : SimpleGraph V) (P : Finset (List V)) : Prop :=
  (∀ p ∈ P, 2 ≤ p.length ∧ p.Nodup ∧ p.IsChain G.Adj) ∧
  Set.PairwiseDisjoint (P : Set (List V)) (fun p => {e | e ∈ listEdges p}) ∧
  (⋃ p ∈ P, {e | e ∈ listEdges p}) = G.edgeSet

/-- `v` is an endpoint (first or last vertex) of the vertex list `p`. -/
def isEndpoint {V : Type*} (p : List V) (v : V) : Prop :=
  p.head? = some v ∨ p.getLast? = some v

open Classical in
/-- Number of paths in `P` having `v` as an endpoint. -/
noncomputable def endMult {V : Type*} (P : Finset (List V)) (v : V) : ℕ :=
  (P.filter (fun p => isEndpoint p v)).card

/- ### Basic list and edge helpers -/

lemma listEdges_mem_verts {V : Type*} {l : List V} {a b : V}
    (h : s(a, b) ∈ listEdges l) : a ∈ l ∧ b ∈ l := by
  rcases mem_listEdges_iff.mp h with ⟨i, hi, heq⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨List.getElem_mem (by omega), List.getElem_mem hi⟩
  · exact ⟨List.getElem_mem hi, List.getElem_mem (by omega)⟩

lemma listEdges_nonempty_of_two_le_length {V : Type*} {l : List V} (hl : 2 ≤ l.length) :
    listEdges l ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [listEdges_length] at this
  simp at this
  omega

lemma head_ne_getLast_of_nodup {V : Type*} {l : List V} (hl : 2 ≤ l.length) (hn : l.Nodup) :
    l.head (by intro h; simp [h] at hl) ≠ l.getLast (by intro h; simp [h] at hl) := by
  have hne : l ≠ [] := by intro h; simp [h] at hl
  rw [List.head_eq_getElem_zero hne, List.getLast_eq_getElem hne]
  intro heq
  have hinj := List.nodup_iff_injective_getElem.mp hn
  have h := congrArg Fin.val (hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨l.length - 1, by omega⟩) heq)
  dsimp at h
  omega

lemma isEndpoint_iff_of_ne_nil {V : Type*} {p : List V} (hp : p ≠ []) (v : V) :
    isEndpoint p v ↔ v = p.head hp ∨ v = p.getLast hp := by
  simp only [isEndpoint, List.head?_eq_some_head hp, List.getLast?_eq_some_getLast hp,
    Option.some.injEq, eq_comm]

lemma isEndpoint_reverse {V : Type*} (p : List V) (v : V) :
    isEndpoint p.reverse v ↔ isEndpoint p v := by
  simp only [isEndpoint, List.head?_reverse, List.getLast?_reverse, or_comm]

lemma mem_of_isEndpoint {V : Type*} {p : List V} {v : V} (h : isEndpoint p v) : v ∈ p := by
  rcases h with h | h
  · exact List.mem_of_head? h
  · exact List.mem_of_getLast? h

/-- Prefix of `p` strictly before the first occurrence of `u`. -/
def splitBefore {V : Type*} [DecidableEq V] (u : V) : List V → List V
  | [] => []
  | a :: t => if a = u then [] else a :: splitBefore u t

/-- Suffix of `p` strictly after the first occurrence of `u`. -/
def splitAfter {V : Type*} [DecidableEq V] (u : V) : List V → List V
  | [] => []
  | a :: t => if a = u then t else splitAfter u t

lemma notMem_splitBefore {V : Type*} [DecidableEq V] (u : V) (p : List V) :
    u ∉ splitBefore u p := by
  induction p with
  | nil => simp [splitBefore]
  | cons a t ih =>
    simp only [splitBefore]
    split_ifs with h
    · simp
    · simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm h, ih⟩

lemma splitBefore_append_splitAfter {V : Type*} [DecidableEq V] {u : V} {p : List V} (hu : u ∈ p) :
    splitBefore u p ++ u :: splitAfter u p = p := by
  induction p with
  | nil => simp at hu
  | cons a t ih =>
    simp only [splitBefore, splitAfter]
    split_ifs with h
    · subst h; simp
    · rcases List.mem_cons.mp hu with rfl | ht
      · exact False.elim (h rfl)
      · simp [ih ht]

lemma splitBefore_append_cons {V : Type*} [DecidableEq V] {u : V} {L R : List V} (hL : u ∉ L) :
    splitBefore u (L ++ u :: R) = L := by
  induction L with
  | nil => simp [splitBefore]
  | cons a t ih =>
    have hau : a ≠ u := fun h => hL (h ▸ List.mem_cons_self)
    have ht : u ∉ t := fun h => hL (List.mem_cons_of_mem a h)
    simp [splitBefore, hau, ih ht]

lemma splitAfter_append_cons {V : Type*} [DecidableEq V] {u : V} {L R : List V} (hL : u ∉ L) :
    splitAfter u (L ++ u :: R) = R := by
  induction L with
  | nil => simp [splitAfter]
  | cons a t ih =>
    have hau : a ≠ u := fun h => hL (h ▸ List.mem_cons_self)
    have ht : u ∉ t := fun h => hL (List.mem_cons_of_mem a h)
    simp [splitAfter, hau, ih ht]

lemma split_nodup_props {V : Type*} [DecidableEq V] {u : V} {p : List V}
    (hn : p.Nodup) (hu : u ∈ p) :
    let L := splitBefore u p
    let R := splitAfter u p
    L ++ u :: R = p ∧ u ∉ L ∧ u ∉ R ∧ L.Nodup ∧ R.Nodup ∧ List.Disjoint L R := by
  dsimp only
  have heq := splitBefore_append_splitAfter hu
  have hnd : (splitBefore u p ++ u :: splitAfter u p).Nodup := by
    rw [heq]; exact hn
  rw [List.nodup_append] at hnd
  rcases hnd with ⟨hLnd, huRnd, hdisj⟩
  rw [List.nodup_cons] at huRnd
  refine ⟨heq, notMem_splitBefore u p, huRnd.1, hLnd, huRnd.2, ?_⟩
  intro x hxL hxR
  exact hdisj x hxL x (List.mem_cons_of_mem u hxR) rfl

/- ### Endpoint multiplicity and degree accounting -/

open Classical in
lemma sum_endMult_eq_twice_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : Finset (List V)} (hP : IsPathDecomp G P) :
    ∑ v : V, endMult P v = 2 * P.card := by
  simp only [endMult, Finset.card_filter]
  rw [Finset.sum_comm]
  have hpath : ∀ p ∈ P, ∑ v : V, (if isEndpoint p v then 1 else 0) = 2 := by
    intro p hp
    rcases hP.1 p hp with ⟨hlen, hnd, _⟩
    have hne : p ≠ [] := by intro h; simp [h] at hlen
    have hneq : p.head hne ≠ p.getLast hne := head_ne_getLast_of_nodup hlen hnd
    rw [← Finset.card_filter]
    have heq : Finset.univ.filter (fun v => isEndpoint p v) = {p.head hne, p.getLast hne} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, isEndpoint_iff_of_ne_nil hne]
    rw [heq, Finset.card_pair hneq]
  rw [Finset.sum_congr rfl hpath]
  simp [mul_comm]

open Classical in
private lemma path_incident_card {V : Type*} [Fintype V] [DecidableEq V] {p : List V}
    (hlen : 2 ≤ p.length) (hnd : p.Nodup) (v : V) :
    (Finset.univ.filter (fun w => s(v, w) ∈ listEdges p)).card =
      if isEndpoint p v then 1 else if v ∈ p then 2 else 0 := by
  by_cases hv : v ∈ p
  · obtain ⟨heq, hvL, hvR, _, _, hdisj⟩ := split_nodup_props hnd hv
    set L := splitBefore v p
    set R := splitAfter v p
    have hedges : listEdges p = listEdges (L ++ [v]) ++ listEdges (v :: R) := by
      rw [← heq, listEdges_append_cons]
    have hnotL : ∀ w, s(v, w) ∉ listEdges L := fun w h => hvL (listEdges_mem_verts h).1
    have hnotR : ∀ w, s(v, w) ∉ listEdges R := fun w h => hvR (listEdges_mem_verts h).1
    have hL_edge : ∀ w, s(v, w) ∈ listEdges (L ++ [v]) ↔ L.getLast? = some w := by
      intro w
      cases hLeq : L with
      | nil => simp
      | cons a t =>
        have hLne : a :: t ≠ [] := List.cons_ne_nil a t
        rw [listEdges_append_singleton (a :: t) hLne v, List.mem_append, List.mem_singleton,
          List.getLast?_eq_some_getLast hLne, Option.some.injEq]
        have hnotL' : s(v, w) ∉ listEdges (a :: t) := hLeq ▸ hnotL w
        constructor
        · rintro (h | h)
          · exact False.elim (hnotL' h)
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exfalso
              exact (hLeq ▸ hvL) (h1 ▸ List.getLast_mem hLne)
            · exact h2.symm
        · intro h
          right
          rw [h, Sym2.eq_swap]
    have hR_edge : ∀ w, s(v, w) ∈ listEdges (v :: R) ↔ R.head? = some w := by
      intro w
      cases hReq : R with
      | nil => simp
      | cons b t =>
        simp only [listEdges_cons_cons, List.mem_cons, List.head?_cons, Option.some.injEq]
        have hnotR' : s(v, w) ∉ listEdges (b :: t) := hReq ▸ hnotR w
        constructor
        · rintro (h | h)
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2.symm
            · exfalso
              exact (hReq ▸ hvR) (h1 ▸ List.mem_cons_self)
          · exact False.elim (hnotR' h)
        · intro h
          left
          rw [h]
    have hmem_iff : ∀ w, s(v, w) ∈ listEdges p ↔ L.getLast? = some w ∨ R.head? = some w := by
      intro w
      rw [hedges, List.mem_append, hL_edge, hR_edge]
    have hlen_sum : L.length + R.length + 1 = p.length := by
      have := congrArg List.length heq
      simp only [List.length_append, List.length_cons] at this
      omega
    cases hL : L with
    | nil =>
      cases hR : R with
      | nil =>
        simp [hL, hR] at hlen_sum
        omega
      | cons b t =>
        have hend : isEndpoint p v := by
          left; rw [← heq, hL]; simp
        rw [if_pos hend]
        have hset : Finset.univ.filter (fun w => s(v, w) ∈ listEdges p) = {b} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            hmem_iff, hL, hR, List.getLast?_nil, List.head?_cons, reduceCtorEq, false_or,
            Option.some.injEq, eq_comm]
        rw [hset, Finset.card_singleton]
    | cons a t =>
      cases hR : R with
      | nil =>
        have hend : isEndpoint p v := by
          right; rw [← heq, hR]; simp
        rw [if_pos hend]
        have hLne : a :: t ≠ [] := List.cons_ne_nil a t
        have hset : Finset.univ.filter (fun w => s(v, w) ∈ listEdges p) = {(a :: t).getLast hLne} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            hmem_iff, hL, hR, List.getLast?_eq_some_getLast hLne, List.head?_nil, reduceCtorEq,
            or_false, Option.some.injEq, eq_comm]
        rw [hset, Finset.card_singleton]
      | cons b t' =>
        have hLne : a :: t ≠ [] := List.cons_ne_nil a t
        have hnotend : ¬ isEndpoint p v := by
          rintro (h | h)
          · rw [← heq, hL] at h
            simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h
            exact (hL ▸ hvL) (h ▸ List.mem_cons_self)
          · rw [← heq, hR] at h
            have hlast : (L ++ v :: b :: t').getLast? = (b :: t').getLast? := by
              rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
              simp [List.getLast?_cons]
            rw [hlast] at h
            exact (hR ▸ hvR) (List.mem_of_getLast? h)
        rw [if_neg hnotend, if_pos hv]
        have hne_wb : (a :: t).getLast hLne ≠ b := by
          intro hwb
          have hmL : (a :: t).getLast hLne ∈ L := by rw [hL]; exact List.getLast_mem hLne
          have hmR : b ∈ R := by rw [hR]; exact List.mem_cons_self
          exact hdisj hmL (hwb ▸ hmR)
        have hset : Finset.univ.filter (fun w => s(v, w) ∈ listEdges p) =
            {(a :: t).getLast hLne, b} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hmem_iff, hL, hR, List.getLast?_eq_some_getLast hLne,
            List.head?_cons, Option.some.injEq, eq_comm]
        rw [hset, Finset.card_pair hne_wb]
  · have hnotend : ¬ isEndpoint p v := fun h => hv (mem_of_isEndpoint h)
    rw [if_neg hnotend, if_neg hv]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hw
    exact hv (listEdges_mem_verts hw).1

open Classical in
/-- Degree identity: `G.degree v = endMult P v + 2 * (# paths containing v internally)`. -/
lemma degree_eq_endMult_add_twice_internal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : Finset (List V)} (hP : IsPathDecomp G P) (v : V) :
    G.degree v = endMult P v + 2 * (P.filter (fun p => v ∈ p ∧ ¬ isEndpoint p v)).card := by
  have hnb : G.neighborFinset v =
      P.biUnion (fun p => Finset.univ.filter (fun w => s(v, w) ∈ listEdges p)) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← G.mem_edgeSet, ← hP.2.2, Set.mem_iUnion₂]
    simp
  have hdisj : Set.PairwiseDisjoint (P : Set (List V))
      (fun p => Finset.univ.filter (fun w => s(v, w) ∈ listEdges p)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    exact Set.disjoint_left.mp (hP.2.1 hp₁ hp₂ hne) hw₁ hw₂
  rw [SimpleGraph.degree, hnb, Finset.card_biUnion hdisj]
  have hsum : ∑ p ∈ P, (Finset.univ.filter (fun w => s(v, w) ∈ listEdges p)).card =
      ∑ p ∈ P, ((if isEndpoint p v then 1 else 0) +
        2 * (if v ∈ p ∧ ¬ isEndpoint p v then 1 else 0)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases hP.1 p hp with ⟨hlen, hnd, _⟩
    rw [path_incident_card hlen hnd v]
    by_cases h1 : isEndpoint p v
    · simp [h1]
    · by_cases h2 : v ∈ p
      · simp [h1, h2]
      · simp [h1, h2]
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [endMult, Finset.card_filter]

open Classical in
lemma endMult_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : Finset (List V)} (hP : IsPathDecomp G P) (v : V) :
    endMult P v ≤ G.degree v := by
  have h := degree_eq_endMult_add_twice_internal hP v
  omega

open Classical in
lemma endMult_parity {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : Finset (List V)} (hP : IsPathDecomp G P) (v : V) :
    endMult P v % 2 = G.degree v % 2 := by
  have h := degree_eq_endMult_add_twice_internal hP v
  omega

open Classical in
lemma endMult_eq_zero_of_degree_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : Finset (List V)} (hP : IsPathDecomp G P) {v : V}
    (hv : G.degree v = 0) : endMult P v = 0 := by
  have h := endMult_le_degree hP v
  omega

/- ### Path decomposition modification helpers -/

open Classical in
lemma endMult_insert_of_notMem {V : Type*} [DecidableEq V] {P : Finset (List V)} {p : List V}
    (hp : p ∉ P) (v : V) :
    endMult (insert p P) v = endMult P v + if isEndpoint p v then 1 else 0 := by
  unfold endMult
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hp])]
  · omega

open Classical in
lemma endMult_erase_of_mem {V : Type*} [DecidableEq V] {P : Finset (List V)} {p : List V}
    (hp : p ∈ P) (v : V) :
    endMult (P.erase p) v + (if isEndpoint p v then 1 else 0) = endMult P v := by
  have h := endMult_insert_of_notMem (Finset.notMem_erase p P) v
  rw [Finset.insert_erase hp] at h
  exact h.symm

open Classical in
/-- Replacing a path `p ∈ P` with `p.reverse` preserves `IsPathDecomp`, `card`, and `endMult`. -/
lemma reverse_one_path {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset (List V)}
    (hP : IsPathDecomp G P) {p : List V} (hp : p ∈ P) :
    let P' := insert p.reverse (P.erase p)
    IsPathDecomp G P' ∧ P'.card = P.card ∧ (∀ v, endMult P' v = endMult P v) ∧
      p.reverse ∉ P.erase p := by
  dsimp only
  rcases hP.1 p hp with ⟨hlen, hnd, hch⟩
  have hne : p ≠ [] := by intro h; simp [h] at hlen
  have hrev_ne : p.reverse ≠ p := by
    intro heq
    have h1 : p.getLast? = p.head? := by
      have := congrArg List.head? heq
      simpa [List.head?_reverse] using this
    rw [List.getLast?_eq_some_getLast hne, List.head?_eq_some_head hne, Option.some.injEq] at h1
    exact head_ne_getLast_of_nodup hlen hnd h1.symm
  have hrev_edges : ∀ e, e ∈ listEdges p.reverse ↔ e ∈ listEdges p := by
    intro e; rw [listEdges_reverse, List.mem_reverse]
  have hrev_notMem : p.reverse ∉ P.erase p := by
    intro hmem
    have hmemP : p.reverse ∈ P := Finset.mem_of_mem_erase hmem
    have hdisj := hP.2.1 hmemP hp hrev_ne
    have hne_e : listEdges p ≠ [] := listEdges_nonempty_of_two_le_length hlen
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne_e
    exact Set.disjoint_left.mp hdisj ((hrev_edges e).mpr he) he
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, hrev_notMem⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨by simpa using hlen, List.nodup_reverse.mpr hnd,
        isChain_reverse_of_symm (fun _ _ h => h.symm) hch⟩
    · exact hP.1 q (Finset.mem_of_mem_erase hq)
  · intro q₁ hq₁ q₂ hq₂ hne'
    rw [Finset.mem_coe, Finset.mem_insert] at hq₁ hq₂
    rcases hq₁ with rfl | hq₁ <;> rcases hq₂ with rfl | hq₂
    · exact False.elim (hne' rfl)
    · have hq₂P := Finset.mem_of_mem_erase hq₂
      have hq₂ne : q₂ ≠ p := Finset.ne_of_mem_erase hq₂
      change Disjoint {e | e ∈ listEdges p.reverse} {e | e ∈ listEdges q₂}
      have heq : ({e | e ∈ listEdges p.reverse} : Set (Sym2 V)) = {e | e ∈ listEdges p} := by
        ext e; exact hrev_edges e
      rw [heq]
      exact hP.2.1 hp hq₂P hq₂ne.symm
    · have hq₁P := Finset.mem_of_mem_erase hq₁
      have hq₁ne : q₁ ≠ p := Finset.ne_of_mem_erase hq₁
      change Disjoint {e | e ∈ listEdges q₁} {e | e ∈ listEdges p.reverse}
      have heq : ({e | e ∈ listEdges p.reverse} : Set (Sym2 V)) = {e | e ∈ listEdges p} := by
        ext e; exact hrev_edges e
      rw [heq]
      exact hP.2.1 hq₁P hp hq₁ne
    · exact hP.2.1 (Finset.mem_of_mem_erase hq₁) (Finset.mem_of_mem_erase hq₂) hne'
  · ext e
    rw [← hP.2.2]
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_erase,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, rfl | ⟨_, hqP⟩, he⟩
      · exact ⟨p, hp, (hrev_edges e).mp he⟩
      · exact ⟨q, hqP, he⟩
    · rintro ⟨q, hqP, he⟩
      by_cases hqp : q = p
      · exact ⟨p.reverse, Or.inl rfl, (hrev_edges e).mpr (hqp ▸ he)⟩
      · exact ⟨q, Or.inr ⟨hqp, hqP⟩, he⟩
  · rw [Finset.card_insert_of_notMem hrev_notMem, Finset.card_erase_of_mem hp]
    have hpos : 0 < P.card := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  · intro v
    rw [endMult_insert_of_notMem hrev_notMem]
    have h1 := endMult_erase_of_mem hp v
    have h2 : isEndpoint p.reverse v ↔ isEndpoint p v := isEndpoint_reverse p v
    simp only [h2]
    omega

open Classical in
/-- Adding a single edge `s(x, y)` as the path `[x, y]` to a path decomposition of `G - s(x, y)`. -/
lemma addEdge_pathDecomp {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) {P' : Finset (List V)}
    (hP' : IsPathDecomp (G.deleteEdges {s(x, y)}) P') :
    ∃ P : Finset (List V), IsPathDecomp G P ∧ P.card = P'.card + 1 ∧
      endMult P x = endMult P' x + 1 ∧
      endMult P y = endMult P' y + 1 ∧
      ∀ w, w ≠ x → w ≠ y → endMult P w = endMult P' w := by
  have hne : x ≠ y := hxy.ne
  have hnot_edge : ∀ p ∈ P', s(x, y) ∉ listEdges p := by
    intro p hp hmem
    have hsub := listEdges_subset_of_isChain (hP'.1 p hp).2.2 _ hmem
    rw [edgeSet_deleteEdges] at hsub
    exact hsub.2 (Set.mem_singleton _)
  have hnotMem : [x, y] ∉ P' := by
    intro hmem
    exact hnot_edge [x, y] hmem (by simp)
  refine ⟨insert [x, y] P', ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · refine ⟨by simp, by simp [hne], ?_⟩
      simp [hxy]
    · rcases hP'.1 p hp with ⟨hlen, hnd, hch⟩
      exact ⟨hlen, hnd, hch.imp (fun _ _ h => (deleteEdges_le _) h)⟩
  · intro p₁ hp₁ p₂ hp₂ hne'
    rw [Finset.mem_coe, Finset.mem_insert] at hp₁ hp₂
    rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
    · exact False.elim (hne' rfl)
    · change Disjoint {e | e ∈ listEdges [x, y]} {e | e ∈ listEdges p₂}
      rw [Set.disjoint_left]
      intro e he₁ he₂
      simp only [Set.mem_ofPred_eq, listEdges_cons_cons, listEdges_singleton,
        List.mem_singleton] at he₁
      subst he₁
      exact hnot_edge p₂ hp₂ he₂
    · change Disjoint {e | e ∈ listEdges p₁} {e | e ∈ listEdges [x, y]}
      rw [Set.disjoint_right]
      intro e he₂ he₁
      simp only [Set.mem_ofPred_eq, listEdges_cons_cons, listEdges_singleton,
        List.mem_singleton] at he₂
      subst he₂
      exact hnot_edge p₁ hp₁ he₁
    · exact hP'.2.1 hp₁ hp₂ hne'
  · ext e
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_insert, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, rfl | hp, he⟩
      · simp only [listEdges_cons_cons, listEdges_singleton, List.mem_singleton] at he
        subst he; exact hxy
      · exact edgeSet_mono (deleteEdges_le _) (listEdges_subset_of_isChain (hP'.1 p hp).2.2 e he)
    · intro he
      by_cases h : e = s(x, y)
      · subst h
        exact ⟨[x, y], Or.inl rfl, by simp⟩
      · have he' : e ∈ (G.deleteEdges {s(x, y)}).edgeSet := by
          rw [edgeSet_deleteEdges]; exact ⟨he, h⟩
        rw [← hP'.2.2, Set.mem_iUnion₂] at he'
        rcases he' with ⟨p, hp, hep⟩
        exact ⟨p, Or.inr hp, hep⟩
  · exact Finset.card_insert_of_notMem hnotMem
  · rw [endMult_insert_of_notMem hnotMem]
    have hx : isEndpoint [x, y] x := Or.inl rfl
    simp [hx]
  · rw [endMult_insert_of_notMem hnotMem]
    have hy : isEndpoint [x, y] y := Or.inr rfl
    simp [hy]
  · intro w hwx hwy
    rw [endMult_insert_of_notMem hnotMem]
    have hw : ¬ isEndpoint [x, y] w := by
      rintro (h | h) <;> simp at h
      · exact hwx h.symm
      · exact hwy h.symm
    simp [hw]

end PathDecompDefs

section FanLemma

lemma isChain_iff_listEdges_subset {V : Type*} {G : SimpleGraph V} {l : List V} :
    l.IsChain G.Adj ↔ ∀ e ∈ listEdges l, e ∈ G.edgeSet := by
  constructor
  · exact listEdges_subset_of_isChain
  · intro h
    induction l with
    | nil => simp
    | cons a t ih =>
      cases t with
      | nil => simp
      | cons b t' =>
        rw [List.isChain_cons_cons]
        refine ⟨h s(a, b) (by simp), ih (fun e he => h e (by simp [he]))⟩

lemma isChain_append_right {V : Type*} {R : V → V → Prop} {l₁ l₂ : List V}
    (h : (l₁ ++ l₂).IsChain R) : l₂.IsChain R := by
  induction l₁ with
  | nil => simpa using h
  | cons a t ih =>
    cases htl : t ++ l₂ with
    | nil =>
      have : l₂ = [] := (List.append_eq_nil_iff.mp htl).2
      subst this; simp
    | cons b t' =>
      rw [List.cons_append, htl, List.isChain_cons_cons] at h
      exact ih (htl ▸ h.2)

/-- Extract a vertex-disjoint (`Nodup`) chain from any `ReflTransGen` reachability proof. -/
lemma exists_nodup_chain_of_reflTransGen {V : Type*} [DecidableEq V] {r : V → V → Prop}
    {a b : V} (h : Relation.ReflTransGen r a b) :
    ∃ (c : List V) (hc : c ≠ []), c.head hc = a ∧ c.getLast hc = b ∧ c.Nodup ∧ c.IsChain r := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[b], List.cons_ne_nil _ _, rfl, rfl, List.nodup_singleton b, List.isChain_singleton b⟩
  | @head x y hxy _ ih =>
    rcases ih with ⟨c, hc, hhd, hlt, hnd, hch⟩
    by_cases hx : x ∈ c
    · have heq := splitBefore_append_splitAfter hx
      set L := splitBefore x c
      set R := splitAfter x c
      have hnd' : (x :: R).Nodup := by
        have h1 : (L ++ x :: R).Nodup := heq ▸ hnd
        exact (List.nodup_append.mp h1).2.1
      have hch' : (x :: R).IsChain r := isChain_append_right (heq ▸ hch)
      have hlt' : (x :: R).getLast (List.cons_ne_nil _ _) = b := by
        have h1 := List.getLast_append_of_ne_nil (l := L) (l' := x :: R)
          (by rw [heq]; exact hc) (List.cons_ne_nil x R)
        have h2 : (L ++ x :: R).getLast (by rw [heq]; exact hc) = c.getLast hc := by
          congr 1
        rw [← h1, h2, hlt]
      exact ⟨x :: R, List.cons_ne_nil _ _, rfl, hlt', hnd', hch'⟩
    · refine ⟨x :: c, List.cons_ne_nil _ _, rfl, ?_, List.nodup_cons.mpr ⟨hx, hnd⟩, ?_⟩
      · rw [List.getLast_cons hc]; exact hlt
      · cases c with
        | nil => exact False.elim (hc rfl)
        | cons d t =>
          rw [List.isChain_cons_cons]
          simp only [List.head_cons] at hhd
          exact ⟨hhd ▸ hxy, hch⟩

private lemma reflTransGen_of_mem_chain {V : Type*} {r : V → V → Prop} :
    ∀ {c : List V} (hc : c ≠ []), c.IsChain r →
      ∀ y ∈ c, Relation.ReflTransGen r (c.head hc) y
  | [], hc, _, _, _ => False.elim (hc rfl)
  | [a], _, _, y, hy => by
    simp only [List.mem_singleton] at hy
    subst hy; exact Relation.ReflTransGen.refl
  | a :: b :: t, _, hch, y, hy => by
    rw [List.isChain_cons_cons] at hch
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head hch.1
        (reflTransGen_of_mem_chain (List.cons_ne_nil b t) hch.2 y hy')

/-- Left half-step of a path `p` containing `u`: `L = splitBefore u p` runs from `x` to `y` (just before `u`). -/
private def IsLeftStep {V : Type*} [DecidableEq V] (u x y : V) (p : List V) : Prop :=
  u ∈ p ∧ (splitBefore u p).head? = some x ∧ (splitBefore u p).getLast? = some y

/-- Right half-step of a path `p` containing `u`: `R = splitAfter u p` runs from `y` (just after `u`) to `x`. -/
private def IsRightStep {V : Type*} [DecidableEq V] (u x y : V) (p : List V) : Prop :=
  u ∈ p ∧ (splitAfter u p).getLast? = some x ∧ (splitAfter u p).head? = some y

private def IsStep {V : Type*} [DecidableEq V] (P : Finset (List V)) (u x y : V) (p : List V) : Prop :=
  p ∈ P ∧ (IsLeftStep u x y p ∨ IsRightStep u x y p)

private def DirAdj {V : Type*} [DecidableEq V] (P : Finset (List V)) (u x y : V) : Prop :=
  ∃ p, IsStep P u x y p

private lemma isLeftStep_edge {V : Type*} [DecidableEq V] {u x y : V} {p : List V}
    (h : IsLeftStep u x y p) : s(u, y) ∈ listEdges p := by
  rcases h with ⟨hu, _, hlast⟩
  have heq := splitBefore_append_splitAfter hu
  set L := splitBefore u p
  set R := splitAfter u p
  have hLne : L ≠ [] := by intro h; simp [h] at hlast
  have hLy : L.getLast hLne = y := by
    rw [List.getLast?_eq_some_getLast hLne, Option.some.injEq] at hlast; exact hlast
  rw [← heq, listEdges_append_cons, listEdges_append_singleton L hLne u, hLy]
  simp [Sym2.eq_swap]

private lemma isRightStep_edge {V : Type*} [DecidableEq V] {u x y : V} {p : List V}
    (h : IsRightStep u x y p) : s(u, y) ∈ listEdges p := by
  rcases h with ⟨hu, _, hhd⟩
  have heq := splitBefore_append_splitAfter hu
  set L := splitBefore u p
  set R := splitAfter u p
  cases hReq : R with
  | nil => simp [hReq] at hhd
  | cons b t =>
    simp only [hReq, List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    rw [← heq, hReq, listEdges_append_cons]
    simp

private lemma isStep_edge {V : Type*} [DecidableEq V] {P : Finset (List V)} {u x y : V} {p : List V}
    (h : IsStep P u x y p) : s(u, y) ∈ listEdges p :=
  h.2.elim isLeftStep_edge isRightStep_edge

private lemma splitBefore_reverse {V : Type*} [DecidableEq V] {u : V} {p : List V}
    (hnd : p.Nodup) (hu : u ∈ p) :
    splitBefore u p.reverse = (splitAfter u p).reverse := by
  obtain ⟨heq, _, huR, _, _, _⟩ := split_nodup_props hnd hu
  have hrev : p.reverse = (splitAfter u p).reverse ++ u :: (splitBefore u p).reverse := by
    conv_lhs => rw [← heq]
    rw [List.reverse_append, List.reverse_cons, List.append_assoc]
    rfl
  rw [hrev, splitBefore_append_cons (by simpa using huR)]

private lemma splitAfter_reverse {V : Type*} [DecidableEq V] {u : V} {p : List V}
    (hnd : p.Nodup) (hu : u ∈ p) :
    splitAfter u p.reverse = (splitBefore u p).reverse := by
  obtain ⟨heq, _, huR, _, _, _⟩ := split_nodup_props hnd hu
  have hrev : p.reverse = (splitAfter u p).reverse ++ u :: (splitBefore u p).reverse := by
    conv_lhs => rw [← heq]
    rw [List.reverse_append, List.reverse_cons, List.append_assoc]
    rfl
  rw [hrev, splitAfter_append_cons (by simpa using huR)]

private lemma isLeftStep_reverse_iff {V : Type*} [DecidableEq V] {u x y : V} {p : List V}
    (hnd : p.Nodup) : IsLeftStep u x y p.reverse ↔ IsRightStep u x y p := by
  constructor
  · rintro ⟨hu, h1, h2⟩
    have hu' : u ∈ p := List.mem_reverse.mp hu
    rw [splitBefore_reverse hnd hu', List.head?_reverse] at h1
    rw [splitBefore_reverse hnd hu', List.getLast?_reverse] at h2
    exact ⟨hu', h1, h2⟩
  · rintro ⟨hu, h1, h2⟩
    refine ⟨List.mem_reverse.mpr hu, ?_, ?_⟩
    · rw [splitBefore_reverse hnd hu, List.head?_reverse]; exact h1
    · rw [splitBefore_reverse hnd hu, List.getLast?_reverse]; exact h2

private lemma isRightStep_reverse_iff {V : Type*} [DecidableEq V] {u x y : V} {p : List V}
    (hnd : p.Nodup) : IsRightStep u x y p.reverse ↔ IsLeftStep u x y p := by
  have h := isLeftStep_reverse_iff (u := u) (x := x) (y := y) (p := p.reverse) (List.nodup_reverse.mpr hnd)
  simpa using h.symm

private lemma dirAdj_reverse_one_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : Finset (List V)} (hP : IsPathDecomp G P) {p₀ : List V} (hp₀ : p₀ ∈ P)
    {u a b : V} (h : DirAdj P u a b) :
    DirAdj (insert p₀.reverse (P.erase p₀)) u a b := by
  rcases h with ⟨q, hqP, hstep⟩
  by_cases hqp : q = p₀
  · subst hqp
    have hnd := (hP.1 q hp₀).2.1
    refine ⟨q.reverse, Finset.mem_insert_self _ _, ?_⟩
    rcases hstep with hl | hr
    · exact Or.inr ((isRightStep_reverse_iff hnd).mpr hl)
    · exact Or.inl ((isLeftStep_reverse_iff hnd).mpr hr)
  · exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqp, hqP⟩), hstep⟩

private lemma isStep_of_isEndpoint {V : Type*} [DecidableEq V] {P : Finset (List V)}
    {u x : V} {p : List V} (hp : p ∈ P) (hu : u ∈ p) (hxu : x ≠ u) (hend : isEndpoint p x) :
    ∃ y, IsStep P u x y p := by
  have heq := splitBefore_append_splitAfter hu
  set L := splitBefore u p
  set R := splitAfter u p
  rcases hend with hhd | hlt
  · cases hLeq : L with
    | nil =>
      rw [← heq, hLeq] at hhd
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhd
      exact False.elim (hxu hhd.symm)
    | cons a t =>
      have hLne : a :: t ≠ [] := List.cons_ne_nil a t
      rw [← heq, hLeq] at hhd
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      refine ⟨(a :: t).getLast hLne, hp, Or.inl ⟨hu, ?_, ?_⟩⟩
      · change L.head? = some a; simp [hLeq]
      · change L.getLast? = some ((a :: t).getLast hLne)
        rw [hLeq, List.getLast?_eq_some_getLast hLne]
  · cases hReq : R with
    | nil =>
      rw [← heq, hReq] at hlt
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hlt
      exact False.elim (hxu hlt.symm)
    | cons b t =>
      rw [← heq, hReq] at hlt
      have hlt' : (L ++ u :: b :: t).getLast? = (b :: t).getLast? := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        simp [List.getLast?_cons]
      rw [hlt'] at hlt
      refine ⟨b, hp, Or.inr ⟨hu, ?_, ?_⟩⟩
      · change R.getLast? = some x; rw [hReq]; exact hlt
      · change R.head? = some b; simp [hReq]

private lemma isStep_unique {V : Type*} [DecidableEq V] {G' : SimpleGraph V}
    {P : Finset (List V)} (hP : IsPathDecomp G' P) {u x₁ x₂ y : V} {p₁ p₂ : List V}
    (h₁ : IsStep P u x₁ y p₁) (h₂ : IsStep P u x₂ y p₂) : p₁ = p₂ ∧ x₁ = x₂ := by
  have he₁ := isStep_edge h₁
  have he₂ := isStep_edge h₂
  have hp : p₁ = p₂ := by
    by_contra hne
    exact Set.disjoint_left.mp (hP.2.1 h₁.1 h₂.1 hne) he₁ he₂
  subst hp
  refine ⟨rfl, ?_⟩
  have hnd := (hP.1 p₁ h₁.1).2.1
  rcases h₁.2 with ⟨hu, hx₁, hy₁⟩ | ⟨hu, hx₁, hy₁⟩ <;>
    rcases h₂.2 with ⟨_, hx₂, hy₂⟩ | ⟨_, hx₂, hy₂⟩
  · rw [hx₁] at hx₂; exact Option.some.inj hx₂
  · exfalso
    obtain ⟨_, _, _, _, _, hdisj⟩ := split_nodup_props hnd hu
    exact hdisj (List.mem_of_getLast? hy₁) (List.mem_of_head? hy₂)
  · exfalso
    obtain ⟨_, _, _, _, _, hdisj⟩ := split_nodup_props hnd hu
    exact hdisj (List.mem_of_getLast? hy₂) (List.mem_of_head? hy₁)
  · rw [hx₁] at hx₂; exact Option.some.inj hx₂

open Classical in
/-- Reversing the left segment `L` before `u` in `p₀ = L ++ u :: R` replaces edge `s(u, x₁)` by `s(u, x₀)`. -/
private lemma flip_left_step {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u x₀ x₁ : V} (hx₀ : G.Adj u x₀) (hne : x₀ ≠ x₁)
    {P' : Finset (List V)} (hP' : IsPathDecomp (G.deleteEdges {s(u, x₀)}) P')
    {p₀ : List V} (hp₀ : p₀ ∈ P') (hstep : IsLeftStep u x₀ x₁ p₀) :
    let p₀' := (splitBefore u p₀).reverse ++ u :: splitAfter u p₀
    let P'' := insert p₀' (P'.erase p₀)
    IsPathDecomp (G.deleteEdges {s(u, x₁)}) P'' ∧
    P''.card = P'.card ∧
    endMult P'' x₀ = endMult P' x₀ - 1 ∧
    endMult P'' x₁ = endMult P' x₁ + 1 ∧
    (∀ w, w ≠ x₀ → w ≠ x₁ → endMult P'' w = endMult P' w) ∧
    (∀ a b, a ≠ x₀ → DirAdj P' u a b → DirAdj P'' u a b) ∧
    (∀ Q ∈ P', u ∉ Q → Q ∈ P'') := by
  dsimp only
  rcases hP'.1 p₀ hp₀ with ⟨hlen₀, hnd₀, hch₀⟩
  rcases hstep with ⟨hu₀, hLhd, hLlt⟩
  obtain ⟨heq₀, huL, huR, hLnd, hRnd, hdisjLR⟩ := split_nodup_props hnd₀ hu₀
  set L := splitBefore u p₀
  set R := splitAfter u p₀
  set p₀' := L.reverse ++ u :: R
  set P'' := insert p₀' (P'.erase p₀)
  have hLne : L ≠ [] := by intro h; simp [h] at hLhd
  have hLr_ne : L.reverse ≠ [] := by simp [hLne]
  have hL_head : L.head hLne = x₀ := by
    rw [List.head?_eq_some_head hLne, Option.some.injEq] at hLhd; exact hLhd
  have hL_last : L.getLast hLne = x₁ := by
    rw [List.getLast?_eq_some_getLast hLne, Option.some.injEq] at hLlt; exact hLlt
  have hLr_last : L.reverse.getLast hLr_ne = x₀ := by
    rw [List.getLast_reverse]; exact hL_head
  have hLr_head : L.reverse.head hLr_ne = x₁ := by
    rw [List.head_reverse]; exact hL_last
  have hx₁L : x₁ ∈ L := hL_last ▸ List.getLast_mem hLne
  have hx₀L : x₀ ∈ L := hL_head ▸ List.head_mem hLne
  have hux₁_in : s(u, x₁) ∈ listEdges p₀ := isLeftStep_edge ⟨hu₀, hLhd, hLlt⟩
  have hnot_ux₀_P' : ∀ q ∈ P', s(u, x₀) ∉ listEdges q := by
    intro q hq hmem
    have hsub := listEdges_subset_of_isChain (hP'.1 q hq).2.2 _ hmem
    rw [edgeSet_deleteEdges] at hsub
    exact hsub.2 (Set.mem_singleton _)
  have hnot_ux₁_other : ∀ q ∈ P'.erase p₀, s(u, x₁) ∉ listEdges q := by
    intro q hq hmem
    exact Set.disjoint_left.mp (hP'.2.1 (Finset.mem_of_mem_erase hq) hp₀ (Finset.ne_of_mem_erase hq))
      hmem hux₁_in
  have hnot_ux₁_L : s(u, x₁) ∉ listEdges L := fun h => huL (listEdges_mem_verts h).1
  have hnot_ux₁_uR : s(u, x₁) ∉ listEdges (u :: R) := by
    intro h
    have hx₁_uR : x₁ ∈ u :: R := (listEdges_mem_verts h).2
    rcases List.mem_cons.mp hx₁_uR with rfl | hx₁R
    · exact huL hx₁L
    · exact hdisjLR hx₁L hx₁R
  have hedges₀ : listEdges p₀ = listEdges L ++ [s(x₁, u)] ++ listEdges (u :: R) := by
    rw [← heq₀, listEdges_append_cons, listEdges_append_singleton L hLne u, hL_last]
  have hedges₀' : listEdges p₀' = listEdges L.reverse ++ [s(x₀, u)] ++ listEdges (u :: R) := by
    rw [listEdges_append_cons, listEdges_append_singleton L.reverse hLr_ne u, hLr_last]
  have hs_ne : s(u, x₀) ≠ s(u, x₁) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hne h2
    · exact hx₀.ne h2.symm
  have hmem_p₀' : ∀ e, e ∈ listEdges p₀' ↔
      (e ∈ listEdges p₀ ∧ e ≠ s(u, x₁)) ∨ e = s(u, x₀) := by
    intro e
    rw [hedges₀', hedges₀]
    simp only [List.mem_append, List.mem_singleton, listEdges_reverse, List.mem_reverse]
    have hswap0 : s(x₀, u) = s(u, x₀) := Sym2.eq_swap
    have hswap1 : s(x₁, u) = s(u, x₁) := Sym2.eq_swap
    rw [hswap0, hswap1]
    constructor
    · rintro ((heL | rfl) | heR)
      · left; exact ⟨Or.inl (Or.inl heL), fun h => hnot_ux₁_L (h ▸ heL)⟩
      · right; rfl
      · left; exact ⟨Or.inr heR, fun h => hnot_ux₁_uR (h ▸ heR)⟩
    · rintro (⟨(heL | rfl) | heR, hne1⟩ | rfl)
      · exact Or.inl (Or.inl heL)
      · exact False.elim (hne1 rfl)
      · exact Or.inr heR
      · exact Or.inl (Or.inr rfl)
  have hux₀_in_p₀' : s(u, x₀) ∈ listEdges p₀' := (hmem_p₀' _).mpr (Or.inr rfl)
  have hp₀'_notMem : p₀' ∉ P'.erase p₀ := by
    intro hmem
    exact hnot_ux₀_P' p₀' (Finset.mem_of_mem_erase hmem) hux₀_in_p₀'
  have hlen₀' : 2 ≤ p₀'.length := by
    have hlen_eq : p₀'.length = p₀.length := by
      rw [← heq₀]; simp [p₀']
    omega
  have hnd₀' : p₀'.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr hLnd, List.nodup_cons.mpr ⟨huR, hRnd⟩, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [List.mem_reverse] at ha
    rcases List.mem_cons.mp hb with rfl | hbR
    · exact huL ha
    · exact hdisjLR ha hbR
  have hch₀' : p₀'.IsChain (G.deleteEdges {s(u, x₁)}).Adj := by
    rw [isChain_iff_listEdges_subset]
    intro e he
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    rcases (hmem_p₀' e).mp he with ⟨he₀, hne1⟩ | rfl
    · exact ⟨edgeSet_mono (deleteEdges_le _) (listEdges_subset_of_isChain hch₀ e he₀), hne1⟩
    · exact ⟨hx₀, hs_ne⟩
  have hdecomp : IsPathDecomp (G.deleteEdges {s(u, x₁)}) P'' := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨hlen₀', hnd₀', hch₀'⟩
      · rcases hP'.1 q (Finset.mem_of_mem_erase hq) with ⟨hlen, hnd, hch⟩
        refine ⟨hlen, hnd, ?_⟩
        rw [isChain_iff_listEdges_subset]
        intro e he
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨edgeSet_mono (deleteEdges_le _) (listEdges_subset_of_isChain hch e he), ?_⟩
        intro heq1; subst heq1
        exact hnot_ux₁_other q hq he
    · intro q₁ hq₁ q₂ hq₂ hne'
      rw [Finset.mem_coe, Finset.mem_insert] at hq₁ hq₂
      rcases hq₁ with rfl | hq₁ <;> rcases hq₂ with rfl | hq₂
      · exact False.elim (hne' rfl)
      · change Disjoint {e | e ∈ listEdges p₀'} {e | e ∈ listEdges q₂}
        rw [Set.disjoint_left]
        intro e he₁ he₂
        rcases (hmem_p₀' e).mp he₁ with ⟨he₀, _⟩ | rfl
        · exact Set.disjoint_left.mp (hP'.2.1 hp₀ (Finset.mem_of_mem_erase hq₂)
            (Finset.ne_of_mem_erase hq₂).symm) he₀ he₂
        · exact hnot_ux₀_P' q₂ (Finset.mem_of_mem_erase hq₂) he₂
      · change Disjoint {e | e ∈ listEdges q₁} {e | e ∈ listEdges p₀'}
        rw [Set.disjoint_right]
        intro e he₂ he₁
        rcases (hmem_p₀' e).mp he₂ with ⟨he₀, _⟩ | rfl
        · exact Set.disjoint_left.mp (hP'.2.1 (Finset.mem_of_mem_erase hq₁) hp₀
            (Finset.ne_of_mem_erase hq₁)) he₁ he₀
        · exact hnot_ux₀_P' q₁ (Finset.mem_of_mem_erase hq₁) he₁
      · exact hP'.2.1 (Finset.mem_of_mem_erase hq₁) (Finset.mem_of_mem_erase hq₂) hne'
    · ext e
      simp only [P'', Set.mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_erase,
        Set.mem_ofPred_eq, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨q, rfl | ⟨hqne, hqP⟩, he⟩
        · have h := isChain_iff_listEdges_subset.mp hch₀' e he
          rw [edgeSet_deleteEdges] at h
          exact h
        · refine ⟨edgeSet_mono (deleteEdges_le _) (listEdges_subset_of_isChain (hP'.1 q hqP).2.2 e he), ?_⟩
          intro h1; subst h1
          exact hnot_ux₁_other q (Finset.mem_erase.mpr ⟨hqne, hqP⟩) he
      · rintro ⟨heG, hne1⟩
        by_cases he0 : e = s(u, x₀)
        · subst he0
          exact ⟨p₀', Or.inl rfl, hux₀_in_p₀'⟩
        · have heG' : e ∈ (G.deleteEdges {s(u, x₀)}).edgeSet := by
            rw [edgeSet_deleteEdges]; exact ⟨heG, he0⟩
          rw [← hP'.2.2, Set.mem_iUnion₂] at heG'
          rcases heG' with ⟨q, hqP, heq⟩
          by_cases hqp : q = p₀
          · exact ⟨p₀', Or.inl rfl, (hmem_p₀' e).mpr (Or.inl ⟨hqp ▸ heq, hne1⟩)⟩
          · exact ⟨q, Or.inr ⟨hqp, hqP⟩, heq⟩
  have hcard : P''.card = P'.card := by
    rw [Finset.card_insert_of_notMem hp₀'_notMem, Finset.card_erase_of_mem hp₀]
    have hpos : 0 < P'.card := Finset.card_pos.mpr ⟨p₀, hp₀⟩
    omega
  -- Endpoint accounting for p₀ vs p₀'
  have hp₀_head : p₀.head? = some x₀ := by
    rw [← heq₀, List.head?_append_of_ne_nil _ hLne]; exact hLhd
  have hp₀'_head : p₀'.head? = some x₁ := by
    rw [List.head?_append_of_ne_nil _ hLr_ne, List.head?_reverse]; exact hLlt
  have hp₀_last_eq : p₀'.getLast? = p₀.getLast? := by
    rw [← heq₀]
    simp only [p₀', List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u R)]
  have hlast_ne_x₀ : p₀.getLast? ≠ some x₀ := by
    intro h
    have hmem : x₀ ∈ u :: R := by
      rw [← heq₀, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u R)] at h
      exact List.mem_of_getLast? h
    rcases List.mem_cons.mp hmem with rfl | hR
    · exact huL hx₀L
    · exact hdisjLR hx₀L hR
  have hlast_ne_x₁ : p₀.getLast? ≠ some x₁ := by
    intro h
    have hmem : x₁ ∈ u :: R := by
      rw [← heq₀, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u R)] at h
      exact List.mem_of_getLast? h
    rcases List.mem_cons.mp hmem with rfl | hR
    · exact huL hx₁L
    · exact hdisjLR hx₁L hR
  have hend_x₀ : isEndpoint p₀ x₀ ∧ ¬ isEndpoint p₀' x₀ := by
    refine ⟨Or.inl hp₀_head, ?_⟩
    rintro (h | h)
    · rw [hp₀'_head, Option.some.injEq] at h; exact hne h.symm
    · rw [hp₀_last_eq] at h; exact hlast_ne_x₀ h
  have hend_x₁ : ¬ isEndpoint p₀ x₁ ∧ isEndpoint p₀' x₁ := by
    refine ⟨?_, Or.inl hp₀'_head⟩
    rintro (h | h)
    · rw [hp₀_head, Option.some.injEq] at h; exact hne h
    · exact hlast_ne_x₁ h
  have hend_other : ∀ w, w ≠ x₀ → w ≠ x₁ → (isEndpoint p₀' w ↔ isEndpoint p₀ w) := by
    intro w hwx₀ hwx₁
    simp only [isEndpoint, hp₀_head, hp₀'_head, hp₀_last_eq, Option.some.injEq]
    constructor
    · rintro (rfl | h)
      · exact False.elim (hwx₁ rfl)
      · exact Or.inr h
    · rintro (rfl | h)
      · exact False.elim (hwx₀ rfl)
      · exact Or.inr h
  refine ⟨hdecomp, hcard, ?_, ?_, ?_, ?_, ?_⟩
  · rw [endMult_insert_of_notMem hp₀'_notMem]
    have h1 := endMult_erase_of_mem hp₀ x₀
    simp only [hend_x₀.1, hend_x₀.2, ↓reduceIte] at h1 ⊢
    omega
  · rw [endMult_insert_of_notMem hp₀'_notMem]
    have h1 := endMult_erase_of_mem hp₀ x₁
    simp only [hend_x₁.1, hend_x₁.2, ↓reduceIte] at h1 ⊢
    omega
  · intro w hwx₀ hwx₁
    rw [endMult_insert_of_notMem hp₀'_notMem]
    have h1 := endMult_erase_of_mem hp₀ w
    simp only [hend_other w hwx₀ hwx₁]
    omega
  · intro a b ha hdir
    rcases hdir with ⟨q, hqP, hqstep⟩
    by_cases hqp : q = p₀
    · subst hqp
      rcases hqstep with ⟨_, h1, _⟩ | ⟨_, h1, h2⟩
      · rw [hLhd, Option.some.injEq] at h1
        exact False.elim (ha h1.symm)
      · refine ⟨p₀', Finset.mem_insert_self _ _, Or.inr ⟨?_, ?_, ?_⟩⟩
        · simp [p₀']
        · rw [splitAfter_append_cons (by simpa using huL)]; exact h1
        · rw [splitAfter_append_cons (by simpa using huL)]; exact h2
    · exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqp, hqP⟩), hqstep⟩
  · intro Q hQP huQ
    have hQne : Q ≠ p₀ := fun h => huQ (h ▸ hu₀)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hQne, hQP⟩)

open Classical in
/-- Base step: extending a path `Q` ending at `x₀` (not containing `u`) by edge `s(x₀, u)`. -/
private lemma extend_end_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u x₀ : V} (hx₀ : G.Adj u x₀)
    {P' : Finset (List V)} (hP' : IsPathDecomp (G.deleteEdges {s(u, x₀)}) P')
    {Q : List V} (hQP : Q ∈ P') (hQlt : Q.getLast? = some x₀) (huQ : u ∉ Q) :
    ∃ P : Finset (List V), IsPathDecomp G P ∧ P.card = P'.card ∧
      endMult P u = endMult P' u + 1 ∧
      endMult P x₀ = endMult P' x₀ - 1 ∧
      ∀ w, w ≠ u → w ≠ x₀ → endMult P w = endMult P' w := by
  rcases hP'.1 Q hQP with ⟨hlenQ, hndQ, hchQ⟩
  have hQne : Q ≠ [] := by intro h; simp [h] at hlenQ
  have hQlast : Q.getLast hQne = x₀ := by
    rw [List.getLast?_eq_some_getLast hQne, Option.some.injEq] at hQlt; exact hQlt
  set Q' := Q ++ [u]
  set P := insert Q' (P'.erase Q)
  have hnot_ux₀_P' : ∀ q ∈ P', s(u, x₀) ∉ listEdges q := by
    intro q hq hmem
    have hsub := listEdges_subset_of_isChain (hP'.1 q hq).2.2 _ hmem
    rw [edgeSet_deleteEdges] at hsub
    exact hsub.2 (Set.mem_singleton _)
  have hedgesQ' : listEdges Q' = listEdges Q ++ [s(x₀, u)] := by
    rw [listEdges_append_singleton Q hQne u, hQlast]
  have hux₀_in_Q' : s(u, x₀) ∈ listEdges Q' := by
    rw [hedgesQ']; simp [Sym2.eq_swap]
  have hQ'_notMem : Q' ∉ P'.erase Q := by
    intro hmem
    exact hnot_ux₀_P' Q' (Finset.mem_of_mem_erase hmem) hux₀_in_Q'
  have hndQ' : Q'.Nodup := by
    rw [List.nodup_append]
    refine ⟨hndQ, List.nodup_singleton u, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    subst hb hab
    exact huQ ha
  have hchQ' : Q'.IsChain G.Adj := by
    rw [isChain_iff_listEdges_subset]
    intro e he
    rw [hedgesQ', List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact edgeSet_mono (deleteEdges_le _) (listEdges_subset_of_isChain hchQ e he)
    · exact hx₀.symm
  have hdecomp : IsPathDecomp G P := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨by simp [Q']; omega, hndQ', hchQ'⟩
      · rcases hP'.1 q (Finset.mem_of_mem_erase hq) with ⟨hlen, hnd, hch⟩
        exact ⟨hlen, hnd, hch.imp (fun _ _ h => (deleteEdges_le _) h)⟩
    · intro q₁ hq₁ q₂ hq₂ hne'
      rw [Finset.mem_coe, Finset.mem_insert] at hq₁ hq₂
      rcases hq₁ with rfl | hq₁ <;> rcases hq₂ with rfl | hq₂
      · exact False.elim (hne' rfl)
      · change Disjoint {e | e ∈ listEdges Q'} {e | e ∈ listEdges q₂}
        rw [Set.disjoint_left]
        intro e he₁ he₂
        change e ∈ listEdges Q' at he₁
        rw [hedgesQ', List.mem_append, List.mem_singleton] at he₁
        rcases he₁ with he₁ | rfl
        · exact Set.disjoint_left.mp (hP'.2.1 hQP (Finset.mem_of_mem_erase hq₂)
            (Finset.ne_of_mem_erase hq₂).symm) he₁ he₂
        · change s(x₀, u) ∈ listEdges q₂ at he₂
          rw [Sym2.eq_swap] at he₂
          exact hnot_ux₀_P' q₂ (Finset.mem_of_mem_erase hq₂) he₂
      · change Disjoint {e | e ∈ listEdges q₁} {e | e ∈ listEdges Q'}
        rw [Set.disjoint_right]
        intro e he₂ he₁
        change e ∈ listEdges Q' at he₂
        rw [hedgesQ', List.mem_append, List.mem_singleton] at he₂
        rcases he₂ with he₂ | rfl
        · exact Set.disjoint_left.mp (hP'.2.1 (Finset.mem_of_mem_erase hq₁) hQP
            (Finset.ne_of_mem_erase hq₁)) he₁ he₂
        · change s(x₀, u) ∈ listEdges q₁ at he₁
          rw [Sym2.eq_swap] at he₁
          exact hnot_ux₀_P' q₁ (Finset.mem_of_mem_erase hq₁) he₁
      · exact hP'.2.1 (Finset.mem_of_mem_erase hq₁) (Finset.mem_of_mem_erase hq₂) hne'
    · ext e
      simp only [P, Set.mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_erase,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨q, rfl | ⟨_, hqP⟩, he⟩
        · exact isChain_iff_listEdges_subset.mp hchQ' e he
        · exact edgeSet_mono (deleteEdges_le _) (listEdges_subset_of_isChain (hP'.1 q hqP).2.2 e he)
      · intro heG
        by_cases he0 : e = s(u, x₀)
        · subst he0
          exact ⟨Q', Or.inl rfl, hux₀_in_Q'⟩
        · have heG' : e ∈ (G.deleteEdges {s(u, x₀)}).edgeSet := by
            rw [edgeSet_deleteEdges]; exact ⟨heG, he0⟩
          rw [← hP'.2.2, Set.mem_iUnion₂] at heG'
          rcases heG' with ⟨q, hqP, heq⟩
          by_cases hqQ : q = Q
          · exact ⟨Q', Or.inl rfl, by rw [hedgesQ', List.mem_append]; exact Or.inl (hqQ ▸ heq)⟩
          · exact ⟨q, Or.inr ⟨hqQ, hqP⟩, heq⟩
  have hQ'_head : Q'.head? = Q.head? := List.head?_append_of_ne_nil Q hQne
  have hQ'_last : Q'.getLast? = some u := by simp [Q']
  have hQhead_ne_x₀ : Q.head? ≠ some x₀ := by
    intro h
    have h1 : Q.head hQne = x₀ := by
      rw [List.head?_eq_some_head hQne, Option.some.injEq] at h; exact h
    exact head_ne_getLast_of_nodup hlenQ hndQ (h1.trans hQlast.symm)
  have hend_u : ¬ isEndpoint Q u ∧ isEndpoint Q' u :=
    ⟨fun h => huQ (mem_of_isEndpoint h), Or.inr hQ'_last⟩
  have hend_x₀ : isEndpoint Q x₀ ∧ ¬ isEndpoint Q' x₀ := by
    refine ⟨Or.inr hQlt, ?_⟩
    rintro (h | h)
    · rw [hQ'_head] at h; exact hQhead_ne_x₀ h
    · rw [hQ'_last, Option.some.injEq] at h; exact hx₀.ne h
  have hend_other : ∀ w, w ≠ u → w ≠ x₀ → (isEndpoint Q' w ↔ isEndpoint Q w) := by
    intro w hwu hwx₀
    simp only [isEndpoint, hQ'_head, hQ'_last, hQlt, Option.some.injEq]
    constructor
    · rintro (h | rfl)
      · exact Or.inl h
      · exact False.elim (hwu rfl)
    · rintro (h | rfl)
      · exact Or.inl h
      · exact False.elim (hwx₀ rfl)
  refine ⟨P, hdecomp, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hQ'_notMem, Finset.card_erase_of_mem hQP]
    have hpos : 0 < P'.card := Finset.card_pos.mpr ⟨Q, hQP⟩
    omega
  · rw [endMult_insert_of_notMem hQ'_notMem]
    have h1 := endMult_erase_of_mem hQP u
    simp only [hend_u.1, hend_u.2, ↓reduceIte] at h1 ⊢
    omega
  · rw [endMult_insert_of_notMem hQ'_notMem]
    have h1 := endMult_erase_of_mem hQP x₀
    simp only [hend_x₀.1, hend_x₀.2, ↓reduceIte] at h1 ⊢
    omega
  · intro w hwu hwx₀
    rw [endMult_insert_of_notMem hQ'_notMem]
    have h1 := endMult_erase_of_mem hQP w
    simp only [hend_other w hwu hwx₀]
    omega

open Classical in
/-- Inductive reconfiguration along a vertex-disjoint directed chain `c = [x₀, ..., x_s]`. -/
private lemma fan2_chain {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V} :
    ∀ (c : List V) (hc : c ≠ []) (x₀ : V) (_ : c.head hc = x₀)
      (_ : c.Nodup) (_ : ∀ x ∈ c, G.Adj u x)
      (P' : Finset (List V))
      (_ : IsPathDecomp (G.deleteEdges {s(u, x₀)}) P')
      (_ : c.IsChain (DirAdj P' u))
      (_ : ∃ Q ∈ P', isEndpoint Q (c.getLast hc) ∧ u ∉ Q),
      ∃ P : Finset (List V), IsPathDecomp G P ∧ P.card = P'.card ∧
        endMult P u = endMult P' u + 1 ∧
        endMult P x₀ = endMult P' x₀ - 1 ∧
        ∀ w, w ≠ u → w ≠ x₀ → endMult P w = endMult P' w
  | [], hc, _, _, _, _, _, _, _, _ => False.elim (hc rfl)
  | [a], _, x₀, hx₀, _, hadj, P', hP', _, hQ => by
    simp only [List.head_cons] at hx₀
    subst hx₀
    rcases hQ with ⟨Q, hQP, hend, huQ⟩
    simp only [List.getLast_singleton] at hend
    have hadj_a : G.Adj u a := hadj a List.mem_cons_self
    rcases hend with hhd | hlt
    · obtain ⟨hP_rev, hcard_rev, hend_rev, _⟩ := reverse_one_path hP' hQP
      have hQrev_lt : Q.reverse.getLast? = some a := by
        rw [List.getLast?_reverse]; exact hhd
      have huQrev : u ∉ Q.reverse := by simpa using huQ
      obtain ⟨P, hP, hcard, hu_em, ha_em, hoth⟩ :=
        extend_end_path hadj_a hP_rev (Finset.mem_insert_self _ _) hQrev_lt huQrev
      exact ⟨P, hP, hcard.trans hcard_rev, by rw [hu_em, hend_rev],
        by rw [ha_em, hend_rev], fun w hwu hwa => by rw [hoth w hwu hwa, hend_rev]⟩
    · exact extend_end_path hadj_a hP' hQP hlt huQ
  | a :: b :: t, _, x₀, hx₀, hnd, hadj, P', hP', hch, hQ => by
    simp only [List.head_cons] at hx₀
    subst hx₀
    rw [List.nodup_cons] at hnd
    have hab : a ≠ b := fun h => hnd.1 (h ▸ List.mem_cons_self)
    have hadj_a : G.Adj u a := hadj a List.mem_cons_self
    have hadj_tail : ∀ x ∈ b :: t, G.Adj u x := fun x hx => hadj x (List.mem_cons_of_mem a hx)
    rw [List.isChain_cons_cons] at hch
    rcases hch with ⟨⟨p₀, hp₀P, hstep⟩, hch_tail⟩
    have hstep_run : ∀ (P₁ : Finset (List V)) (p₁ : List V),
        IsPathDecomp (G.deleteEdges {s(u, a)}) P₁ →
        P₁.card = P'.card →
        (∀ w, endMult P₁ w = endMult P' w) →
        p₁ ∈ P₁ → IsLeftStep u a b p₁ →
        (b :: t).IsChain (DirAdj P₁ u) →
        (∃ Q ∈ P₁, isEndpoint Q ((b :: t).getLast (List.cons_ne_nil b t)) ∧ u ∉ Q) →
        ∃ P : Finset (List V), IsPathDecomp G P ∧ P.card = P'.card ∧
          endMult P u = endMult P' u + 1 ∧
          endMult P a = endMult P' a - 1 ∧
          ∀ w, w ≠ u → w ≠ a → endMult P w = endMult P' w := by
      intro P₁ p₁ hP₁ hcard₁ hend₁ hp₁P hleft hch₁ hQ₁
      obtain ⟨hP₂, hcard₂, ha₂, hb₂, hoth₂, hdir₂, hkeepQ⟩ :=
        flip_left_step hadj_a hab hP₁ hp₁P hleft
      have hch₂ : (b :: t).IsChain (DirAdj (insert ((splitBefore u p₁).reverse ++ u :: splitAfter u p₁)
          (P₁.erase p₁)) u) := by
        rw [List.isChain_iff_getElem] at hch₁ ⊢
        intro i hi
        have hmem_i : (b :: t)[i] ∈ b :: t := List.getElem_mem (by omega)
        have hne_a : (b :: t)[i] ≠ a := fun h => hnd.1 (h ▸ hmem_i)
        exact hdir₂ _ _ hne_a (hch₁ i hi)
      have hQ₂ : ∃ Q ∈ insert ((splitBefore u p₁).reverse ++ u :: splitAfter u p₁) (P₁.erase p₁),
          isEndpoint Q ((b :: t).getLast (List.cons_ne_nil b t)) ∧ u ∉ Q := by
        rcases hQ₁ with ⟨Q, hQP₁, hQend, huQ⟩
        exact ⟨Q, hkeepQ Q hQP₁ huQ, hQend, huQ⟩
      obtain ⟨P, hP, hcardP, huP, hbP, hothP⟩ :=
        fan2_chain (b :: t) (List.cons_ne_nil b t) b rfl hnd.2 hadj_tail _ hP₂ hch₂ hQ₂
      have hua : u ≠ a := hadj_a.ne
      have hub : u ≠ b := (hadj b (List.mem_cons_of_mem a List.mem_cons_self)).ne
      refine ⟨P, hP, by omega, ?_, ?_, ?_⟩
      · rw [huP, hoth₂ u hua hub, hend₁ u]
      · rw [hothP a hua.symm hab, ha₂, hend₁ a]
      · intro w hwu hwa
        by_cases hwb : w = b
        · subst hwb
          rw [hbP, hb₂, hend₁ w]; omega
        · rw [hothP w hwu hwb, hoth₂ w hwa hwb, hend₁ w]
    have hQ' : ∃ Q ∈ P', isEndpoint Q ((b :: t).getLast (List.cons_ne_nil b t)) ∧ u ∉ Q := by
      simpa [List.getLast_cons (List.cons_ne_nil b t)] using hQ
    rcases hstep with hleft | hright
    · exact hstep_run P' p₀ hP' rfl (fun _ => rfl) hp₀P hleft hch_tail hQ'
    · obtain ⟨hP_rev, hcard_rev, hend_rev, _⟩ := reverse_one_path hP' hp₀P
      have hnd₀ := (hP'.1 p₀ hp₀P).2.1
      have hleft_rev : IsLeftStep u a b p₀.reverse := (isLeftStep_reverse_iff hnd₀).mpr hright
      have hch_rev : (b :: t).IsChain (DirAdj (insert p₀.reverse (P'.erase p₀)) u) :=
        hch_tail.imp (fun _ _ h => dirAdj_reverse_one_path hP' hp₀P h)
      have hQ_rev : ∃ Q ∈ insert p₀.reverse (P'.erase p₀),
          isEndpoint Q ((b :: t).getLast (List.cons_ne_nil b t)) ∧ u ∉ Q := by
        rcases hQ' with ⟨Q, hQP, hQend, huQ⟩
        have hQne : Q ≠ p₀ := fun h => huQ (h ▸ hright.1)
        exact ⟨Q, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hQne, hQP⟩), hQend, huQ⟩
      exact hstep_run _ p₀.reverse hP_rev hcard_rev hend_rev (Finset.mem_insert_self _ _)
        hleft_rev hch_rev hQ_rev

open Classical in
/-- Fan's Lemma (`lemma:fan2`): if `G' = G - s(u, v)` has a path decomposition `P'` with fewer
passing neighbors of `u` than paths ending at `v`, then `s(u, v)` can be added towards `u`
preserving `P'.card`, increasing `endMult` at `u` by 1, decreasing it at `v` by 1, and leaving
all other vertices' `endMult` unchanged. -/
lemma fan2 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v)
    {P' : Finset (List V)}
    (hP' : IsPathDecomp (G.deleteEdges {s(u, v)}) P')
    (hcond : ((G.deleteEdges {s(u, v)}).neighborFinset u |>.filter (fun w => endMult P' w = 0)).card <
      endMult P' v) :
    ∃ P : Finset (List V), IsPathDecomp G P ∧ P.card = P'.card ∧
      endMult P u = endMult P' u + 1 ∧
      endMult P v = endMult P' v - 1 ∧
      ∀ w, w ≠ u → w ≠ v → endMult P w = endMult P' w := by
  set G' := G.deleteEdges {s(u, v)}
  set R : Finset V := Finset.univ.filter (fun x => Relation.ReflTransGen (DirAdj P' u) v x)
  have hvR : v ∈ R := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  have hdir_G' : ∀ a b, DirAdj P' u a b → b ∈ G'.neighborFinset u := by
    intro a b ⟨p, hpP, hstep⟩
    have he := isStep_edge ⟨hpP, hstep⟩
    have hedge : s(u, b) ∈ G'.edgeSet := listEdges_subset_of_isChain (hP'.1 p hpP).2.2 _ he
    rw [mem_neighborFinset]
    exact hedge
  have hR_adj : ∀ x ∈ R, G.Adj u x := by
    intro x hx
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    induction hx with
    | refl => exact huv
    | tail _ hstep =>
      have hnb := hdir_G' _ _ hstep
      rw [mem_neighborFinset] at hnb
      exact (deleteEdges_le _) hnb
  have hR_erase_G' : ∀ x ∈ R.erase v, x ∈ G'.neighborFinset u := by
    intro x hx
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx
    have hxG : G.Adj u x := hR_adj x (Finset.mem_of_mem_erase hx)
    rw [mem_neighborFinset, deleteEdges_adj]
    refine ⟨hxG, ?_⟩
    intro h
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hxv rfl
    · exact huv.ne rfl
  -- Existence of a reachable vertex x with an incident path Q avoiding u
  have hex : ∃ x ∈ R, ∃ Q ∈ P', isEndpoint Q x ∧ u ∉ Q := by
    by_contra hall
    push Not at hall
    set S : Finset (V × List V) := (R ×ˢ P').filter (fun xp => isEndpoint xp.2 xp.1)
    have hS_card : S.card = ∑ x ∈ R, endMult P' x := by
      simp only [S, endMult, Finset.card_filter, Finset.sum_product]
    have hstep_ex : ∀ xp ∈ S, ∃ y, IsStep P' u xp.1 y xp.2 := by
      intro xp hxp
      simp only [S, Finset.mem_filter, Finset.mem_product] at hxp
      rcases hxp with ⟨⟨hxR, hpP⟩, hend⟩
      have hxu : xp.1 ≠ u := (hR_adj xp.1 hxR).ne.symm
      exact isStep_of_isEndpoint hpP (hall xp.1 hxR xp.2 hpP hend) hxu hend
    let φ : V × List V → V := fun xp =>
      if h : xp ∈ S then Classical.choose (hstep_ex xp h) else v
    have hφ_step : ∀ xp ∈ S, IsStep P' u xp.1 (φ xp) xp.2 := by
      intro xp hxp
      simp only [φ, dif_pos hxp]
      exact Classical.choose_spec (hstep_ex xp hxp)
    have hφ_maps : Set.MapsTo φ (S : Set (V × List V)) (R.erase v : Set V) := by
      intro xp hxp
      have hxp' : xp ∈ S := Finset.mem_coe.mp hxp
      have hst := hφ_step xp hxp'
      have hxR : xp.1 ∈ R := (Finset.mem_product.mp (Finset.mem_filter.mp hxp').1).1
      have hG' : φ xp ∈ G'.neighborFinset u := hdir_G' xp.1 (φ xp) ⟨xp.2, hst⟩
      have hne_v : φ xp ≠ v := by
        intro heq
        rw [heq, mem_neighborFinset, deleteEdges_adj] at hG'
        exact hG'.2 (Set.mem_singleton _)
      have hreach : Relation.ReflTransGen (DirAdj P' u) v (φ xp) := by
        have h1 : Relation.ReflTransGen (DirAdj P' u) v xp.1 :=
          (Finset.mem_filter.mp hxR).2
        exact h1.tail ⟨xp.2, hst⟩
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne_v, by simp [R, hreach]⟩)
    have hφ_inj : Set.InjOn φ (S : Set (V × List V)) := by
      intro xp₁ hxp₁ xp₂ hxp₂ heq
      have hst₁ := hφ_step xp₁ (Finset.mem_coe.mp hxp₁)
      have hst₂ := hφ_step xp₂ (Finset.mem_coe.mp hxp₂)
      rw [heq] at hst₁
      obtain ⟨hp, hx⟩ := isStep_unique hP' hst₁ hst₂
      exact Prod.ext hx hp
    have hcard_le : S.card ≤ (R.erase v).card := Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
    have hsplit_R : (R.erase v).card =
        ((R.erase v).filter (fun w => endMult P' w = 0)).card +
        ((R.erase v).filter (fun w => ¬ endMult P' w = 0)).card :=
      (Finset.card_filter_add_card_filter_not (fun w => endMult P' w = 0)).symm
    have hzero_le : ((R.erase v).filter (fun w => endMult P' w = 0)).card ≤
        (G'.neighborFinset u |>.filter (fun w => endMult P' w = 0)).card := by
      refine Finset.card_le_card fun w hw => ?_
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hR_erase_G' w hw.1, hw.2⟩
    have hpos_le : ((R.erase v).filter (fun w => ¬ endMult P' w = 0)).card ≤
        ∑ w ∈ R.erase v, endMult P' w := by
      calc ((R.erase v).filter (fun w => ¬ endMult P' w = 0)).card
          = ∑ _w ∈ (R.erase v).filter (fun w => ¬ endMult P' w = 0), 1 := by simp
        _ ≤ ∑ w ∈ (R.erase v).filter (fun w => ¬ endMult P' w = 0), endMult P' w := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hne0 : endMult P' w ≠ 0 := (Finset.mem_filter.mp hw).2
            omega
        _ ≤ ∑ w ∈ R.erase v, endMult P' w :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hsum_R : ∑ w ∈ R, endMult P' w = endMult P' v + ∑ w ∈ R.erase v, endMult P' w :=
      (Finset.add_sum_erase R (fun w => endMult P' w) hvR).symm
    have hcond' : (G'.neighborFinset u |>.filter (fun w => endMult P' w = 0)).card <
        endMult P' v := hcond
    omega
  rcases hex with ⟨x, hxR, Q, hQP, hQend, huQ⟩
  have hreach : Relation.ReflTransGen (DirAdj P' u) v x := (Finset.mem_filter.mp hxR).2
  obtain ⟨c, hc, hchd, hclt, hcnd, hcch⟩ := exists_nodup_chain_of_reflTransGen hreach
  have hc_adj : ∀ y ∈ c, G.Adj u y := by
    intro y hy
    have hreach_y : Relation.ReflTransGen (DirAdj P' u) v y := by
      rw [← hchd]
      exact reflTransGen_of_mem_chain hc hcch y hy
    exact hR_adj y (by simp [R, hreach_y])
  exact fan2_chain c hc v hchd hcnd hc_adj P' hP' hcch ⟨Q, hQP, hclt.symm ▸ hQend, huQ⟩

end FanLemma

section StrongPathDecomp

open Classical in
private lemma edgeFinset_card_deleteEdges_singleton {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (hG' : G' = G.deleteEdges {s(u, v)}) :
    G'.edgeFinset.card + 1 = G.edgeFinset.card := by
  have heq : G'.edgeFinset = G.edgeFinset.erase s(u, v) := by
    ext e
    simp only [mem_edgeFinset, hG', edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
      Finset.mem_erase, and_comm]
  rw [heq]
  have hmem : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr huv
  have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨_, hmem⟩
  rw [Finset.card_erase_of_mem hmem]
  omega

open Classical in
private lemma degree_deleteEdges_singleton_left {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (hG' : G' = G.deleteEdges {s(u, v)}) :
    G'.degree u + 1 = G.degree u := by
  simp only [SimpleGraph.degree]
  have heq : G'.neighborFinset u = (G.neighborFinset u).erase v := by
    ext w
    simp only [mem_neighborFinset, hG', deleteEdges_adj, Set.mem_singleton_iff, Finset.mem_erase]
    constructor
    · rintro ⟨hadj, hne⟩
      refine ⟨fun h => hne (by rw [h]), hadj⟩
    · rintro ⟨hwv, hadj⟩
      refine ⟨hadj, fun h => ?_⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hwv h2
      · exact huv.ne h1
  rw [heq]
  have hmem : v ∈ G.neighborFinset u := by rw [mem_neighborFinset]; exact huv
  have hpos : 0 < (G.neighborFinset u).card := Finset.card_pos.mpr ⟨_, hmem⟩
  rw [Finset.card_erase_of_mem hmem]
  omega

open Classical in
private lemma degree_deleteEdges_singleton_right {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (hG' : G' = G.deleteEdges {s(u, v)}) :
    G'.degree v + 1 = G.degree v :=
  degree_deleteEdges_singleton_left huv.symm (by rw [hG', Sym2.eq_swap])

open Classical in
private lemma degree_deleteEdges_singleton_other {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v)
    (hG' : G' = G.deleteEdges {s(u, v)}) :
    G'.degree w = G.degree w := by
  simp only [SimpleGraph.degree]
  congr 1
  ext x
  simp only [mem_neighborFinset, hG', deleteEdges_adj, Set.mem_singleton_iff]
  constructor
  · exact fun h => h.1
  · intro hadj
    refine ⟨hadj, fun h => ?_⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hwu h1
    · exact hwv h1

open Classical in
private lemma degree_pos_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) : 0 < G.degree u := by
  rw [SimpleGraph.degree]
  exact Finset.card_pos.mpr ⟨v, by rw [mem_neighborFinset]; exact huv⟩

open Classical in
private lemma fan2_of_no_passing {V : Type*} [Fintype V] [DecidableEq V] {G G' : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) (hG' : G' = G.deleteEdges {s(u, v)})
    {P' : Finset (List V)} (hP' : IsPathDecomp G' P')
    (hv_pos : 0 < endMult P' v)
    (hno : ∀ w, G'.Adj u w → endMult P' w ≠ 0) :
    ∃ P : Finset (List V), IsPathDecomp G P ∧ P.card = P'.card ∧
      endMult P u = endMult P' u + 1 ∧
      endMult P v = endMult P' v - 1 ∧
      ∀ w, w ≠ u → w ≠ v → endMult P w = endMult P' w := by
  subst hG'
  apply fan2 huv hP'
  have hempty : ((G.deleteEdges {s(u, v)}).neighborFinset u |>.filter
      (fun w => endMult P' w = 0)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w hw
    rw [mem_neighborFinset] at hw
    exact hno w hw
  rw [hempty, Finset.card_empty]
  exact hv_pos

open Classical in
/-- Strong Path Decomposition Theorem (Fan):
1. For any even-degree vertex `z`, `G` admits a simple path decomposition with `endMult P z = 0`,
   `endMult P v = 1` for odd-degree `v`, `endMult P v = 2` for non-isolated even-degree `v ≠ z`,
   and `endMult P v = 0` for isolated `v`.
2. If every non-isolated vertex has odd degree, `G` admits a simple path decomposition with
   `endMult P v = 1` for non-isolated `v` and `0` for isolated `v`. -/
theorem strong_path_decomp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (∀ z : V, Even (G.degree z) →
      ∃ P : Finset (List V), IsPathDecomp G P ∧
        endMult P z = 0 ∧
        (∀ v, Odd (G.degree v) → endMult P v = 1) ∧
        (∀ v, v ≠ z → Even (G.degree v) → 0 < G.degree v → endMult P v = 2) ∧
        (∀ v, G.degree v = 0 → endMult P v = 0)) ∧
    ((∀ v : V, G.degree v = 0 ∨ Odd (G.degree v)) →
      ∃ P : Finset (List V), IsPathDecomp G P ∧
        ∀ v, endMult P v = if G.degree v = 0 then 0 else 1) := by
  suffices h : ∀ (m : ℕ) (G : SimpleGraph V), G.edgeFinset.card = m →
      (∀ z : V, Even (G.degree z) →
        ∃ P : Finset (List V), IsPathDecomp G P ∧
          endMult P z = 0 ∧
          (∀ v, Odd (G.degree v) → endMult P v = 1) ∧
          (∀ v, v ≠ z → Even (G.degree v) → 0 < G.degree v → endMult P v = 2) ∧
          (∀ v, G.degree v = 0 → endMult P v = 0)) ∧
      ((∀ v : V, G.degree v = 0 ∨ Odd (G.degree v)) →
        ∃ P : Finset (List V), IsPathDecomp G P ∧
          ∀ v, endMult P v = if G.degree v = 0 then 0 else 1) by
    exact h G.edgeFinset.card G rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G hGm
    -- First prove Part (2) for G (using only IH on strictly smaller edge counts)
    have hpart2 : (∀ v : V, G.degree v = 0 ∨ Odd (G.degree v)) →
        ∃ P : Finset (List V), IsPathDecomp G P ∧
          ∀ v, endMult P v = if G.degree v = 0 then 0 else 1 := by
      intro hall_odd
      by_cases hempty : G.edgeFinset = ∅
      · refine ⟨∅, ⟨by simp, by simp, ?_⟩, ?_⟩
        · ext e
          have hne : e ∉ G.edgeSet := by
            intro he; have : e ∈ G.edgeFinset := mem_edgeFinset.mpr he
            rw [hempty] at this; exact Finset.notMem_empty e this
          simp [hne]
        · intro v
          have hdeg0 : G.degree v = 0 := by
            rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw
            rw [mem_neighborFinset] at hw
            have : s(v, w) ∈ G.edgeFinset := mem_edgeFinset.mpr hw
            rw [hempty] at this; exact Finset.notMem_empty _ this
          simp [hdeg0, endMult]
      · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := mem_edgeFinset.mp he
          have huv_ne : u ≠ v := huv.ne
          obtain ⟨G', hG'_eq⟩ : ∃ G' : SimpleGraph V, G' = G.deleteEdges {s(u, v)} := ⟨_, rfl⟩
          have hm' : G'.edgeFinset.card < m := by
            have := edgeFinset_card_deleteEdges_singleton huv hG'_eq; omega
          have hdu : G'.degree u + 1 = G.degree u := degree_deleteEdges_singleton_left huv hG'_eq
          have hdv : G'.degree v + 1 = G.degree v := degree_deleteEdges_singleton_right huv hG'_eq
          have hdu_pos : 0 < G.degree u := degree_pos_of_adj huv
          have hdv_pos : 0 < G.degree v := degree_pos_of_adj huv.symm
          have hdu_odd : Odd (G.degree u) := (hall_odd u).resolve_left (by omega)
          have hdv_odd : Odd (G.degree v) := (hall_odd v).resolve_left (by omega)
          have hdu'_even : Even (G'.degree u) := by
            rw [Nat.even_iff]; rw [Nat.odd_iff] at hdu_odd; omega
          have hdv'_even : Even (G'.degree v) := by
            rw [Nat.even_iff]; rw [Nat.odd_iff] at hdv_odd; omega
          obtain ⟨P', hP', hu0, hodd', heven', hzero'⟩ :=
            (ih G'.edgeFinset.card hm' G' rfl).1 u hdu'_even
          by_cases hdv0 : G'.degree v = 0
          · obtain ⟨P, hP, _, hPu, hPv, hPoth⟩ := addEdge_pathDecomp huv (hG'_eq ▸ hP')
            refine ⟨P, hP, fun w => ?_⟩
            by_cases hwu : w = u
            · subst hwu; simp [hPu, hu0, Nat.ne_of_gt hdu_pos]
            · by_cases hwv : w = v
              · subst hwv; simp [hPv, hzero' w hdv0, Nat.ne_of_gt hdv_pos]
              · have hdw : G'.degree w = G.degree w :=
                  degree_deleteEdges_singleton_other hwu hwv hG'_eq
                rw [hPoth w hwu hwv]
                rcases hall_odd w with h0 | hoddw
                · rw [if_pos h0]; exact hzero' w (hdw.trans h0)
                · have hpos : G.degree w ≠ 0 := by rw [Nat.odd_iff] at hoddw; omega
                  rw [if_neg hpos]; exact hodd' w (hdw.symm ▸ hoddw)
          · have hdv'_pos : 0 < G'.degree v := Nat.pos_of_ne_zero hdv0
            have hPv' : endMult P' v = 2 := heven' v huv_ne.symm hdv'_even hdv'_pos
            have hno_pass : ∀ w, G'.Adj u w → endMult P' w ≠ 0 := by
              intro w hw
              have hwu : w ≠ u := hw.ne.symm
              have hdw'_pos : 0 < G'.degree w := degree_pos_of_adj hw.symm
              by_cases hwv : w = v
              · subst hwv; omega
              · have hdw : G'.degree w = G.degree w :=
                  degree_deleteEdges_singleton_other hwu hwv hG'_eq
                have hoddw : Odd (G'.degree w) := by
                  rcases hall_odd w with h0 | hoddw
                  · omega
                  · exact hdw.symm ▸ hoddw
                have := hodd' w hoddw
                omega
            obtain ⟨P, hP, _, hPu, hPv, hPoth⟩ :=
              fan2_of_no_passing huv hG'_eq hP' (by omega) hno_pass
            refine ⟨P, hP, fun w => ?_⟩
            by_cases hwu : w = u
            · subst hwu; simp [hPu, hu0, Nat.ne_of_gt hdu_pos]
            · by_cases hwv : w = v
              · subst hwv; simp [hPv, hPv', Nat.ne_of_gt hdv_pos]
              · have hdw : G'.degree w = G.degree w :=
                  degree_deleteEdges_singleton_other hwu hwv hG'_eq
                rw [hPoth w hwu hwv]
                rcases hall_odd w with h0 | hoddw
                · rw [if_pos h0]; exact hzero' w (hdw.trans h0)
                · have hpos : G.degree w ≠ 0 := by rw [Nat.odd_iff] at hoddw; omega
                  rw [if_neg hpos]; exact hodd' w (hdw.symm ▸ hoddw)
    refine ⟨?_, hpart2⟩
    -- Now prove Part (1) for G
    intro z hzeven
    by_cases hz0 : G.degree z = 0
    · -- Case 1: G.degree z = 0
      by_cases hall_odd : ∀ v : V, G.degree v = 0 ∨ Odd (G.degree v)
      · obtain ⟨P, hP, hP_em⟩ := hpart2 hall_odd
        refine ⟨P, hP, by simp [hP_em z, hz0], ?_, ?_, ?_⟩
        · intro v hv
          have hpos : G.degree v ≠ 0 := by rw [Nat.odd_iff] at hv; omega
          simp [hP_em v, hpos]
        · intro v _ hveven hvpos
          exfalso
          rcases hall_odd v with h0 | hvodd
          · omega
          · rw [Nat.even_iff] at hveven; rw [Nat.odd_iff] at hvodd; omega
        · intro v hv0; simp [hP_em v, hv0]
      · push Not at hall_odd
        rcases hall_odd with ⟨y, hy0, hynotodd⟩
        have hypos : 0 < G.degree y := Nat.pos_of_ne_zero hy0
        have hyeven : Even (G.degree y) := by
          rw [Nat.even_iff]; rw [Nat.odd_iff] at hynotodd; omega
        have hyz : y ≠ z := fun h => by rw [h] at hy0; exact hy0 hz0
        have hnb_y : (G.neighborFinset y).Nonempty := Finset.card_pos.mp hypos
        obtain ⟨x, hx_nb⟩ := hnb_y
        rw [mem_neighborFinset] at hx_nb
        have hxy : G.Adj x y := hx_nb.symm
        have hxz : x ≠ z := fun h => by
          have : 0 < G.degree x := degree_pos_of_adj hxy
          rw [h] at this; omega
        obtain ⟨G', hG'_eq⟩ : ∃ G' : SimpleGraph V, G' = G.deleteEdges {s(x, y)} := ⟨_, rfl⟩
        have hm' : G'.edgeFinset.card < m := by
          have := edgeFinset_card_deleteEdges_singleton hxy hG'_eq; omega
        have hdx : G'.degree x + 1 = G.degree x := degree_deleteEdges_singleton_left hxy hG'_eq
        have hdy : G'.degree y + 1 = G.degree y := degree_deleteEdges_singleton_right hxy hG'_eq
        have hdz : G'.degree z = G.degree z :=
          degree_deleteEdges_singleton_other hxz.symm hyz.symm hG'_eq
        have hdy'_odd : Odd (G'.degree y) := by
          rw [Nat.odd_iff]; rw [Nat.even_iff] at hyeven; omega
        by_cases hdx'_even : Even (G'.degree x)
        · -- Subcase 1b(i): G'.degree x is even (so G.degree x is odd)
          obtain ⟨P', hP', hx0', hodd', heven', hzero'⟩ :=
            (ih G'.edgeFinset.card hm' G' rfl).1 x hdx'_even
          obtain ⟨P, hP, _, hPx, hPy, hPoth⟩ := addEdge_pathDecomp hxy (hG'_eq ▸ hP')
          have hPy' : endMult P' y = 1 := hodd' y hdy'_odd
          have hPz' : endMult P' z = 0 := hzero' z (hdz.trans hz0)
          refine ⟨P, hP, ?_, ?_, ?_, ?_⟩
          · rw [hPoth z hxz.symm hyz.symm]; exact hPz'
          · intro v hvodd
            by_cases hvx : v = x
            · subst hvx; omega
            · by_cases hvy : v = y
              · subst hvy; rw [Nat.even_iff] at hyeven; rw [Nat.odd_iff] at hvodd; omega
              · rw [hPoth v hvx hvy]
                have hdv : G'.degree v = G.degree v :=
                  degree_deleteEdges_singleton_other hvx hvy hG'_eq
                exact hodd' v (hdv.symm ▸ hvodd)
          · intro v _ hveven hvpos
            by_cases hvx : v = x
            · subst hvx; rw [Nat.even_iff] at hveven hdx'_even; omega
            · by_cases hvy : v = y
              · subst hvy; omega
              · rw [hPoth v hvx hvy]
                have hdv : G'.degree v = G.degree v :=
                  degree_deleteEdges_singleton_other hvx hvy hG'_eq
                exact heven' v hvx (hdv.symm ▸ hveven) (hdv.symm ▸ hvpos)
          · intro v hv0
            have hvx : v ≠ x := fun h => by
              have := degree_pos_of_adj hxy; rw [← h] at this; omega
            have hvy : v ≠ y := fun h => by rw [h] at hv0; exact hy0 hv0
            rw [hPoth v hvx hvy]
            have hdv : G'.degree v = G.degree v :=
              degree_deleteEdges_singleton_other hvx hvy hG'_eq
            exact hzero' v (hdv.trans hv0)
        · -- Subcase 1b(ii): G'.degree x is odd (so G.degree x is even)
          have hdx'_odd : Odd (G'.degree x) := by
            rw [Nat.odd_iff]; rw [Nat.even_iff] at hdx'_even; omega
          have hdz'_even : Even (G'.degree z) := by rw [hdz, hz0]; exact ⟨0, rfl⟩
          obtain ⟨P', hP', hz0', hodd', heven', hzero'⟩ :=
            (ih G'.edgeFinset.card hm' G' rfl).1 z hdz'_even
          obtain ⟨P, hP, _, hPx, hPy, hPoth⟩ := addEdge_pathDecomp hxy (hG'_eq ▸ hP')
          have hPx' : endMult P' x = 1 := hodd' x hdx'_odd
          have hPy' : endMult P' y = 1 := hodd' y hdy'_odd
          refine ⟨P, hP, ?_, ?_, ?_, ?_⟩
          · rw [hPoth z hxz.symm hyz.symm]; exact hz0'
          · intro v hvodd
            by_cases hvx : v = x
            · subst hvx; rw [Nat.odd_iff] at hvodd hdx'_odd; omega
            · by_cases hvy : v = y
              · subst hvy; rw [Nat.even_iff] at hyeven; rw [Nat.odd_iff] at hvodd; omega
              · rw [hPoth v hvx hvy]
                have hdv : G'.degree v = G.degree v :=
                  degree_deleteEdges_singleton_other hvx hvy hG'_eq
                exact hodd' v (hdv.symm ▸ hvodd)
          · intro v hvz hveven hvpos
            by_cases hvx : v = x
            · subst hvx; omega
            · by_cases hvy : v = y
              · subst hvy; omega
              · rw [hPoth v hvx hvy]
                have hdv : G'.degree v = G.degree v :=
                  degree_deleteEdges_singleton_other hvx hvy hG'_eq
                exact heven' v hvz (hdv.symm ▸ hveven) (hdv.symm ▸ hvpos)
          · intro v hv0
            have hvx : v ≠ x := fun h => by
              have := degree_pos_of_adj hxy; rw [← h] at this; omega
            have hvy : v ≠ y := fun h => by rw [h] at hv0; exact hy0 hv0
            rw [hPoth v hvx hvy]
            have hdv : G'.degree v = G.degree v :=
              degree_deleteEdges_singleton_other hvx hvy hG'_eq
            exact hzero' v (hdv.trans hv0)
    · -- Case 2: 0 < G.degree z (and Even (G.degree z), so 2 ≤ G.degree z)
      have hz_ge2 : 2 ≤ G.degree z := by rw [Nat.even_iff] at hzeven; omega
      by_cases hodd_nb : ∃ v, G.Adj z v ∧ Odd (G.degree v)
      · -- Subcase 2a: z has an odd-degree neighbor v
        rcases hodd_nb with ⟨v, hzv, hvodd⟩
        have hvz : G.Adj v z := hzv.symm
        obtain ⟨G', hG'_eq⟩ : ∃ G' : SimpleGraph V, G' = G.deleteEdges {s(v, z)} := ⟨_, rfl⟩
        have hm' : G'.edgeFinset.card < m := by
          have := edgeFinset_card_deleteEdges_singleton hvz hG'_eq; omega
        have hdv : G'.degree v + 1 = G.degree v := degree_deleteEdges_singleton_left hvz hG'_eq
        have hdz : G'.degree z + 1 = G.degree z := degree_deleteEdges_singleton_right hvz hG'_eq
        have hdv'_even : Even (G'.degree v) := by
          rw [Nat.even_iff]; rw [Nat.odd_iff] at hvodd; omega
        have hdz'_odd : Odd (G'.degree z) := by
          rw [Nat.odd_iff]; rw [Nat.even_iff] at hzeven; omega
        obtain ⟨P', hP', hv0', hodd', heven', hzero'⟩ :=
          (ih G'.edgeFinset.card hm' G' rfl).1 v hdv'_even
        have hPz' : endMult P' z = 1 := hodd' z hdz'_odd
        have hno_pass : ∀ w, G'.Adj v w → endMult P' w ≠ 0 := by
          intro w hw
          have hwv : w ≠ v := hw.ne.symm
          have hdw'_pos : 0 < G'.degree w := degree_pos_of_adj hw.symm
          rcases Nat.even_or_odd (G'.degree w) with hwev | hwod
          · have := heven' w hwv hwev hdw'_pos; omega
          · have := hodd' w hwod; omega
        obtain ⟨P, hP, _, hPv, hPz, hPoth⟩ :=
          fan2_of_no_passing hvz hG'_eq hP' (by omega) hno_pass
        refine ⟨P, hP, by omega, ?_, ?_, ?_⟩
        · intro w hwodd
          by_cases hwv : w = v
          · subst hwv; omega
          · by_cases hwz : w = z
            · subst hwz; rw [Nat.even_iff] at hzeven; rw [Nat.odd_iff] at hwodd; omega
            · rw [hPoth w hwv hwz]
              have hdw : G'.degree w = G.degree w :=
                degree_deleteEdges_singleton_other hwv hwz hG'_eq
              exact hodd' w (hdw.symm ▸ hwodd)
        · intro w hwz hweven hwpos
          by_cases hwv : w = v
          · subst hwv; rw [Nat.even_iff] at hweven; rw [Nat.odd_iff] at hvodd; omega
          · rw [hPoth w hwv hwz]
            have hdw : G'.degree w = G.degree w :=
              degree_deleteEdges_singleton_other hwv hwz hG'_eq
            exact heven' w hwv (hdw.symm ▸ hweven) (hdw.symm ▸ hwpos)
        · intro w hw0
          have hwv : w ≠ v := fun h => by
            have := degree_pos_of_adj hvz; rw [← h] at this; omega
          have hwz : w ≠ z := fun h => by rw [h] at hw0; omega
          rw [hPoth w hwv hwz]
          have hdw : G'.degree w = G.degree w :=
            degree_deleteEdges_singleton_other hwv hwz hG'_eq
          exact hzero' w (hdw.trans hw0)
      · -- Subcase 2b: every neighbor of z has even degree
        push Not at hodd_nb
        have hall_nb_even : ∀ v, G.Adj z v → Even (G.degree v) := by
          intro v hzv
          have hnotodd := hodd_nb v hzv
          rw [Nat.even_iff]; rw [Nat.odd_iff] at hnotodd; omega
        have hcard_nb : 1 < (G.neighborFinset z).card := by
          rw [← SimpleGraph.degree]; omega
        obtain ⟨v₁, hv₁_nb, v₂, hv₂_nb, hv₁₂⟩ := Finset.one_lt_card.mp hcard_nb
        rw [mem_neighborFinset] at hv₁_nb hv₂_nb
        have hv₁_ne : v₁ ≠ z := hv₁_nb.ne.symm
        have hv₂_ne : v₂ ≠ z := hv₂_nb.ne.symm
        have hv₁_even : Even (G.degree v₁) := hall_nb_even v₁ hv₁_nb
        have hv₂_even : Even (G.degree v₂) := hall_nb_even v₂ hv₂_nb
        obtain ⟨G₁, hG₁_eq⟩ : ∃ G₁ : SimpleGraph V, G₁ = G.deleteEdges {s(v₂, z)} := ⟨_, rfl⟩
        have hG₁_zv₁ : G₁.Adj z v₁ := by
          rw [hG₁_eq, deleteEdges_adj]
          refine ⟨hv₁_nb, ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact hv₂_ne h1.symm
          · exact hv₁₂ h2
        obtain ⟨G'', hG''_eq⟩ : ∃ G'' : SimpleGraph V, G'' = G₁.deleteEdges {s(z, v₁)} := ⟨_, rfl⟩
        have hm₁ : G₁.edgeFinset.card + 1 = G.edgeFinset.card :=
          edgeFinset_card_deleteEdges_singleton hv₂_nb.symm hG₁_eq
        have hm'' : G''.edgeFinset.card < m := by
          have := edgeFinset_card_deleteEdges_singleton hG₁_zv₁ hG''_eq; omega
        have hG₁_dz : G₁.degree z + 1 = G.degree z :=
          degree_deleteEdges_singleton_right hv₂_nb.symm hG₁_eq
        have hG₁_dv₂ : G₁.degree v₂ + 1 = G.degree v₂ :=
          degree_deleteEdges_singleton_left hv₂_nb.symm hG₁_eq
        have hG₁_dv₁ : G₁.degree v₁ = G.degree v₁ :=
          degree_deleteEdges_singleton_other hv₁₂ hv₁_ne hG₁_eq
        have hG''_dz : G''.degree z + 1 = G₁.degree z :=
          degree_deleteEdges_singleton_left hG₁_zv₁ hG''_eq
        have hG''_dv₁ : G''.degree v₁ + 1 = G₁.degree v₁ :=
          degree_deleteEdges_singleton_right hG₁_zv₁ hG''_eq
        have hG''_dv₂ : G''.degree v₂ = G₁.degree v₂ :=
          degree_deleteEdges_singleton_other hv₂_ne hv₁₂.symm hG''_eq
        have hdz''_even : Even (G''.degree z) := by
          rw [Nat.even_iff]; rw [Nat.even_iff] at hzeven; omega
        have hdv₁''_odd : Odd (G''.degree v₁) := by
          have := degree_pos_of_adj hv₁_nb.symm
          rw [Nat.odd_iff]; rw [Nat.even_iff] at hv₁_even; omega
        have hdv₂''_odd : Odd (G''.degree v₂) := by
          have := degree_pos_of_adj hv₂_nb.symm
          rw [Nat.odd_iff]; rw [Nat.even_iff] at hv₂_even; omega
        obtain ⟨P'', hP'', hz0'', hodd'', heven'', hzero''⟩ :=
          (ih G''.edgeFinset.card hm'' G'' rfl).1 z hdz''_even
        have hv₁_em'' : endMult P'' v₁ = 1 := hodd'' v₁ hdv₁''_odd
        have hv₂_em'' : endMult P'' v₂ = 1 := hodd'' v₂ hdv₂''_odd
        -- Step 1: add edge s(z, v₁) to P'' to get P₁ of G₁
        obtain ⟨P₁, hP₁, _, hP₁z, hP₁v₁, hP₁oth⟩ := addEdge_pathDecomp hG₁_zv₁ (hG''_eq ▸ hP'')
        have hP₁z_eq : endMult P₁ z = 1 := by omega
        have hP₁v₁_eq : endMult P₁ v₁ = 2 := by omega
        have hP₁v₂_eq : endMult P₁ v₂ = 1 := by rw [hP₁oth v₂ hv₂_ne hv₁₂.symm]; exact hv₂_em''
        -- Step 2: apply fan2 with edge s(v₂, z) towards v₂
        have hno_pass : ∀ w, G₁.Adj v₂ w → endMult P₁ w ≠ 0 := by
          intro w hw
          have hdw₁_pos : 0 < G₁.degree w := degree_pos_of_adj hw.symm
          by_cases hwz : w = z
          · subst hwz; omega
          · by_cases hwv₁ : w = v₁
            · subst hwv₁; omega
            · have hdw'' : G''.degree w = G₁.degree w :=
                degree_deleteEdges_singleton_other hwz hwv₁ hG''_eq
              rw [hP₁oth w hwz hwv₁]
              rcases Nat.even_or_odd (G''.degree w) with hwev | hwod
              · have := heven'' w hwz hwev (hdw''.symm ▸ hdw₁_pos); omega
              · have := hodd'' w hwod; omega
        obtain ⟨P, hP, _, hPv₂, hPz, hPoth⟩ :=
          fan2_of_no_passing hv₂_nb.symm hG₁_eq hP₁ (by omega) hno_pass
        refine ⟨P, hP, by omega, ?_, ?_, ?_⟩
        · intro w hwodd
          have hwz : w ≠ z := fun h => by
            subst h; rw [Nat.even_iff] at hzeven; rw [Nat.odd_iff] at hwodd; omega
          have hwv₁ : w ≠ v₁ := fun h => by
            subst h; rw [Nat.even_iff] at hv₁_even; rw [Nat.odd_iff] at hwodd; omega
          have hwv₂ : w ≠ v₂ := fun h => by
            subst h; rw [Nat.even_iff] at hv₂_even; rw [Nat.odd_iff] at hwodd; omega
          rw [hPoth w hwv₂ hwz, hP₁oth w hwz hwv₁]
          have hdw₁ : G₁.degree w = G.degree w :=
            degree_deleteEdges_singleton_other hwv₂ hwz hG₁_eq
          have hdw'' : G''.degree w = G₁.degree w :=
            degree_deleteEdges_singleton_other hwz hwv₁ hG''_eq
          exact hodd'' w ((hdw''.trans hdw₁).symm ▸ hwodd)
        · intro w hwz hweven hwpos
          by_cases hwv₂ : w = v₂
          · subst hwv₂; omega
          · by_cases hwv₁ : w = v₁
            · subst hwv₁; rw [hPoth w hv₁₂ hv₁_ne]; exact hP₁v₁_eq
            · rw [hPoth w hwv₂ hwz, hP₁oth w hwz hwv₁]
              have hdw₁ : G₁.degree w = G.degree w :=
                degree_deleteEdges_singleton_other hwv₂ hwz hG₁_eq
              have hdw'' : G''.degree w = G₁.degree w :=
                degree_deleteEdges_singleton_other hwz hwv₁ hG''_eq
              exact heven'' w hwz ((hdw''.trans hdw₁).symm ▸ hweven) ((hdw''.trans hdw₁).symm ▸ hwpos)
        · intro w hw0
          have hwz : w ≠ z := fun h => by rw [h] at hw0; omega
          have hwv₁ : w ≠ v₁ := fun h => by
            have := degree_pos_of_adj hv₁_nb.symm; rw [← h] at this; omega
          have hwv₂ : w ≠ v₂ := fun h => by
            have := degree_pos_of_adj hv₂_nb.symm; rw [← h] at this; omega
          rw [hPoth w hwv₂ hwz, hP₁oth w hwz hwv₁]
          have hdw₁ : G₁.degree w = G.degree w :=
            degree_deleteEdges_singleton_other hwv₂ hwz hG₁_eq
          have hdw'' : G''.degree w = G₁.degree w :=
            degree_deleteEdges_singleton_other hwz hwv₁ hG''_eq
          exact hzero'' w ((hdw''.trans hdw₁).trans hw0)

open Classical in
theorem strong_path_decomp_even {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (z : V) (hz : Even (G.degree z)) :
    ∃ P : Finset (List V), IsPathDecomp G P ∧
      endMult P z = 0 ∧
      (∀ v, Odd (G.degree v) → endMult P v = 1) ∧
      (∀ v, v ≠ z → Even (G.degree v) → 0 < G.degree v → endMult P v = 2) ∧
      (∀ v, G.degree v = 0 → endMult P v = 0) :=
  (strong_path_decomp G).1 z hz

open Classical in
theorem strong_path_decomp_odd {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hodd : ∀ v : V, G.degree v = 0 ∨ Odd (G.degree v)) :
    ∃ P : Finset (List V), IsPathDecomp G P ∧
      ∀ v, endMult P v = if G.degree v = 0 then 0 else 1 :=
  (strong_path_decomp G).2 hodd

/-- Any simple graph supported on `S` (all edges have both endpoints in `S`) admits a simple path
decomposition into at most `S.card` paths. -/
theorem exists_path_decomp_supported {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (hS : ∀ u v, G.Adj u v → u ∈ S ∧ v ∈ S) :
    ∃ P : Finset (List V), IsPathDecomp G P ∧ P.card ≤ S.card := by
  classical
  have hdeg0_out : ∀ v, v ∉ S → G.degree v = 0 := by
    intro v hv
    rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_neighborFinset] at hw
    exact hv (hS v w hw).1
  have hbound : ∃ P : Finset (List V), IsPathDecomp G P ∧
      (∀ v, endMult P v ≤ 2) ∧ (∀ v, G.degree v = 0 → endMult P v = 0) := by
    by_cases hex : ∃ z : V, Even (G.degree z)
    · rcases hex with ⟨z, hz⟩
      obtain ⟨P, hP, hz0, hodd, heven, hzero⟩ := strong_path_decomp_even G z hz
      refine ⟨P, hP, fun v => ?_, hzero⟩
      by_cases hv0 : G.degree v = 0
      · rw [hzero v hv0]; omega
      · rcases Nat.even_or_odd (G.degree v) with hvev | hvod
        · by_cases hvz : v = z
          · rw [hvz, hz0]; omega
          · rw [heven v hvz hvev (Nat.pos_of_ne_zero hv0)]
        · rw [hodd v hvod]; omega
    · push Not at hex
      have hall_odd : ∀ v : V, G.degree v = 0 ∨ Odd (G.degree v) := by
        intro v
        right
        have := hex v
        rw [Nat.odd_iff]; rw [Nat.even_iff] at this; omega
      obtain ⟨P, hP, hP_em⟩ := strong_path_decomp_odd G hall_odd
      refine ⟨P, hP, fun v => ?_, fun v hv0 => by simp [hP_em v, hv0]⟩
      rw [hP_em v]; split_ifs <;> omega
  rcases hbound with ⟨P, hP, hle2, hzero⟩
  refine ⟨P, hP, ?_⟩
  have hsum := sum_endMult_eq_twice_card hP
  have hsumS : ∑ v : V, endMult P v = ∑ v ∈ S, endMult P v := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun v _ hv => hzero v (hdeg0_out v hv)
  have hle : ∑ v ∈ S, endMult P v ≤ 2 * S.card := by
    calc ∑ v ∈ S, endMult P v
        ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum fun v _ => hle2 v
      _ = 2 * S.card := by simp [mul_comm]
  omega

/-- Every simple graph on `V` admits a simple path decomposition into at most `|V|` paths. -/
theorem exists_path_decomp_le_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ P : Finset (List V), IsPathDecomp G P ∧ P.card ≤ Fintype.card V := by
  simpa using exists_path_decomp_supported G Finset.univ (fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)

end StrongPathDecomp

section SparseEnds

/-- Neighbor of endpoint `v` along path `p`. -/
private def endNbr {V : Type*} [DecidableEq V] (v : V) (p : List V) : V :=
  match p with
  | a :: b :: _ =>
    if a = v then b
    else match p.reverse with
      | _ :: c :: _ => c
      | _ => v
  | _ => v

private lemma endNbr_edge {V : Type*} [DecidableEq V] {p : List V} {v : V}
    (hlen : 2 ≤ p.length) (hend : isEndpoint p v) :
    s(v, endNbr v p) ∈ listEdges p := by
  match p with
  | [] => simp at hlen
  | [_] => simp at hlen
  | a :: b :: t =>
    simp only [endNbr]
    split_ifs with hav
    · subst hav; simp
    · have hlt : (a :: b :: t).getLast? = some v := by
        rcases hend with hhd | hlt
        · simp only [List.head?_cons, Option.some.injEq] at hhd
          exact False.elim (hav hhd)
        · exact hlt
      have hrev_hd : (a :: b :: t).reverse.head? = some v := by
        rw [List.head?_reverse]; exact hlt
      have hrev_len : 2 ≤ (a :: b :: t).reverse.length := by simp
      match hrev : (a :: b :: t).reverse with
      | [] => rw [hrev] at hrev_len; simp at hrev_len
      | [_] => rw [hrev] at hrev_len; simp at hrev_len
      | x :: c :: t' =>
        rw [hrev] at hrev_hd
        simp only [List.head?_cons, Option.some.injEq] at hrev_hd
        subst hrev_hd
        have hmem_rev : s(x, c) ∈ listEdges (a :: b :: t).reverse := by
          rw [hrev]; simp
        rw [listEdges_reverse, List.mem_reverse] at hmem_rev
        exact hmem_rev

open Classical in
/-- Remove the first edge `s(v, w)` from a path `p = v :: w :: rest ∈ P`. -/
private lemma trim_head_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : Finset (List V)} (hP : IsPathDecomp G P)
    {v w : V} {rest : List V} (hp : v :: w :: rest ∈ P) :
    ∃ P₁ : Finset (List V), IsPathDecomp (G.deleteEdges {s(v, w)}) P₁ ∧
      P₁.card ≤ P.card ∧
      endMult P₁ v = endMult P v - 1 ∧
      endMult P₁ w ≤ endMult P w + 1 ∧
      ∀ x, x ≠ v → x ≠ w → endMult P₁ x = endMult P x := by
  set p := v :: w :: rest
  rcases hP.1 p hp with ⟨hlen, hnd, hch⟩
  have hvw_in : s(v, w) ∈ listEdges p := by simp [p]
  have hnot_other : ∀ q ∈ P.erase p, s(v, w) ∉ listEdges q := by
    intro q hq hmem
    exact Set.disjoint_left.mp (hP.2.1 (Finset.mem_of_mem_erase hq) hp (Finset.ne_of_mem_erase hq))
      hmem hvw_in
  cases rest with
  | nil =>
    -- p = [v, w]: simply erase p
    refine ⟨P.erase p, ⟨?_, ?_, ?_⟩, Finset.card_erase_le, ?_, ?_, ?_⟩
    · intro q hq
      rcases hP.1 q (Finset.mem_of_mem_erase hq) with ⟨hlq, hndq, hchq⟩
      refine ⟨hlq, hndq, ?_⟩
      rw [isChain_iff_listEdges_subset]
      intro e he
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨listEdges_subset_of_isChain hchq e he, fun h => hnot_other q hq (h ▸ he)⟩
    · intro q₁ hq₁ q₂ hq₂ hne
      exact hP.2.1 (Finset.mem_of_mem_erase hq₁) (Finset.mem_of_mem_erase hq₂) hne
    · ext e
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_erase, Set.mem_ofPred_eq,
        edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨q, ⟨hqne, hqP⟩, he⟩
        refine ⟨listEdges_subset_of_isChain (hP.1 q hqP).2.2 e he, ?_⟩
        intro h; subst h
        exact hnot_other q (Finset.mem_erase.mpr ⟨hqne, hqP⟩) he
      · rintro ⟨heG, hne_vw⟩
        rw [← hP.2.2, Set.mem_iUnion₂] at heG
        rcases heG with ⟨q, hqP, heq⟩
        have hqp : q ≠ p := by
          intro h; subst h
          simp only [p, listEdges_cons_cons, listEdges_singleton, List.mem_singleton] at heq
          exact hne_vw heq
        exact ⟨q, ⟨hqp, hqP⟩, heq⟩
    · have h1 := endMult_erase_of_mem hp v
      have hv_end : isEndpoint p v := Or.inl rfl
      simp only [hv_end, ↓reduceIte] at h1
      omega
    · have h1 := endMult_erase_of_mem hp w
      have hw_end : isEndpoint p w := Or.inr rfl
      simp only [hw_end, ↓reduceIte] at h1
      omega
    · intro x hxv hxw
      have h1 := endMult_erase_of_mem hp x
      have hx_not : ¬ isEndpoint p x := by
        rintro (h | h) <;> simp [p] at h
        · exact hxv h.symm
        · exact hxw h.symm
      simp only [hx_not, ↓reduceIte] at h1
      omega
  | cons a t =>
    -- p = v :: w :: a :: t: replace p by p' = w :: a :: t
    set p' := w :: a :: t
    set P₁ := insert p' (P.erase p)
    have hnd_cons := List.nodup_cons.mp hnd
    have hv_not_p' : v ∉ p' := hnd_cons.1
    have hnd' : p'.Nodup := hnd_cons.2
    have hlen' : 2 ≤ p'.length := by simp [p']
    have hnot_vw_p' : s(v, w) ∉ listEdges p' := fun h => hv_not_p' (listEdges_mem_verts h).1
    have hp'_notMem : p' ∉ P.erase p := by
      intro hmem
      have hdisj := hP.2.1 (Finset.mem_of_mem_erase hmem) hp (Finset.ne_of_mem_erase hmem)
      exact Set.disjoint_left.mp hdisj (show s(w, a) ∈ listEdges p' by simp [p'])
        (show s(w, a) ∈ listEdges p by simp [p])
    have hlist_p : listEdges p = s(v, w) :: listEdges p' := rfl
    have hch' : p'.IsChain (G.deleteEdges {s(v, w)}).Adj := by
      rw [isChain_iff_listEdges_subset]
      intro e he
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨listEdges_subset_of_isChain hch e (by rw [hlist_p]; exact List.mem_cons_of_mem _ he),
        fun h => hnot_vw_p' (h ▸ he)⟩
    have hdecomp : IsPathDecomp (G.deleteEdges {s(v, w)}) P₁ := by
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact ⟨hlen', hnd', hch'⟩
        · rcases hP.1 q (Finset.mem_of_mem_erase hq) with ⟨hlq, hndq, hchq⟩
          refine ⟨hlq, hndq, ?_⟩
          rw [isChain_iff_listEdges_subset]
          intro e he
          rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨listEdges_subset_of_isChain hchq e he, fun h => hnot_other q hq (h ▸ he)⟩
      · intro q₁ hq₁ q₂ hq₂ hne'
        rw [Finset.mem_coe, Finset.mem_insert] at hq₁ hq₂
        rcases hq₁ with rfl | hq₁ <;> rcases hq₂ with rfl | hq₂
        · exact False.elim (hne' rfl)
        · change Disjoint {e | e ∈ listEdges p'} {e | e ∈ listEdges q₂}
          rw [Set.disjoint_left]
          intro e he₁ he₂
          exact Set.disjoint_left.mp (hP.2.1 hp (Finset.mem_of_mem_erase hq₂)
            (Finset.ne_of_mem_erase hq₂).symm)
            (show e ∈ listEdges p by rw [hlist_p]; exact List.mem_cons_of_mem _ he₁) he₂
        · change Disjoint {e | e ∈ listEdges q₁} {e | e ∈ listEdges p'}
          rw [Set.disjoint_right]
          intro e he₂ he₁
          exact Set.disjoint_left.mp (hP.2.1 (Finset.mem_of_mem_erase hq₁) hp
            (Finset.ne_of_mem_erase hq₁)) he₁
            (show e ∈ listEdges p by rw [hlist_p]; exact List.mem_cons_of_mem _ he₂)
        · exact hP.2.1 (Finset.mem_of_mem_erase hq₁) (Finset.mem_of_mem_erase hq₂) hne'
      · ext e
        simp only [P₁, Set.mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_erase,
          Set.mem_ofPred_eq, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨q, rfl | ⟨hqne, hqP⟩, he⟩
          · have h := isChain_iff_listEdges_subset.mp hch' e he
            rw [edgeSet_deleteEdges] at h
            exact h
          · refine ⟨listEdges_subset_of_isChain (hP.1 q hqP).2.2 e he, ?_⟩
            intro h; subst h
            exact hnot_other q (Finset.mem_erase.mpr ⟨hqne, hqP⟩) he
        · rintro ⟨heG, hne_vw⟩
          rw [← hP.2.2, Set.mem_iUnion₂] at heG
          rcases heG with ⟨q, hqP, heq⟩
          by_cases hqp : q = p
          · subst hqp
            change e ∈ listEdges p at heq
            rw [hlist_p, List.mem_cons] at heq
            rcases heq with rfl | heq'
            · exact False.elim (hne_vw rfl)
            · exact ⟨p', Or.inl rfl, heq'⟩
          · exact ⟨q, Or.inr ⟨hqp, hqP⟩, heq⟩
    have hcard : P₁.card ≤ P.card := by
      rw [Finset.card_insert_of_notMem hp'_notMem, Finset.card_erase_of_mem hp]
      have hpos : 0 < P.card := Finset.card_pos.mpr ⟨p, hp⟩
      omega
    have hp_last_eq : p'.getLast? = p.getLast? := by
      simp [p, p', List.getLast?_cons]
    have hp'_last_ne_w : p'.getLast? ≠ some w := by
      intro h
      have hne' : p' ≠ [] := List.cons_ne_nil _ _
      have h1 : p'.getLast hne' = w := by
        rw [List.getLast?_eq_some_getLast hne', Option.some.injEq] at h; exact h
      exact head_ne_getLast_of_nodup hlen' hnd' h1.symm
    have hvw_ne : v ≠ w := fun h => hv_not_p' (h ▸ List.mem_cons_self)
    have hend_v : isEndpoint p v ∧ ¬ isEndpoint p' v :=
      ⟨Or.inl rfl, fun h => hv_not_p' (mem_of_isEndpoint h)⟩
    have hend_w : ¬ isEndpoint p w ∧ isEndpoint p' w := by
      refine ⟨?_, Or.inl rfl⟩
      rintro (h | h)
      · simp only [p, List.head?_cons, Option.some.injEq] at h
        exact hvw_ne h
      · rw [← hp_last_eq] at h
        exact hp'_last_ne_w h
    have hend_other : ∀ x, x ≠ v → x ≠ w → (isEndpoint p' x ↔ isEndpoint p x) := by
      intro x hxv hxw
      simp only [isEndpoint, hp_last_eq]
      have h1 : p'.head? = some w := rfl
      have h2 : p.head? = some v := rfl
      rw [h1, h2]
      simp only [Option.some.injEq]
      constructor
      · rintro (rfl | h)
        · exact False.elim (hxw rfl)
        · exact Or.inr h
      · rintro (rfl | h)
        · exact False.elim (hxv rfl)
        · exact Or.inr h
    refine ⟨P₁, hdecomp, hcard, ?_, ?_, ?_⟩
    · rw [endMult_insert_of_notMem hp'_notMem]
      have h1 := endMult_erase_of_mem hp v
      simp only [hend_v.1, hend_v.2, ↓reduceIte] at h1 ⊢
      omega
    · rw [endMult_insert_of_notMem hp'_notMem]
      have h1 := endMult_erase_of_mem hp w
      simp only [hend_w.1, hend_w.2, ↓reduceIte] at h1 ⊢
      omega
    · intro x hxv hxw
      rw [endMult_insert_of_notMem hp'_notMem]
      have h1 := endMult_erase_of_mem hp x
      simp only [hend_other x hxv hxw]
      omega

open Classical in
/-- Remove the end-edge incident to endpoint `v` of path `p ∈ P`. -/
private lemma trim_end_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : Finset (List V)} (hP : IsPathDecomp G P)
    {p : List V} (hp : p ∈ P) {v : V} (hend : isEndpoint p v) :
    let w := endNbr v p
    G.Adj v w ∧ ∃ P₁ : Finset (List V), IsPathDecomp (G.deleteEdges {s(v, w)}) P₁ ∧
      P₁.card ≤ P.card ∧
      endMult P₁ v = endMult P v - 1 ∧
      endMult P₁ w ≤ endMult P w + 1 ∧
      ∀ x, x ≠ v → x ≠ w → endMult P₁ x = endMult P x := by
  dsimp only
  rcases hP.1 p hp with ⟨hlen, _, hch⟩
  have hadj : G.Adj v (endNbr v p) :=
    listEdges_subset_of_isChain hch _ (endNbr_edge hlen hend)
  refine ⟨hadj, ?_⟩
  match p with
  | [] => simp at hlen
  | [_] => simp at hlen
  | a :: b :: t =>
    by_cases hav : a = v
    · subst hav
      have hnbr : endNbr a (a :: b :: t) = b := by simp [endNbr]
      rw [hnbr]
      exact trim_head_path hP hp
    · have hlt : (a :: b :: t).getLast? = some v := by
        rcases hend with hhd | hlt
        · simp only [List.head?_cons, Option.some.injEq] at hhd
          exact False.elim (hav hhd)
        · exact hlt
      have hrev_hd : (a :: b :: t).reverse.head? = some v := by
        rw [List.head?_reverse]; exact hlt
      have hrev_len : 2 ≤ (a :: b :: t).reverse.length := by simp
      obtain ⟨hP_rev, hcard_rev, hend_rev, _⟩ := reverse_one_path hP hp
      match hrev : (a :: b :: t).reverse with
      | [] => rw [hrev] at hrev_len; simp at hrev_len
      | [_] => rw [hrev] at hrev_len; simp at hrev_len
      | x :: c :: t' =>
        rw [hrev] at hrev_hd
        simp only [List.head?_cons, Option.some.injEq] at hrev_hd
        subst hrev_hd
        have hnbr : endNbr x (a :: b :: t) = c := by
          simp [endNbr, hav, hrev]
        rw [hnbr]
        have hmem_rev : x :: c :: t' ∈ insert (a :: b :: t).reverse (P.erase (a :: b :: t)) := by
          rw [← hrev]; exact Finset.mem_insert_self _ _
        obtain ⟨P₁, hP₁, hcard₁, hv₁, hc₁, hoth₁⟩ := trim_head_path hP_rev hmem_rev
        exact ⟨P₁, hP₁, by omega, by rw [hv₁, hend_rev], by rw [← hend_rev]; exact hc₁,
          fun y hyv hyc => by rw [hoth₁ y hyv hyc, hend_rev]⟩

open Classical in
/-- Potential for CFS14 `sparseends`: sum of `endMult P x` over vertices exceeding threshold `R`. -/
private noncomputable def sparsePot {V : Type*} [Fintype V] (R : ℕ) (P : Finset (List V)) : ℕ :=
  ∑ x : V, if R < endMult P x then endMult P x else 0

open Classical in
private lemma edgeFinset_card_sup_fromEdgeSet_singleton {V : Type*} [Fintype V]
    {H G_e : SimpleGraph V} {u v : V} (hG_e : G_e = H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) :
    G_e.edgeFinset.card ≤ H.edgeFinset.card + 1 := by
  have hsub : G_e.edgeFinset ⊆ insert s(u, v) H.edgeFinset := by
    intro e he
    rw [mem_edgeFinset, hG_e, edgeSet_sup, Set.mem_union] at he
    rw [Finset.mem_insert, mem_edgeFinset]
    rcases he with heH | heE
    · exact Or.inr heH
    · rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff] at heE
      exact Or.inl heE.1
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

open Classical in
/-- CFS14 `sparseends` Lemma: for any simple path decomposition `P` of `G`, we can partition `G` into
edge-disjoint subgraphs `G_p` and `G_e` such that `G_p` has a simple path decomposition `P'` with
`P'.card ≤ P.card`, `G_e` has at most `2 * P.card` edges, and every vertex has at most
`√(2 * P.card)` path endpoints in `P'`. -/
theorem sparseends {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : Finset (List V)} (hP : IsPathDecomp G P) :
    ∃ (G_p G_e : SimpleGraph V) (P' : Finset (List V)),
      Disjoint G_p G_e ∧ G_p ⊔ G_e = G ∧
      IsPathDecomp G_p P' ∧
      P'.card ≤ P.card ∧
      G_e.edgeFinset.card ≤ 2 * P.card ∧
      ∀ v : V, endMult P' v ≤ Nat.sqrt (2 * P.card) := by
  set h := P.card
  set R := Nat.sqrt (2 * h)
  have hR_sq : 2 * h < (R + 1) * (R + 1) := Nat.lt_succ_sqrt (2 * h)
  have hind : ∀ (d : ℕ) (G₀ : SimpleGraph V) (P₀ : Finset (List V)),
      IsPathDecomp G₀ P₀ → P₀.card ≤ h → sparsePot R P₀ = d →
      ∃ (G_p G_e : SimpleGraph V) (P' : Finset (List V)),
        Disjoint G_p G_e ∧ G_p ⊔ G_e = G₀ ∧
        IsPathDecomp G_p P' ∧
        P'.card ≤ P₀.card ∧
        G_e.edgeFinset.card ≤ d ∧
        ∀ v : V, endMult P' v ≤ R := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro G₀ P₀ hP₀ hcard₀ hpot₀
      by_cases hdone : ∀ v : V, endMult P₀ v ≤ R
      · obtain ⟨B, hB⟩ : ∃ B : SimpleGraph V, B = ⊥ := ⟨⊥, rfl⟩
        refine ⟨G₀, B, P₀, hB ▸ disjoint_bot_right, hB ▸ sup_bot_eq G₀, hP₀, le_rfl, ?_, hdone⟩
        have hbot : B.edgeFinset = ∅ := by
          ext e; simp [hB]
        rw [hbot, Finset.card_empty]
        exact Nat.zero_le d
      · push Not at hdone
        rcases hdone with ⟨v, hvR⟩
        set Pv := P₀.filter (fun p => isEndpoint p v)
        have hPv_card : Pv.card = endMult P₀ v := rfl
        have hnbr_inj : Set.InjOn (endNbr v) (Pv : Set (List V)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          have hp₁' := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
          have hp₂' := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
          have he₁ := endNbr_edge (hP₀.1 p₁ hp₁'.1).1 hp₁'.2
          have he₂ := endNbr_edge (hP₀.1 p₂ hp₂'.1).1 hp₂'.2
          rw [heq] at he₁
          by_contra hne
          exact Set.disjoint_left.mp (hP₀.2.1 hp₁'.1 hp₂'.1 hne) he₁ he₂
        set Nv := Pv.image (endNbr v)
        have hNv_card : Nv.card = endMult P₀ v := by
          rw [Finset.card_image_of_injOn hnbr_inj, hPv_card]
        have hv_not_Nv : v ∉ Nv := by
          intro hvmem
          rcases Finset.mem_image.mp hvmem with ⟨p, hpv, hpeq⟩
          have hp' := Finset.mem_filter.mp hpv
          have he := endNbr_edge (hP₀.1 p hp'.1).1 hp'.2
          rw [hpeq] at he
          have hadj : G₀.Adj v v := listEdges_subset_of_isChain (hP₀.1 p hp'.1).2.2 _ he
          exact G₀.loopless.irrefl v hadj
        -- Some neighbor w ∈ Nv must have endMult P₀ w < R
        have hex_small : ∃ p ∈ Pv, endMult P₀ (endNbr v p) < R := by
          by_contra hall
          push Not at hall
          have hall_Nv : ∀ w ∈ Nv, R ≤ endMult P₀ w := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨p, hpv, rfl⟩
            exact hall p hpv
          have hsum_all := sum_endMult_eq_twice_card hP₀
          have hsub_sum : ∑ x ∈ insert v Nv, endMult P₀ x ≤ ∑ x : V, endMult P₀ x :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          rw [Finset.sum_insert hv_not_Nv] at hsub_sum
          have hNv_sum : Nv.card * R ≤ ∑ x ∈ Nv, endMult P₀ x := by
            calc Nv.card * R = ∑ _x ∈ Nv, R := by simp
              _ ≤ ∑ x ∈ Nv, endMult P₀ x := Finset.sum_le_sum hall_Nv
          have hmul : (R + 1) * (R + 1) ≤ endMult P₀ v + Nv.card * R := by
            have hge : R + 1 ≤ endMult P₀ v := hvR
            have hge2 : (R + 1) * R ≤ Nv.card * R := by
              rw [hNv_card]; exact Nat.mul_le_mul_right R hge
            nlinarith
          omega
        rcases hex_small with ⟨p, hpv, hwR⟩
        have hp' := Finset.mem_filter.mp hpv
        set w := endNbr v p
        obtain ⟨hadj_vw, P₁, hP₁, hcard₁, hv₁, hw₁, hoth₁⟩ := trim_end_edge hP₀ hp'.1 hp'.2
        obtain ⟨G₁, hG₁_eq⟩ : ∃ G₁ : SimpleGraph V, G₁ = G₀.deleteEdges {s(v, w)} := ⟨_, rfl⟩
        have hP₁' : IsPathDecomp G₁ P₁ := hG₁_eq.symm ▸ hP₁
        -- Show sparsePot strictly decreases
        have hpot_lt : sparsePot R P₁ + 1 ≤ d := by
          rw [← hpot₀]
          unfold sparsePot
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
          have herase_eq :
              ∑ x ∈ Finset.univ.erase v, (if R < endMult P₁ x then endMult P₁ x else 0) =
              ∑ x ∈ Finset.univ.erase v, (if R < endMult P₀ x then endMult P₀ x else 0) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxv : x ≠ v := Finset.ne_of_mem_erase hx
            by_cases hxw : x = w
            · rw [hxw]
              have hw₁' : endMult P₁ w ≤ endMult P₀ w + 1 := hw₁
              have h1 : ¬ (R < endMult P₀ w) := by omega
              have h2 : ¬ (R < endMult P₁ w) := by omega
              simp [h1, h2]
            · rw [hoth₁ x hxv hxw]
          rw [herase_eq, if_pos hvR]
          split_ifs <;> omega
        have hd₁ : sparsePot R P₁ < d := by omega
        obtain ⟨G_p, G_e', P', hdisj', hsup', hP', hcard', hedge', hmax'⟩ :=
          ih (sparsePot R P₁) hd₁ G₁ P₁ hP₁' (hcard₁.trans hcard₀) rfl
        obtain ⟨G_e, hG_e_eq⟩ : ∃ G_e : SimpleGraph V,
            G_e = G_e' ⊔ SimpleGraph.fromEdgeSet {s(v, w)} := ⟨_, rfl⟩
        refine ⟨G_p, G_e, P', ?_, ?_, hP', hcard'.trans hcard₁, ?_, hmax'⟩
        · rw [hG_e_eq, disjoint_sup_right]
          refine ⟨hdisj', ?_⟩
          rw [disjoint_iff]
          ext a b
          simp only [inf_adj, bot_adj, iff_false, not_and]
          intro hGp hE
          have hG₁ : G₁.Adj a b := by
            have hle : G_p ≤ G₁ := hsup' ▸ le_sup_left
            exact hle hGp
          rw [hG₁_eq, deleteEdges_adj] at hG₁
          rw [fromEdgeSet_adj] at hE
          exact hG₁.2 hE.1
        · rw [hG_e_eq, ← sup_assoc, hsup']
          ext a b
          simp only [sup_adj, hG₁_eq, deleteEdges_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
          constructor
          · rintro (⟨hab, _⟩ | ⟨heq, _⟩)
            · exact hab
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hadj_vw
              · exact hadj_vw.symm
          · intro hab
            by_cases heq : s(a, b) = s(v, w)
            · exact Or.inr ⟨heq, hab.ne⟩
            · exact Or.inl ⟨hab, heq⟩
        · have h1 := edgeFinset_card_sup_fromEdgeSet_singleton hG_e_eq
          omega
  have hpot_le : sparsePot R P ≤ 2 * h := by
    calc sparsePot R P
        ≤ ∑ x : V, endMult P x := by
          unfold sparsePot
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs <;> omega
      _ = 2 * h := sum_endMult_eq_twice_card hP
  obtain ⟨G_p, G_e, P', hdisj, hsup, hP', hcard', hedge', hmax'⟩ :=
    hind (sparsePot R P) G P hP le_rfl rfl
  exact ⟨G_p, G_e, P', hdisj, hsup, hP', hcard', hedge'.trans hpot_le, hmax'⟩

end SparseEnds

end Erdos184
