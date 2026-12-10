import FormalConjecturesUtil

/-!
# Left shifting and the last-vertex recurrence for matchings

A matching here is a subfamily of *distinct* pairwise disjoint edges. A singleton
UV-compression does not increase the matching number: if a matching uses an edge that
just moved, interchanging the two vertices in the entire matching gives an old matching.
Minimizing the sum of the vertex labels among reachable families gives a left-shifted family.

Deletion and last link both live on `Fin n` if the family lives on `Fin (n+1)`. When
`r * k ≤ n+1`, the union of `k` disjoint last-link cores leaves room for `k` distinct
completion vertices. Shifting makes every such completion legal, so the deletion and link
are both matching-free. Their separate cardinality bounds add (`upperBound_succ`).
-/

namespace Erdos1020.Shift

open Finset

/-- A family on the ordered vertex set `0, …, n-1`. -/
abbrev Family (n : ℕ) := Finset (Finset (Fin n))

/-- All edges have size `r`. -/
def Uniform {α : Type*} (A : Finset (Finset α)) (r : ℕ) : Prop :=
  ∀ e ∈ A, e.card = r

/-- There is no subfamily of `k` distinct, pairwise disjoint edges. -/
def NoMatching {α : Type*} (A : Finset (Finset α)) (k : ℕ) : Prop :=
  ¬ ∃ M : Finset (Finset α), M ⊆ A ∧ M.card = k ∧ (M : Set (Finset α)).PairwiseDisjoint id

/-- Replacing a vertex by any smaller absent vertex keeps an edge in the family. -/
def IsShifted {n : ℕ} (A : Family n) : Prop :=
  ∀ ⦃e⦄, e ∈ A → ∀ ⦃i j : Fin n⦄, i < j → j ∈ e → i ∉ e → insert i (e.erase j) ∈ A

/-- The `(i,j)` shift: move `j` to `i` only when the target edge is not already present. -/
abbrev elementaryShift {n : ℕ} (i j : Fin n) (A : Family n) : Family n :=
  UV.compression {i} {j} A

variable {n r k : ℕ}

@[simp] theorem card_elementaryShift (i j : Fin n) (A : Family n) :
    (elementaryShift i j A).card = A.card := UV.card_compression _ _ _

theorem uniform_elementaryShift (i j : Fin n) {A : Family n} (hu : Uniform A r) :
    Uniform (elementaryShift i j A) r := by
  have h : Set.Sized r (A : Set (Finset (Fin n))) := by intro e he; exact hu e he
  have h' := Set.Sized.uvCompression (u := {i}) (v := {j}) (by simp) h
  exact fun _ he => h' he

private lemma forbids_mapped_matching {α β : Type*} {B : Finset (Finset β)}
    (hm : NoMatching B k) (f : α ↪ β) {M : Finset (Finset α)} (hc : M.card = k)
    (hd : (M : Set (Finset α)).PairwiseDisjoint id) (hmem : ∀ e ∈ M, e.map f ∈ B) : False := by
  classical
  refine hm ⟨M.image (map f), ?_, (card_image_of_injective _ (map_injective f)).trans hc, ?_⟩
  · intro b hb
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    exact hmem e he
  · intro x hx y hy hxy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    exact (disjoint_map f).mpr (hd he ht (fun eq => hxy (congrArg (map f) eq)))

private lemma swap_map_move {α : Type*} [DecidableEq α] {i j : α} {e : Finset α}
    (hi : i ∉ e) (hj : j ∈ e) : e.map (Equiv.swap i j).toEmbedding = (e ⊔ {i}) \ {j} := by
  have hij : i ≠ j := (ne_of_mem_of_not_mem hj hi).symm
  ext x
  obtain rfl | hxi := eq_or_ne x i
  · simp [sup_eq_union, hij, hj]
  obtain rfl | hxj := eq_or_ne x j
  · simp [sup_eq_union, hi]
  simp [sup_eq_union, Equiv.swap_apply_of_ne_of_ne hxi hxj, hxi, hxj]

private lemma swap_map_avoid {α : Type*} [DecidableEq α] {i j : α} {e : Finset α}
    (hi : i ∉ e) (hj : j ∉ e) : e.map (Equiv.swap i j).toEmbedding = e := by
  ext x
  obtain rfl | hxi := eq_or_ne x i
  · simp [hi, hj]
  obtain rfl | hxj := eq_or_ne x j
  · simp [hi, hj]
  simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]

/-- A singleton compression cannot create a matching of any given size. -/
theorem noMatching_elementaryShift (i j : Fin n) {A : Family n} (hm : NoMatching A k) :
    NoMatching (elementaryShift i j A) k := by
  rintro ⟨M, hM, hc, hd⟩
  by_cases hold : M ⊆ A
  · exact hm ⟨M, hold, hc, hd⟩
  have new_edge {e : Finset (Fin n)} (he : e ∈ elementaryShift i j A) (h : e ∉ A) :
      i ∈ e ∧ e.map (Equiv.swap i j).toEmbedding ∈ A := by
    have hi := singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem he h)
    have hj := disjoint_singleton_left.mp (UV.disjoint_of_mem_compression_of_notMem he h)
    refine ⟨hi, ?_⟩
    rw [Equiv.swap_comm i j, swap_map_move hj hi]
    exact UV.sup_sdiff_mem_of_mem_compression_of_notMem he h
  obtain ⟨a, ha, haold⟩ := Finset.not_subset.mp hold
  obtain ⟨hia, haswap⟩ := new_edge (hM ha) haold
  apply forbids_mapped_matching hm (Equiv.swap i j).toEmbedding hc hd
  intro b hb
  obtain rfl | hne := eq_or_ne b a
  · exact haswap
  have hib : i ∉ b := fun hi => disjoint_left.mp (hd ha hb hne.symm) hia hi
  by_cases hjb : j ∈ b
  · rw [swap_map_move hib hjb]
    exact UV.sup_sdiff_mem_of_mem_compression (hM hb) (singleton_subset_iff.mpr hjb)
      (disjoint_singleton_left.mpr hib)
  · rw [swap_map_avoid hib hjb]
    by_contra h
    exact hib (new_edge (hM hb) h).1

private def weight (A : Family n) : ℕ := ∑ e ∈ A, ∑ v ∈ e, v.val

private lemma compress_singleton {i j : Fin n} {e : Finset (Fin n)} (hi : i ∉ e) (hj : j ∈ e) :
    UV.compress {i} {j} e = insert i (e.erase j) := by
  rw [UV.compress_of_disjoint_of_le (disjoint_singleton_left.mpr hi) (singleton_subset_iff.mpr hj),
    sup_eq_union, union_singleton, sdiff_singleton_eq_erase,
    erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm]

private lemma weight_elementaryShift_lt {i j : Fin n} (hij : i < j) {A : Family n}
    {e : Finset (Fin n)} (he : e ∈ A) (hnew : UV.compress {i} {j} e ∉ A) :
    weight (elementaryShift i j A) < weight A := by
  have splitA : {t ∈ A | UV.compress {i} {j} t ∈ A} ∪ {t ∈ A | UV.compress {i} {j} t ∉ A} = A :=
    filter_union_filter_not_eq _ _
  rw [weight, weight, elementaryShift, UV.compression, sum_union UV.compress_disjoint]
  conv_rhs => rw [← splitA]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left, filter_image,
    sum_image UV.compress_injOn]
  refine sum_lt_sum_of_nonempty ⟨e, mem_filter.mpr ⟨he, hnew⟩⟩ fun t ht => ?_
  obtain ⟨htA, htnew⟩ := mem_filter.mp ht
  have h : Disjoint {i} t ∧ ({j} : Finset (Fin n)) ≤ t := by
    by_contra h
    exact htnew (by rwa [UV.compress, if_neg h])
  have hi := disjoint_singleton_left.mp h.1
  have hj := singleton_subset_iff.mp h.2
  rw [compress_singleton hi hj, sum_insert (fun hx => hi (mem_of_mem_erase hx)),
    ← t.sum_erase_add Fin.val hj]
  have hval : i.val < j.val := hij
  omega

/-- Reachability by finitely many elementary left shifts (including zero shifts). -/
def LeftShifts (A B : Family n) : Prop :=
  Relation.ReflTransGen (fun C D : Family n => ∃ i j : Fin n, i < j ∧ D = elementaryShift i j C) A B

/-- A shifted representative can actually be obtained by a sequence of left shifts. -/
theorem exists_shifted_by_shifts (A : Family n) (hu : Uniform A r) (hm : NoMatching A k) :
    ∃ B : Family n, LeftShifts A B ∧ B.card = A.card ∧ Uniform B r ∧ NoMatching B k ∧ IsShifted B := by
  let C : Set (Family n) := {B | LeftShifts A B ∧ B.card = A.card ∧ Uniform B r ∧ NoMatching B k}
  obtain ⟨B, ⟨hreach, hsize, hU, hM⟩, hmin⟩ :=
    C.exists_min_image weight C.toFinite ⟨A, Relation.ReflTransGen.refl, rfl, hu, hm⟩
  refine ⟨B, hreach, hsize, hU, hM, ?_⟩
  intro e he i j hij hj hi
  by_contra h
  have hreach' : LeftShifts A (elementaryShift i j B) :=
    Relation.ReflTransGen.tail hreach ⟨i, j, hij, rfl⟩
  have hC : elementaryShift i j B ∈ C := ⟨hreach', (card_elementaryShift _ _ _).trans hsize,
    uniform_elementaryShift _ _ hU, noMatching_elementaryShift _ _ hM⟩
  exact (weight_elementaryShift_lt hij he (by rwa [compress_singleton hi hj])).not_ge (hmin _ hC)

/-- Every matching-free uniform family has a left-shifted representative of the same size.
There are no positivity or ground-set-size hypotheses. -/
theorem exists_shifted (A : Family n) (hu : Uniform A r) (hm : NoMatching A k) :
    ∃ B : Family n, B.card = A.card ∧ Uniform B r ∧ NoMatching B k ∧ IsShifted B := by
  obtain ⟨B, _, hB⟩ := exists_shifted_by_shifts A hu hm
  exact ⟨B, hB⟩

/- Deletion and link on the smaller ground type. -/

/-- Delete the last vertex and view the edges avoiding it on `Fin n`. -/
def deletion (A : Family (n+1)) : Family n :=
  univ.filter fun e => e.map Fin.castSuccEmb ∈ A

/-- Delete the last vertex from the edges containing it and view the cores on `Fin n`. -/
def lastLink (A : Family (n+1)) : Family n :=
  univ.filter fun e => insert (Fin.last n) (e.map Fin.castSuccEmb) ∈ A

@[simp] theorem mem_deletion {A : Family (n+1)} {e : Finset (Fin n)} :
    e ∈ deletion A ↔ e.map Fin.castSuccEmb ∈ A := by simp [deletion]

@[simp] theorem mem_lastLink {A : Family (n+1)} {e : Finset (Fin n)} :
    e ∈ lastLink A ↔ insert (Fin.last n) (e.map Fin.castSuccEmb) ∈ A := by simp [lastLink]

@[simp] private lemma last_notMem_map (e : Finset (Fin n)) : Fin.last n ∉ e.map Fin.castSuccEmb := by
  simp [Fin.castSuccEmb_apply]

private lemma exists_lift_of_last_notMem {e : Finset (Fin (n+1))} (he : Fin.last n ∉ e) :
    ∃ s : Finset (Fin n), s.map Fin.castSuccEmb = e := by
  refine ⟨e.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn, ?_⟩
  ext x
  induction x using Fin.lastCases with
  | last => exact iff_of_false (last_notMem_map _) he
  | cast x => exact (mem_map' Fin.castSuccEmb).trans mem_preimage

private lemma card_relabel {D : Family n} {B : Family (n+1)}
    (h : ∀ e, e ∈ D ↔ e.map Fin.castSuccEmb ∈ B) (havoid : ∀ e ∈ B, Fin.last n ∉ e) :
    D.card = B.card := by
  apply card_nbij (map Fin.castSuccEmb) (fun e he => (h e).mp he) (map_injective _).injOn
  intro b hb
  obtain ⟨e, rfl⟩ := exists_lift_of_last_notMem (havoid _ hb)
  exact ⟨e, (h e).mpr hb, rfl⟩

/-- No edges are lost or double counted when splitting at the last vertex. -/
theorem card_deletion_add_card_lastLink (A : Family (n+1)) :
    (deletion A).card + (lastLink A).card = A.card := by
  have hD : (deletion A).card = (A.nonMemberSubfamily (Fin.last n)).card :=
    card_relabel (by simp) (fun _ he => (mem_nonMemberSubfamily.mp he).2)
  have hL : (lastLink A).card = (A.memberSubfamily (Fin.last n)).card :=
    card_relabel (by simp) (fun _ he => (mem_memberSubfamily.mp he).2)
  rw [hD, hL, Nat.add_comm, card_memberSubfamily_add_card_nonMemberSubfamily]

theorem uniform_deletion {A : Family (n+1)} (hu : Uniform A r) : Uniform (deletion A) r := by
  intro e he
  simpa using hu _ (mem_deletion.mp he)

theorem noMatching_deletion {A : Family (n+1)} (hm : NoMatching A k) : NoMatching (deletion A) k := by
  rintro ⟨M, hM, hc, hd⟩
  exact forbids_mapped_matching hm Fin.castSuccEmb hc hd (fun _ he => mem_deletion.mp (hM he))

private lemma card_core_add_one {A : Family (n+1)} (hu : Uniform A r)
    {e : Finset (Fin n)} (he : e ∈ lastLink A) : (e.map Fin.castSuccEmb).card + 1 = r := by
  rw [← card_insert_of_notMem (last_notMem_map e)]
  exact hu _ (mem_lastLink.mp he)

theorem uniform_lastLink {A : Family (n+1)} (hu : Uniform A r) : Uniform (lastLink A) (r-1) := by
  intro e he
  have h := card_core_add_one hu he
  rw [card_map] at h
  omega

theorem isShifted_deletion {A : Family (n+1)} (hs : IsShifted A) : IsShifted (deletion A) := by
  intro e he i j hij hj hi
  rw [mem_deletion, map_insert, map_erase]
  exact hs (mem_deletion.mp he) (Fin.castSucc_lt_castSucc_iff.mpr hij)
    ((mem_map' Fin.castSuccEmb).mpr hj) (fun h => hi ((mem_map' Fin.castSuccEmb).mp h))

theorem isShifted_lastLink {A : Family (n+1)} (hs : IsShifted A) : IsShifted (lastLink A) := by
  intro e he i j hij hj hi
  have hi' : i.castSucc ∉ insert (Fin.last n) (e.map Fin.castSuccEmb) := by
    rw [mem_insert]
    exact not_or.mpr ⟨(Fin.castSucc_lt_last i).ne, fun h => hi ((mem_map' Fin.castSuccEmb).mp h)⟩
  have hj' : j.castSucc ∈ insert (Fin.last n) (e.map Fin.castSuccEmb) :=
    mem_insert_of_mem ((mem_map' Fin.castSuccEmb).mpr hj)
  have h := hs (mem_lastLink.mp he) (Fin.castSucc_lt_castSucc_iff.mpr hij) hj' hi'
  rw [erase_insert_of_ne (Fin.castSucc_lt_last j).ne', insert_comm i.castSucc] at h
  simpa only [mem_lastLink, map_insert, map_erase, Fin.castSuccEmb_apply] using h

/-- Any vertex not in a last-link core can complete it, including the last vertex itself. -/
theorem complete_lastLink {A : Family (n+1)} (hs : IsShifted A) {e : Finset (Fin n)}
    (he : e ∈ lastLink A) {v : Fin (n+1)} (hv : v ∉ e.map Fin.castSuccEmb) :
    insert v (e.map Fin.castSuccEmb) ∈ A := by
  obtain rfl | hne := eq_or_ne v (Fin.last n)
  · exact mem_lastLink.mp he
  have h := hs (mem_lastLink.mp he) (Fin.lt_last_iff_ne_last.mpr hne) (mem_insert_self ..)
    (by simpa only [mem_insert, not_or] using And.intro hne hv)
  rwa [erase_insert (last_notMem_map _)] at h

/-- A matching of `M.card` last-link cores lifts to a matching of as many old edges, as soon
as the ambient set has room for that many edges of size `r`. -/
theorem lift_lastLink_matching {A : Family (n+1)} (hs : IsShifted A) (hu : Uniform A r)
    {M : Family n} (hM : M ⊆ lastLink A) (hd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hn : r * M.card ≤ n+1) :
    ∃ N ⊆ A, N.card = M.card ∧ (N : Set (Finset (Fin (n+1)))).PairwiseDisjoint id := by
  classical
  let U := M.biUnion (map Fin.castSuccEmb)
  have count : (∑ e ∈ M, (e.map Fin.castSuccEmb).card) + M.card = r * M.card := calc
    _ = ∑ e ∈ M, ((e.map Fin.castSuccEmb).card + 1) := by simp [sum_add_distrib]
    _ = ∑ _e ∈ M, r := sum_congr rfl fun _ he => card_core_add_one hu (hM he)
    _ = _ := by simp [Nat.mul_comm]
  have hle : U.card + M.card ≤ n+1 :=
    (Nat.add_le_add_right (card_biUnion_le (s := M) (t := map Fin.castSuccEmb)) M.card).trans
      (count.le.trans hn)
  have room : Fintype.card M ≤ Fintype.card ↥(Uᶜ) := by
    simp only [Fintype.card_coe, card_compl, Fintype.card_fin]; omega
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le room
  let v (a : M) : Fin (n+1) := (pick a).val
  have hinj : Function.Injective v := Subtype.val_injective.comp pick.injective
  have fresh (a b : M) : v a ∉ b.val.map Fin.castSuccEmb := fun hv =>
    (mem_compl.mp (pick a).property) (mem_biUnion.mpr ⟨b.val, b.property, hv⟩)
  let edge (a : M) := insert (v a) (a.val.map Fin.castSuccEmb)
  have hdis {a b : M} (hab : a ≠ b) : Disjoint (edge a) (edge b) := by
    apply disjoint_insert_left.mpr
    refine ⟨?_, disjoint_insert_right.mpr ⟨fresh b a, (disjoint_map _).mpr ?_⟩⟩
    · exact fun hx => (mem_insert.mp hx).elim (hinj.ne hab) (fresh a b)
    · exact hd a.property b.property (fun h => hab (Subtype.ext h))
  have einj : Function.Injective edge := by
    intro a b eq
    by_contra h
    have ha : v a ∈ edge a := mem_insert_self ..
    exact disjoint_left.mp (hdis h) ha (eq ▸ ha)
  refine ⟨univ.image edge, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    exact complete_lastLink hs (hM a.property) (fresh a a)
  · rw [card_image_of_injective _ einj, card_univ, Fintype.card_coe]
  · intro e he t ht het
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    obtain ⟨b, _, rfl⟩ := mem_image.mp ht
    exact hdis (fun h => het (congrArg edge h))

/-- At `n+1 ≥ r*k`, a last link in a shifted `r`-uniform `k`-matching-free family
is itself `k`-matching-free. The weak inequality includes the perfect-packing boundary. -/
theorem noMatching_lastLink {A : Family (n+1)} (hn : r*k ≤ n+1) (hs : IsShifted A)
    (hu : Uniform A r) (hm : NoMatching A k) : NoMatching (lastLink A) k := by
  rintro ⟨M, hM, hc, hd⟩
  obtain ⟨N, hN, hcN, hdN⟩ := lift_lastLink_matching hs hu hM hd (by rwa [hc])
  exact hm ⟨N, hN, hcN.trans hc, hdN⟩

/-- An upper bound for the cardinality of all `r`-uniform families with no `k`-matching. -/
def UpperBound (n r k b : ℕ) : Prop :=
  ∀ A : Family n, Uniform A r → NoMatching A k → A.card ≤ b

/-- It is enough to check an upper bound on shifted families. -/
theorem upperBound_iff_shifted {b : ℕ} : UpperBound n r k b ↔
    ∀ A : Family n, IsShifted A → Uniform A r → NoMatching A k → A.card ≤ b := by
  refine ⟨fun h A _ hu hm => h A hu hm, ?_⟩
  intro h A hu hm
  obtain ⟨B, hc, hU, hM, hs⟩ := exists_shifted A hu hm
  rw [← hc]; exact h B hs hU hM

/-- Deletion/last-link recurrence. Bounds for rank `r` and rank `r-1` on `n` vertices
are separate inputs; their sum bounds rank `r` on `n+1` vertices. -/
theorem upperBound_succ {d l : ℕ} (hn : r*k ≤ n+1)
    (hD : UpperBound n r k d) (hL : UpperBound n (r-1) k l) : UpperBound (n+1) r k (d+l) := by
  apply upperBound_iff_shifted.mpr
  intro A hs hu hm
  rw [← card_deletion_add_card_lastLink A]
  exact Nat.add_le_add (hD _ (uniform_deletion hu) (noMatching_deletion hm))
    (hL _ (uniform_lastLink hu) (noMatching_lastLink hn hs hu hm))

/- Transport of the recurrence to set-valued edge families. -/

private def asSets (A : Family n) : Set (Set (Fin n)) :=
  ((↑) : Finset (Fin n) → Set (Fin n)) '' (A : Set (Finset (Fin n)))

private lemma asSets_surj : Function.Surjective (asSets (n := n)) := by
  classical
  intro E
  refine ⟨univ.filter (fun e : Finset (Fin n) => (e : Set (Fin n)) ∈ E), ?_⟩
  ext s
  constructor
  · rintro ⟨e, he, rfl⟩
    exact (mem_filter.mp he).2
  · intro he
    exact ⟨s.toFinset, mem_filter.mpr ⟨mem_univ _, by simpa⟩, by simp⟩

private lemma ncard_asSets (A : Family n) : (asSets A).ncard = A.card := by
  rw [asSets, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

private lemma asSets_uniform {A : Family n} : (∀ e ∈ asSets A, e.ncard = r) ↔ Uniform A r := by
  constructor
  · intro h e he; simpa using h _ ⟨e, he, rfl⟩
  · rintro h _ ⟨e, he, rfl⟩; simpa using h e he

private lemma asSets_subset {M A : Family n} : asSets M ⊆ asSets A ↔ M ⊆ A :=
  Set.image_subset_image_iff Finset.coe_injective

private lemma asSets_pairwise {M : Family n} :
    (asSets M).PairwiseDisjoint id ↔ (M : Set (Finset (Fin n))).PairwiseDisjoint id := by
  constructor
  · intro h a ha b hb hab
    exact disjoint_coe.mp (h (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
      (fun heq => hab (Finset.coe_injective heq)))
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact disjoint_coe.mpr (h ha hb fun heq => hab (congrArg ((↑) : Finset (Fin n) → Set (Fin n)) heq))

private lemma asSets_noMatching {A : Family n} :
    (¬ ∃ M ⊆ asSets A, M.ncard = k ∧ M.PairwiseDisjoint id) ↔ NoMatching A k := by
  constructor
  · rintro h ⟨M, hM, hc, hd⟩
    exact h ⟨asSets M, asSets_subset.mpr hM, (ncard_asSets M).trans hc, asSets_pairwise.mpr hd⟩
  · rintro h ⟨S, hS, hc, hd⟩
    obtain ⟨M, rfl⟩ := asSets_surj S
    exact h ⟨M, asSets_subset.mp hS, (ncard_asSets M).symm.trans hc, asSets_pairwise.mp hd⟩

/-- The same upper-bound predicate using `Set`-valued edge families and `Set.ncard`. -/
def SetUpperBound (n r k b : ℕ) : Prop :=
  ∀ E : Set (Set (Fin n)), (∀ e ∈ E, e.ncard = r) →
    (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) → E.ncard ≤ b

theorem upperBound_iff_set {b : ℕ} : UpperBound n r k b ↔ SetUpperBound n r k b := by
  constructor
  · intro h E hu hm
    obtain ⟨A, rfl⟩ := asSets_surj E
    rw [ncard_asSets]; exact h A (asSets_uniform.mp hu) (asSets_noMatching.mp hm)
  · intro h A hu hm
    rw [← ncard_asSets]; exact h _ (asSets_uniform.mpr hu) (asSets_noMatching.mpr hm)

/-- Set-family version, allowing the recurrence to be applied to hypergraph edge sets. -/
theorem setUpperBound_succ {d l : ℕ} (hn : r*k ≤ n+1)
    (hD : SetUpperBound n r k d) (hL : SetUpperBound n (r-1) k l) :
    SetUpperBound (n+1) r k (d+l) :=
  upperBound_iff_set.mp (upperBound_succ hn (upperBound_iff_set.mpr hD) (upperBound_iff_set.mpr hL))

end Erdos1020.Shift
