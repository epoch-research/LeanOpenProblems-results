import Submission.MixedRoleClearing

/-!
# Auxiliary graphs from finite key-injective token families

The interface is independent of any mutable-state or token-path encoding.
A finite family of tokens with distinct nonloop unordered endpoint keys becomes
an actual finite simple graph, with exact transported label frequencies and a
finite cycle-to-token batch correspondence.
-/

namespace KeyedAuxiliary25

open SimpleGraph

variable {T V C E : Type*}

/-- The graph containing exactly the nonloop keys of the given token family. -/
def graph (S : Finset T) (key : T → Sym2 V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ t ∈ S, key t = e}

@[simp]
theorem mem_graph_edgeSet (S : Finset T) (key : T → Sym2 V) (e : Sym2 V) :
    e ∈ (graph S key).edgeSet ↔ (∃ t ∈ S, key t = e) ∧ ¬ e.IsDiag := by
  rw [graph, SimpleGraph.edgeSet_fromEdgeSet]
  rfl

theorem key_mem_edgeSet (S : Finset T) (key : T → Sym2 V)
    (hloop : ∀ t ∈ S, ¬ (key t).IsDiag) {t : T} (ht : t ∈ S) :
    key t ∈ (graph S key).edgeSet :=
  (mem_graph_edgeSet S key (key t)).mpr ⟨⟨t, ht, rfl⟩, hloop t ht⟩

open scoped Classical in
/-- Exact physical unordered edge set of the represented auxiliary graph. -/
theorem edgeFinset_eq_image [Fintype V] (S : Finset T) (key : T → Sym2 V)
    (hloop : ∀ t ∈ S, ¬ (key t).IsDiag) :
    (graph S key).edgeFinset = S.image key := by
  classical
  ext e
  simp only [mem_edgeFinset, mem_graph_edgeSet, Finset.mem_image]
  constructor
  · exact And.left
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, hloop t ht⟩

open scoped Classical in
/-- Distinct nonloop keys preserve the number of tokens exactly. -/
theorem edge_card [Fintype V] (S : Finset T) (key : T → Sym2 V)
    (hkey : Set.InjOn key (S : Set T)) (hloop : ∀ t ∈ S, ¬ (key t).IsDiag) :
    (graph S key).edgeFinset.card = S.card := by
  rw [edgeFinset_eq_image S key hloop]
  exact Finset.card_image_of_injOn hkey

/-- The original token indexed by a genuine auxiliary edge.  It does not need a
nonempty token type outside the represented edge set. -/
noncomputable def token (S : Finset T) (key : T → Sym2 V)
    (e : Sym2 V) (he : e ∈ (graph S key).edgeSet) : T :=
  Classical.choose ((mem_graph_edgeSet S key e).mp he).1

theorem token_mem (S : Finset T) (key : T → Sym2 V)
    (e : Sym2 V) (he : e ∈ (graph S key).edgeSet) : token S key e he ∈ S :=
  (Classical.choose_spec ((mem_graph_edgeSet S key e).mp he).1).1

theorem key_token (S : Finset T) (key : T → Sym2 V)
    (e : Sym2 V) (he : e ∈ (graph S key).edgeSet) : key (token S key e he) = e :=
  (Classical.choose_spec ((mem_graph_edgeSet S key e).mp he).1).2

theorem token_key (S : Finset T) (key : T → Sym2 V)
    (hkey : Set.InjOn key (S : Set T)) {t : T} (ht : t ∈ S)
    (he : key t ∈ (graph S key).edgeSet) : token S key (key t) he = t :=
  hkey (token_mem S key _ he) ht (key_token S key _ he)

theorem token_injective (S : Finset T) (key : T → Sym2 V) :
    Function.Injective (fun e : (graph S key).edgeSet => token S key e.val e.property) := by
  intro e e' heq
  apply Subtype.ext
  calc
    e.val = key (token S key e.val e.property) := (key_token S key _ _).symm
    _ = key (token S key e'.val e'.property) := congrArg key heq
    _ = e'.val := key_token S key _ _

open scoped Classical in
/-- Pull arbitrary token labels onto the auxiliary graph; values on nonedges
are empty and impose no extraneous hypotheses. -/
noncomputable def labels (S : Finset T) (key : T → Sym2 V) (lab : T → Finset C)
    (e : Sym2 V) : Finset C :=
  if he : e ∈ (graph S key).edgeSet then lab (token S key e he) else ∅

theorem labels_edge (S : Finset T) (key : T → Sym2 V) (lab : T → Finset C)
    (e : Sym2 V) (he : e ∈ (graph S key).edgeSet) :
    labels S key lab e = lab (token S key e he) := by
  classical
  simp only [labels, dif_pos he]

theorem labels_key (S : Finset T) (key : T → Sym2 V) (lab : T → Finset C)
    (hkey : Set.InjOn key (S : Set T)) (hloop : ∀ t ∈ S, ¬ (key t).IsDiag)
    {t : T} (ht : t ∈ S) : labels S key lab (key t) = lab t := by
  rw [labels_edge S key lab _ (key_mem_edgeSet S key hloop ht), token_key S key hkey ht]

open scoped Classical in
/-- Exact label class, not merely a cardinality domination. -/
theorem label_class_eq_image [Fintype V] (S : Finset T) (key : T → Sym2 V)
    (lab : T → Finset C) (hkey : Set.InjOn key (S : Set T))
    (hloop : ∀ t ∈ S, ¬ (key t).IsDiag) (a : C) :
    ((graph S key).edgeFinset.filter (fun e => a ∈ labels S key lab e)) =
      (S.filter (fun t => a ∈ lab t)).image key := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨he, ha⟩ := Finset.mem_filter.mp he
    have he' := mem_edgeFinset.mp he
    refine Finset.mem_image.mpr ⟨token S key e he', ?_, key_token S key e he'⟩
    refine Finset.mem_filter.mpr ⟨token_mem S key e he', ?_⟩
    simpa only [labels_edge S key lab e he'] using ha
  · intro he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨ht, ha⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr
      ⟨mem_edgeFinset.mpr (key_mem_edgeSet S key hloop ht),
        by simpa only [labels_key S key lab hkey hloop ht] using ha⟩

open scoped Classical in
/-- Individual label frequency is exactly the original token frequency. -/
theorem label_frequency [Fintype V] (S : Finset T) (key : T → Sym2 V)
    (lab : T → Finset C) (hkey : Set.InjOn key (S : Set T))
    (hloop : ∀ t ∈ S, ¬ (key t).IsDiag) (a : C) :
    ((graph S key).edgeFinset.filter (fun e => a ∈ labels S key lab e)).card =
      (S.filter (fun t => a ∈ lab t)).card := by
  rw [label_class_eq_image S key lab hkey hloop a]
  exact Finset.card_image_of_injOn (hkey.mono (Finset.filter_subset _ _))

open scoped Classical in
/-- Lift a finite auxiliary edge subset back to its original token batch. -/
noncomputable def batch (S : Finset T) (key : T → Sym2 V) (Q : Finset (Sym2 V)) :
    Finset T := S.filter (fun t => key t ∈ Q)

@[simp]
theorem mem_batch (S : Finset T) (key : T → Sym2 V) (Q : Finset (Sym2 V)) (t : T) :
    t ∈ batch S key Q ↔ t ∈ S ∧ key t ∈ Q := by
  classical
  exact Finset.mem_filter

theorem batch_subset (S : Finset T) (key : T → Sym2 V) (Q : Finset (Sym2 V)) :
    batch S key Q ⊆ S := by
  intro t ht
  exact ((mem_batch S key Q t).mp ht).1

open scoped Classical in
/-- A batch covers exactly its requested auxiliary edges. -/
theorem image_batch [Fintype V] (S : Finset T) (key : T → Sym2 V)
    (Q : Finset (Sym2 V)) (hQ : Q ⊆ (graph S key).edgeFinset) :
    (batch S key Q).image key = Q := by
  classical
  ext e
  constructor
  · rintro he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    exact ((mem_batch S key Q t).mp ht).2
  · intro he
    have heg := mem_edgeFinset.mp (hQ he)
    refine Finset.mem_image.mpr ⟨token S key e heg, ?_, key_token S key e heg⟩
    exact (mem_batch S key Q _).mpr
      ⟨token_mem S key e heg, by simpa only [key_token] using he⟩

open scoped Classical in
/-- A selected edge family contains exactly as many tokens as auxiliary edges. -/
theorem card_batch [Fintype V] (S : Finset T) (key : T → Sym2 V)
    (hkey : Set.InjOn key (S : Set T)) (Q : Finset (Sym2 V))
    (hQ : Q ⊆ (graph S key).edgeFinset) : (batch S key Q).card = Q.card := by
  calc
    (batch S key Q).card = ((batch S key Q).image key).card :=
      (Finset.card_image_of_injOn (hkey.mono (batch_subset S key Q))).symm
    _ = Q.card := congrArg Finset.card (image_batch S key Q hQ)


open scoped Classical in
/-- All requested keys are absent after deleting their original token batch. -/
theorem key_not_mem_after_batch (S : Finset T) (key : T → Sym2 V)
    (Q : Finset (Sym2 V)) {t : T} (ht : t ∈ S \ batch S key Q) : key t ∉ Q := by
  classical
  obtain ⟨htS, htB⟩ := Finset.mem_sdiff.mp ht
  exact fun h => htB ((mem_batch S key Q t).mpr ⟨htS, h⟩)

open scoped Classical in
/-- Exact graph-edge deletion.  Selecting a batch deletes every old occurrence
of its keys, even without assuming key injectivity for this identity. -/
theorem edgeFinset_after_batch [Fintype V] (S : Finset T) (key : T → Sym2 V)
    (Q : Finset (Sym2 V)) :
    (graph (S \ batch S key Q) key).edgeFinset = (graph S key).edgeFinset \ Q := by
  classical
  ext e
  simp only [mem_edgeFinset, mem_graph_edgeSet, Finset.mem_sdiff, mem_batch]
  constructor
  · rintro ⟨⟨t, ⟨ht, htB⟩, rfl⟩, hn⟩
    exact ⟨⟨⟨t, ht, rfl⟩, hn⟩, fun h => htB ⟨ht, h⟩⟩
  · rintro ⟨⟨⟨t, ht, rfl⟩, hn⟩, hQ⟩
    exact ⟨⟨t, ⟨ht, fun h => hQ h.2⟩, rfl⟩, hn⟩

open scoped Classical in
/-- The distinct unordered edge keys of a cyclic vertex map. -/
noncomputable def cycleKeys {n : ℕ} (q : Fin n → V) : Finset (Sym2 V) :=
  Finset.univ.image (fun i => s(q i, q (finRotate n i)))

open scoped Classical in
@[simp]
theorem mem_cycleKeys {n : ℕ} (q : Fin n → V) (e : Sym2 V) :
    e ∈ cycleKeys q ↔ ∃ i, s(q i, q (finRotate n i)) = e := by
  classical
  simp [cycleKeys]

theorem card_cycleKeys {n : ℕ} (hn : 3 ≤ n) (q : Fin n → V)
    (hq : Function.Injective q) : (cycleKeys q).card = n := by
  classical
  rw [cycleKeys, Finset.card_image_of_injective _ (LongRainbow.cyclicEdge_injective hn q hq)]
  simp

open scoped Classical in
theorem cycleKeys_subset [Fintype V] (S : Finset T) (key : T → Sym2 V)
    {n : ℕ} (q : Fin n → V)
    (ha : ∀ i, (graph S key).Adj (q i) (q (finRotate n i))) :
    cycleKeys q ⊆ (graph S key).edgeFinset := by
  classical
  intro e he
  obtain ⟨i, rfl⟩ := (mem_cycleKeys q e).mp he
  exact mem_edgeFinset.mpr ((graph S key).mem_edgeSet.mpr (ha i))

/-- Original token at a cyclic auxiliary edge. -/
noncomputable def cycleToken (S : Finset T) (key : T → Sym2 V)
    {n : ℕ} (q : Fin n → V)
    (ha : ∀ i, (graph S key).Adj (q i) (q (finRotate n i))) (i : Fin n) : T :=
  token S key s(q i, q (finRotate n i)) ((graph S key).mem_edgeSet.mpr (ha i))

theorem cycleToken_mem (S : Finset T) (key : T → Sym2 V) {n : ℕ}
    (q : Fin n → V) (ha : ∀ i, (graph S key).Adj (q i) (q (finRotate n i)))
    (i : Fin n) : cycleToken S key q ha i ∈ S := token_mem S key _ _

theorem key_cycleToken (S : Finset T) (key : T → Sym2 V) {n : ℕ}
    (q : Fin n → V) (ha : ∀ i, (graph S key).Adj (q i) (q (finRotate n i)))
    (i : Fin n) : key (cycleToken S key q ha i) = s(q i, q (finRotate n i)) :=
  key_token S key _ _

theorem cycleToken_injective (S : Finset T) (key : T → Sym2 V) {n : ℕ}
    (hn : 3 ≤ n) (q : Fin n → V) (hq : Function.Injective q)
    (ha : ∀ i, (graph S key).Adj (q i) (q (finRotate n i))) :
    Function.Injective (cycleToken S key q ha) := by
  intro i j hij
  apply LongRainbow.cyclicEdge_injective hn q hq
  simpa only [key_cycleToken] using congrArg key hij

open scoped Classical in
/-- The cycle batch is exactly the image of its cyclic token enumeration. -/
theorem batch_cycleKeys_eq (S : Finset T) (key : T → Sym2 V)
    (hkey : Set.InjOn key (S : Set T)) {n : ℕ} (q : Fin n → V)
    (ha : ∀ i, (graph S key).Adj (q i) (q (finRotate n i))) :
    batch S key (cycleKeys q) = Finset.univ.image (cycleToken S key q ha) := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨htS, htQ⟩ := (mem_batch S key (cycleKeys q) t).mp ht
    obtain ⟨i, hi⟩ := (mem_cycleKeys q (key t)).mp htQ
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    apply hkey (cycleToken_mem S key q ha i) htS
    exact (key_cycleToken S key q ha i).trans hi
  · intro ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact (mem_batch S key (cycleKeys q) _).mpr
      ⟨cycleToken_mem S key q ha i,
        (mem_cycleKeys q _).mpr ⟨i, (key_cycleToken S key q ha i).symm⟩⟩

open scoped Classical in
/-- Exact batch cardinality for a genuine simple cyclic map. -/
theorem card_cycle_batch [Fintype V] (S : Finset T) (key : T → Sym2 V)
    (hkey : Set.InjOn key (S : Set T)) {n : ℕ} (hn : 3 ≤ n)
    (q : Fin n → V) (hq : Function.Injective q)
    (ha : ∀ i, (graph S key).Adj (q i) (q (finRotate n i))) :
    (batch S key (cycleKeys q)).card = n := by
  rw [card_batch S key hkey _ (cycleKeys_subset S key q ha), card_cycleKeys hn q hq]

open scoped Classical in
/-- Exact additive weight of a selected cyclic batch. -/
theorem sum_cycle_batch {W : Type*} [AddCommMonoid W]
    (S : Finset T) (key : T → Sym2 V) (hkey : Set.InjOn key (S : Set T))
    {n : ℕ} (hn : 3 ≤ n) (q : Fin n → V) (hq : Function.Injective q)
    (ha : ∀ i, (graph S key).Adj (q i) (q (finRotate n i))) (w : T → W) :
    ∑ t ∈ batch S key (cycleKeys q), w t = ∑ i, w (cycleToken S key q ha i) := by
  classical
  rw [batch_cycleKeys_eq S key hkey q ha, Finset.sum_image]
  exact (cycleToken_injective S key hn q hq ha).injOn

open scoped Classical in
/-- Exact physical resource union of a selected cyclic batch. -/
theorem biUnion_cycle_batch (S : Finset T) (key : T → Sym2 V)
    (hkey : Set.InjOn key (S : Set T)) {n : ℕ} (q : Fin n → V)
    (ha : ∀ i, (graph S key).Adj (q i) (q (finRotate n i)))
    (resources : T → Finset E) :
    (batch S key (cycleKeys q)).biUnion resources =
      Finset.univ.biUnion (fun i => resources (cycleToken S key q ha i)) := by
  classical
  rw [batch_cycleKeys_eq S key hkey q ha]
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ⟨i, rfl⟩, he⟩
    exact ⟨i, he⟩
  · rintro ⟨i, he⟩
    exact ⟨cycleToken S key q ha i, ⟨i, rfl⟩, he⟩


/-- Token labels at a cyclic edge are the actual stored labels of the selected
token, independently of its raw path orientation. -/
theorem labels_cycleToken (S : Finset T) (key : T → Sym2 V) (lab : T → Finset C)
    {n : ℕ} (q : Fin n → V)
    (ha : ∀ i, (graph S key).Adj (q i) (q (finRotate n i))) (i : Fin n) :
    labels S key lab s(q i, q (finRotate n i)) = lab (cycleToken S key q ha i) :=
  labels_edge S key lab _ _

open scoped Classical in
/-- Set-rainbow cyclic labels become pairwise disjoint actual token labels. -/
theorem cycle_batch_pairwise (S : Finset T) (key : T → Sym2 V) (lab : T → Finset C)
    (hkey : Set.InjOn key (S : Set T)) {n : ℕ} (q : Fin n → V)
    (ha : ∀ i, (graph S key).Adj (q i) (q (finRotate n i)))
    (hr : Pairwise fun i j =>
      Disjoint (labels S key lab s(q i, q (finRotate n i)))
        (labels S key lab s(q j, q (finRotate n j)))) :
    (batch S key (cycleKeys q) : Set T).Pairwise (fun t t' => Disjoint (lab t) (lab t')) := by
  classical
  intro t ht t' ht' hne
  change t ∈ batch S key (cycleKeys q) at ht
  change t' ∈ batch S key (cycleKeys q) at ht'
  rw [batch_cycleKeys_eq S key hkey q ha] at ht ht'
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht'
  simpa only [labels_cycleToken S key lab q ha] using
    hr (fun hij => hne (congrArg (cycleToken S key q ha) hij))

open scoped Classical in
/-- Every selected token avoids the entire terminal set whenever every cyclic
edge label does. -/
theorem cycle_batch_avoid (S : Finset T) (key : T → Sym2 V) (lab : T → Finset C)
    (hkey : Set.InjOn key (S : Set T)) {n : ℕ} (q : Fin n → V)
    (ha : ∀ i, (graph S key).Adj (q i) (q (finRotate n i))) (F : Finset C)
    (havoid : ∀ i, Disjoint (labels S key lab s(q i, q (finRotate n i))) F) :
    ∀ t ∈ batch S key (cycleKeys q), Disjoint (lab t) F := by
  classical
  intro t ht
  rw [batch_cycleKeys_eq S key hkey q ha] at ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  simpa only [labels_cycleToken S key lab q ha] using havoid i

open scoped Classical in
/-- Every key in the emitted batch is fresh in the remaining store. -/
theorem batch_key_fresh (S : Finset T) (key : T → Sym2 V)
    (Q : Finset (Sym2 V)) {t : T} (ht : t ∈ batch S key Q) :
    ∀ t' ∈ S \ batch S key Q, key t' ≠ key t := by
  classical
  intro t' ht' heq
  apply key_not_mem_after_batch S key Q ht'
  rw [heq]
  exact ((mem_batch S key Q t).mp ht).2

open scoped Classical in
/-- The graph inherits token nonemptiness, width, and exact frequency bounds.
These hypotheses concern actual stored tokens, never labels on nonedges. -/
theorem label_bounds [Fintype V] (S : Finset T) (key : T → Sym2 V) (lab : T → Finset C)
    (hkey : Set.InjOn key (S : Set T)) (hloop : ∀ t ∈ S, ¬ (key t).IsDiag)
    {r M : ℕ} (hnonempty : ∀ t ∈ S, (lab t).Nonempty)
    (hsize : ∀ t ∈ S, (lab t).card ≤ r)
    (hfreq : ∀ a, (S.filter (fun t => a ∈ lab t)).card ≤ M) :
    (∀ e ∈ (graph S key).edgeFinset, (labels S key lab e).Nonempty) ∧
    (∀ e ∈ (graph S key).edgeFinset, (labels S key lab e).card ≤ r) ∧
    (∀ a, ((graph S key).edgeFinset.filter
      (fun e => a ∈ labels S key lab e)).card ≤ M) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [labels_edge S key lab e (mem_edgeFinset.mp he)]
    exact hnonempty _ (token_mem S key _ _)
  · intro e he
    rw [labels_edge S key lab e (mem_edgeFinset.mp he)]
    exact hsize _ (token_mem S key _ _)
  · intro a
    rw [label_frequency S key lab hkey hloop a]
    exact hfreq a


open scoped Classical in
/-- Full finite-token clearing adapter.  An occupied rectangle in a
key-injective store supplies a nonempty batch of at least `M` old tokens,
cyclically ordered with all keys admissible, pairwise-disjoint internal labels,
and every label disjoint from the entire chosen terminal support.  Deleting
that batch frees each of its keys in the remaining store.

This is independent of the token's source/resource/path metadata.  The exact
weight and physical-footprint identities are `sum_cycle_batch` and
`biUnion_cycle_batch`; callers may use any fixed metadata functions. -/
theorem exists_clearing_batch [Fintype V]
    (S : Finset T) (key : T → Sym2 V) (lab : T → Finset V)
    (hkey : Set.InjOn key (S : Set T)) (hloop : ∀ t ∈ S, ¬ (key t).IsDiag)
    (A B : Finset V) {M : ℕ} (hM : 3 ≤ M)
    (hA : 64 * M ≤ A.card) (hB : 64 * M ≤ B.card)
    (hoccupied : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → ∃ t ∈ S, key t = s(a, b))
    (hnonempty : ∀ t ∈ S, (lab t).Nonempty)
    (hsize : ∀ t ∈ S, (lab t).card ≤ 3)
    (hfreq : ∀ a, (S.filter (fun t => a ∈ lab t)).card ≤ M) :
    ∃ n, M ≤ n ∧ ∃ q : Fin n → V, Function.Injective q ∧
      ∃ ha : ∀ i, (graph S key).Adj (q i) (q (finRotate n i)),
        (∀ i, (q i ∈ A ∧ q (finRotate n i) ∈ B) ∨
          (q i ∈ B ∧ q (finRotate n i) ∈ A)) ∧
        ∃ K : Finset V, K ⊆ A ∪ B ∧ (∀ i, q i ∈ K) ∧
          (batch S key (cycleKeys q)).card = n ∧
          (batch S key (cycleKeys q) : Set T).Pairwise
            (fun t t' => Disjoint (lab t) (lab t')) ∧
          (∀ t ∈ batch S key (cycleKeys q), Disjoint (lab t) K) ∧
          (∀ t ∈ batch S key (cycleKeys q),
            ∀ t' ∈ S \ batch S key (cycleKeys q), key t' ≠ key t) ∧
          Function.Injective (cycleToken S key q ha) := by
  classical
  obtain ⟨hl0, hl1, hlf⟩ := label_bounds S key lab hkey hloop hnonempty hsize hfreq
  have hocc : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → (graph S key).Adj a b := by
    intro a ha b hb hab
    exact SimpleGraph.fromEdgeSet_adj _ |>.mpr ⟨hoccupied a ha b hb hab, hab⟩
  obtain ⟨A', hA'A, B', hB'B, _hA', _hB', n, hn, hc⟩ :=
    MixedRoleFilter.exists_clearing_cycle (graph S key) (labels S key lab) A B
      hM hA hB hocc hl0 hl1 hlf
  obtain ⟨hn3, q, hq, ha, hr⟩ := hc
  let q' : Fin n → V := fun i => (q i).val
  have hq' : Function.Injective q' := Subtype.val_injective.comp hq
  have ha' : ∀ i, (graph S key).Adj (q' i) (q' (finRotate n i)) :=
    fun i => (ha i).1.1
  have havoid : ∀ i, Disjoint
      (labels S key lab s(q' i, q' (finRotate n i))) (A' ∪ B') := fun i => (ha i).2
  refine ⟨n, hn, q', hq', ha', ?_, A' ∪ B', ?_, (fun i => (q i).property),
    card_cycle_batch S key hkey hn3 q' hq' ha',
    cycle_batch_pairwise S key lab hkey q' ha' hr,
    cycle_batch_avoid S key lab hkey q' ha' (A' ∪ B') havoid,
    (fun _ ht => batch_key_fresh S key (cycleKeys q') ht),
    cycleToken_injective S key hn3 q' hq' ha'⟩
  · intro i
    rcases (ha i).1.2 with h | h
    · exact Or.inl ⟨hA'A h.1, hB'B h.2⟩
    · exact Or.inr ⟨hB'B h.1, hA'A h.2⟩
  · exact Finset.union_subset_union hA'A hB'B

end KeyedAuxiliary25
