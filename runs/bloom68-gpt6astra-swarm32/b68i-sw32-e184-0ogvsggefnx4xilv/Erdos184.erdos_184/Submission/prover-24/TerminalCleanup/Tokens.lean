import Submission.TerminalCleanup.Core

/-!
# Finite stored-token adapter

A finite store with injective nonloop terminal keys is converted to the
simple auxiliary graph used by terminal cleanup. Tokens need not form a
finite type. Resources remain the literal original `Finset (Sym2 V)` values;
the output graph has exactly their union. One directed simple path per token
suffices, since the reverse path has precisely the same footprint.
-/

set_option maxHeartbeats 2000000

namespace TerminalCleanup

open SimpleGraph

variable {T A V W : Type*}

open scoped Classical in
/-- Look up data on a currently occupied unordered key, using a fallback only
for unoccupied keys. Injectivity is imposed on the current finite store. -/
noncomputable def atKey (stored : Finset T) (key : T → Sym2 A)
    (data : T → W) (fallback : W) (e : Sym2 A) : W :=
  if h : ∃ t ∈ stored, key t = e then data (Classical.choose h) else fallback

open scoped Classical in
lemma atKey_eq (stored : Finset T) (key : T → Sym2 A)
    (hi : Set.InjOn key (stored : Set T)) (data : T → W) (fallback : W)
    {t : T} (ht : t ∈ stored) : atKey stored key data fallback (key t) = data t := by
  unfold atKey
  split
  next h =>
    exact congrArg data (hi (Classical.choose_spec h).1 ht (Classical.choose_spec h).2)
  next h => exact (h ⟨t, ht, rfl⟩).elim

open scoped Classical in
/-- The auxiliary simple graph of the currently stored nonloop keys. -/
def tokenGraph (stored : Finset T) (key : T → Sym2 A)
    (hnonloop : ∀ t ∈ stored, ¬ (key t).IsDiag) : SimpleGraph A where
  Adj u v := ∃ t ∈ stored, key t = s(u, v)
  symm.symm u v h := by simpa only [Sym2.eq_swap] using h
  loopless.irrefl u h := by
    obtain ⟨t, ht, he⟩ := h
    apply hnonloop t ht
    rw [he]
    exact Sym2.mk_isDiag_iff.mpr rfl

open scoped Classical in
@[simp]
lemma edgeSet_tokenGraph (stored : Finset T) (key : T → Sym2 A)
    (hnonloop : ∀ t ∈ stored, ¬ (key t).IsDiag) :
    (tokenGraph stored key hnonloop).edgeSet = (stored.image key : Set (Sym2 A)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeSet, tokenGraph, Finset.mem_coe, Finset.mem_image]

open scoped Classical in
@[simp]
lemma edgeFinset_tokenGraph [Fintype A] (stored : Finset T) (key : T → Sym2 A)
    (hnonloop : ∀ t ∈ stored, ¬ (key t).IsDiag) :
    (tokenGraph stored key hnonloop).edgeFinset = stored.image key := by
  apply Finset.coe_injective
  rw [coe_edgeFinset, edgeSet_tokenGraph]

open scoped Classical in
/-- The data required of each oriented token path. The labels may contain
extra vertices and may overlap terminals or other token labels. -/
def IsTokenPath {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (labels : Finset V) (resources : Finset (Sym2 V)) (ell : ℕ) : Prop :=
  p.IsPath ∧ p.length ≤ ell ∧
    (∀ x ∈ p.support, x ≠ u → x ≠ v → x ∈ labels) ∧
    p.edgeSet = (resources : Set (Sym2 V))

open scoped Classical in
/-- Orientation reversal changes neither simplicity nor original resources. -/
lemma IsTokenPath.reverse {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    {labels : Finset V} {resources : Finset (Sym2 V)} {ell : ℕ}
    (h : IsTokenPath p labels resources ell) :
    IsTokenPath p.reverse labels resources ell := by
  refine ⟨h.1.reverse, by simpa using h.2.1, ?_, by simpa using h.2.2.2⟩
  intro x hx hxv hxu
  exact h.2.2.1 x (by simpa using hx) hxu hxv

open scoped Classical in
/-- A single directed path supplies both orientations of its unordered key. -/
lemma tokenPath_of_key {G : SimpleGraph V} {f : A → V} {a b u v : A}
    (p : G.Walk (f a) (f b)) {labels : Finset V} {resources : Finset (Sym2 V)} {ell : ℕ}
    (hp : IsTokenPath p labels resources ell) (he : s(a, b) = s(u, v)) :
    ∃ q : G.Walk (f u) (f v), IsTokenPath q labels resources ell := by
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨p, hp⟩
  · exact ⟨p.reverse, hp.reverse⟩

open scoped Classical in
/-- Callback-free cleanup of a finite store. Keys are injective only on
`stored`; original resource footprints are pairwise disjoint there. The
returned graph's edge set is exactly the stored resource union. -/
theorem stored_hasDecomposition [Fintype A] [Fintype V]
    (stored : Finset T) (key : T → Sym2 A) (G : SimpleGraph V) (f : A → V)
    (labels : T → Finset V) (resources : T → Finset (Sym2 V))
    {ell s M : ℕ} (hf : Function.Injective f) (hM : 3 ≤ M)
    (hi : Set.InjOn key (stored : Set T))
    (hnonloop : ∀ t ∈ stored, ¬ (key t).IsDiag)
    (hpaths : ∀ t ∈ stored, ∀ u v, key t = s(u, v) →
      ∃ p : G.Walk (f u) (f v), IsTokenPath p (labels t) (resources t) ell)
    (hnonempty : ∀ t ∈ stored, (labels t).Nonempty)
    (hsize : ∀ t ∈ stored, (labels t).card ≤ s)
    (hclass : ∀ x : V, (stored.filter (fun t => x ∈ labels t)).card ≤ M)
    (hdis : (stored : Set T).PairwiseDisjoint resources) :
    ∃ Q : SimpleGraph V, Q.edgeSet = (stored.biUnion resources : Set (Sym2 V)) ∧
      ColoredLift.HasDecomposition Q
        (stored.card / M + ell * (s + 2) * Fintype.card A * M) := by
  let H := tokenGraph stored key hnonloop
  let L := atKey stored key labels ∅
  let P := atKey stored key resources ∅
  have hL : ∀ t ∈ stored, L (key t) = labels t := fun _ ht => atKey_eq stored key hi labels ∅ ht
  have hP : ∀ t ∈ stored, P (key t) = resources t := fun _ ht => atKey_eq stored key hi resources ∅ ht
  have hkeys : H.edgeFinset = stored.image key := edgeFinset_tokenGraph stored key hnonloop
  have hex : ∀ {u v} (h : H.Adj u v),
      ∃ p : G.Walk (f u) (f v), IsTokenPath p (L s(u, v)) (P s(u, v)) ell := by
    intro u v h
    obtain ⟨t, ht, he⟩ := h
    obtain ⟨p, hp⟩ := hpaths t ht u v he
    refine ⟨p, ?_⟩
    simpa only [← he, hL t ht, hP t ht] using hp
  let S : PathSystem H G f L P :=
    { injective := hf
      path h := Classical.choose (hex h)
      isPath h := (Classical.choose_spec (hex h)).1
      internal_mem := by
        intro u v h x hx hxu hxv
        exact (Classical.choose_spec (hex h)).2.2.1 x hx hxu hxv
      footprint h := (Classical.choose_spec (hex h)).2.2.2 }
  have hneL : ∀ e ∈ H.edgeFinset, (L e).Nonempty := by
    intro e he
    rw [hkeys] at he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    rw [hL t ht]
    exact hnonempty t ht
  have hszL : ∀ e ∈ H.edgeFinset, (L e).card ≤ s := by
    intro e he
    rw [hkeys] at he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    rw [hL t ht]
    exact hsize t ht
  have hclL : ∀ x : V, (H.edgeFinset.filter (fun e => x ∈ L e)).card ≤ M := by
    intro x
    have hsub : H.edgeFinset.filter (fun e => x ∈ L e) ⊆
        (stored.filter (fun t => x ∈ labels t)).image key := by
      intro e he
      obtain ⟨he, hx⟩ := Finset.mem_filter.mp he
      rw [hkeys] at he
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, by rwa [hL t ht] at hx⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hclass x))
  have hdisP : H.edgeSet.PairwiseDisjoint P := by
    intro e he d hd hne
    rw [show H.edgeSet = (stored.image key : Set (Sym2 A)) from edgeSet_tokenGraph _ _ _] at he hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd
    change Disjoint (P (key t)) (P (key u))
    rw [hP t ht, hP u hu]
    exact hdis ht hu (fun h => hne (congrArg key h))
  have d := S.hasDecomposition hM (fun h => (Classical.choose_spec (hex h)).2.1)
    hneL hszL hclL hdisP
  have hunion : H.edgeFinset.biUnion P = stored.biUnion resources := by
    rw [hkeys]
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨e, ⟨t, ht, rfl⟩, hz⟩
      exact ⟨t, ht, by rwa [hP t ht] at hz⟩
    · rintro ⟨t, ht, hz⟩
      exact ⟨key t, ⟨t, ht, rfl⟩, by rwa [hP t ht]⟩
  refine ⟨represented G H P, ?_, ?_⟩
  · rw [← coe_edgeFinset, S.edgeFinset_represented le_rfl, hunion]
  · simpa only [hkeys, Finset.card_image_of_injOn hi] using d

open scoped Classical in
/-- Convenient directed-path interface: only one orientation is supplied for
each stored token, with no role-separation assumption. -/
theorem stored_hasDecomposition_of_paths [Fintype A] [Fintype V]
    (stored : Finset T) (a b : T → A) (G : SimpleGraph V) (f : A → V)
    (labels : T → Finset V) (resources : T → Finset (Sym2 V))
    (path : ∀ t ∈ stored, G.Walk (f (a t)) (f (b t)))
    {ell s M : ℕ} (hf : Function.Injective f) (hM : 3 ≤ M)
    (hi : Set.InjOn (fun t => s(a t, b t)) (stored : Set T))
    (hne : ∀ t ∈ stored, a t ≠ b t)
    (hpaths : ∀ t (ht : t ∈ stored), IsTokenPath (path t ht) (labels t) (resources t) ell)
    (hnonempty : ∀ t ∈ stored, (labels t).Nonempty)
    (hsize : ∀ t ∈ stored, (labels t).card ≤ s)
    (hclass : ∀ x : V, (stored.filter (fun t => x ∈ labels t)).card ≤ M)
    (hdis : (stored : Set T).PairwiseDisjoint resources) :
    ∃ Q : SimpleGraph V, Q.edgeSet = (stored.biUnion resources : Set (Sym2 V)) ∧
      ColoredLift.HasDecomposition Q
        (stored.card / M + ell * (s + 2) * Fintype.card A * M) := by
  apply stored_hasDecomposition stored (fun t => s(a t, b t)) G f labels resources hf hM hi
    (fun t ht hd => hne t ht (Sym2.mk_isDiag_iff.mp hd))
    _ hnonempty hsize hclass hdis
  intro t ht u v he
  exact tokenPath_of_key (path t ht) (hpaths t ht) he


open scoped Classical in
/-- Direct original-vertex store interface with a literal finite terminal
support. Endpoint support is required only for currently stored tokens;
the terminal support and the store may both be empty. This is the interface
for an engine whose keys are `Sym2 V` rather than reindexed terminal keys. -/
theorem supported_store_hasDecomposition [Fintype V]
    (stored : Finset T) (terminals : Finset V) (a b : T → V) (G : SimpleGraph V)
    (labels : T → Finset V) (resources : T → Finset (Sym2 V))
    (path : ∀ t ∈ stored, G.Walk (a t) (b t))
    {ell s M : ℕ} (hM : 3 ≤ M)
    (hi : Set.InjOn (fun t => s(a t, b t)) (stored : Set T))
    (hne : ∀ t ∈ stored, a t ≠ b t)
    (hterm : ∀ t ∈ stored, a t ∈ terminals ∧ b t ∈ terminals)
    (hpaths : ∀ t (ht : t ∈ stored), IsTokenPath (path t ht) (labels t) (resources t) ell)
    (hnonempty : ∀ t ∈ stored, (labels t).Nonempty)
    (hsize : ∀ t ∈ stored, (labels t).card ≤ s)
    (hclass : ∀ x : V, (stored.filter (fun t => x ∈ labels t)).card ≤ M)
    (hdis : (stored : Set T).PairwiseDisjoint resources) :
    ∃ Q : SimpleGraph V, Q.edgeSet = (stored.biUnion resources : Set (Sym2 V)) ∧
      ColoredLift.HasDecomposition Q
        (stored.card / M + ell * (s + 2) * terminals.card * M) := by
  let a' : stored → terminals := fun t => ⟨a t.val, (hterm t.val t.property).1⟩
  let b' : stored → terminals := fun t => ⟨b t.val, (hterm t.val t.property).2⟩
  have hi' : Set.InjOn (fun t => s(a' t, b' t)) (↑(Finset.univ : Finset stored) : Set stored) := by
    intro t _ u _ he
    apply Subtype.ext
    apply hi t.property u.property
    have he' := congrArg (Sym2.map (Subtype.val : terminals → V)) he
    exact he'
  have hclass' : ∀ x : V,
      (Finset.univ.filter (fun t : stored => x ∈ labels t.val)).card ≤ M := by
    intro x
    rw [Finset.univ_eq_attach stored, Finset.filter_attach (fun t : T => x ∈ labels t) stored]
    simpa only [Finset.card_map, Finset.card_attach] using hclass x
  obtain ⟨Q, hQ, dQ⟩ := stored_hasDecomposition_of_paths
    (Finset.univ : Finset stored) a' b' G (Subtype.val : terminals → V)
    (fun t => labels t.val) (fun t => resources t.val) (fun t _ => path t.val t.property)
    Subtype.val_injective hM hi'
    (fun t _ h => hne t.val t.property (congrArg Subtype.val h))
    (fun t _ => hpaths t.val t.property)
    (fun t _ => hnonempty t.val t.property) (fun t _ => hsize t.val t.property)
    hclass' (fun t _ u _ hne' => hdis t.property u.property (fun h => hne' (Subtype.ext h)))
  refine ⟨Q, ?_, ?_⟩
  · rw [hQ]
    ext z
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, hz⟩
      exact ⟨t.val, t.property, hz⟩
    · rintro ⟨t, ht, hz⟩
      exact ⟨⟨t, ht⟩, hz⟩
  · simpa only [Finset.card_univ, Fintype.card_coe] using dQ

end TerminalCleanup
