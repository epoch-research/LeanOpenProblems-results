import FormalConjecturesUtil

/-! # Linear extremal numbers for finite forbidden graphs

For a finite forbidden graph with at least two edges, a linear upper bound on
its extremal number implies a positive linear asymptotic equivalent. The proof
uses bounded pattern pruning, rooted fans, and diagonalized cumulative degree
profiles, and assumes neither connectedness nor bipartiteness.

Main results:
* `Indep713All.density_tendsto_of_bigO` proves convergence of `ex(n,H) / n`
  for every finite forbidden graph with a linear upper bound, including the
  edgeless case.
* `Indep713All.linear_equivalent_of_bigO` proves `ex(n,H) ∼ c n` with `c ≥ 1/2`
  when `H` has at least two edges.
* `Indep713All.linear_power_valid_of_bigO` supplies the power-law statement
  with exponent exactly 1.

The fan construction pads leftover vertices in a spare petal, so it handles
isolated vertices of the forbidden graph without deleting them first.
-/

/- ## Indep713Pruning -/

/-
A finite-pattern pruning lemma for the rooted-fan argument.  Each occurrence is
represented by its finite set of outside-root vertices.  A bounded amount of
vertex deletion makes every pattern either absent or q-fold disjointly rich.
-/

open scoped Classical

namespace Indep713Pruning

variable {V P : Type*}

/-- A packing is a pairwise disjoint family of occurrences, all contained in
    the currently available vertex set. -/
def IsPacking (occ : Finset (Finset V)) (available : Finset V)
    (pack : Finset (Finset V)) : Prop :=
  pack ⊆ occ ∧ (∀ t ∈ pack, t ⊆ available) ∧
    ∀ s ∈ pack, ∀ t ∈ pack, s ≠ t → Disjoint s t

/-- An occurrence family has q pairwise disjoint copies. -/
def Rich (q : ℕ) (occ : Finset (Finset V)) (available : Finset V) : Prop :=
  ∃ pack, IsPacking occ available pack ∧ q ≤ pack.card

/-- An occurrence family has an occurrence on the available vertices. -/
def Alive (occ : Finset (Finset V)) (available : Finset V) : Prop :=
  ∃ t ∈ occ, t ⊆ available

lemma not_alive_of_subset {occ : Finset (Finset V)} {s t : Finset V}
    (hst : s ⊆ t) (h : ¬ Alive occ t) : ¬ Alive occ s := by
  rintro ⟨u, hu, hus⟩
  exact h ⟨u, hu, hus.trans hst⟩

/-- If there is no packing of q nonempty occurrences of size at most q, their
    maximum packing has fewer than q members, and its union hits every
    occurrence.  The hitting set therefore has at most (q-1)q vertices. -/
theorem small_hitting_set_of_not_rich
    (q : ℕ) (occ : Finset (Finset V)) (available : Finset V)
    (hnonempty : ∀ t ∈ occ, t.Nonempty)
    (hsize : ∀ t ∈ occ, t.card ≤ q)
    (hnot : ¬ Rich q occ available) :
    ∃ x : Finset V, x ⊆ available ∧ x.card ≤ (q - 1) * q ∧
      ¬ Alive occ (available \ x) := by
  classical
  let candidates := occ.powerset.filter (fun pack => IsPacking occ available pack)
  have hempty : (∅ : Finset (Finset V)) ∈ candidates := by
    change (∅ : Finset (Finset V)) ∈ occ.powerset.filter _
    exact Finset.mem_filter.mpr ⟨by simp, by simp [IsPacking]⟩
  obtain ⟨pack, hpack, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨_, hempty⟩
  have hp : IsPacking occ available pack := (Finset.mem_filter.mp hpack).2
  have hpcard : pack.card < q := by
    by_contra h
    exact hnot ⟨pack, hp, Nat.le_of_not_gt h⟩
  let x := pack.biUnion id
  have hxsub : x ⊆ available := by
    intro v hv
    obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.mp hv
    exact hp.2.1 t ht hvt
  have hxcard : x.card ≤ (q - 1) * q := by
    calc
      x.card ≤ pack.card * q := Finset.card_biUnion_le_card_mul _ _ _ (by
        intro t ht
        exact hsize t (hp.1 ht))
      _ ≤ (q - 1) * q := Nat.mul_le_mul_right q (by omega)
  refine ⟨x, hxsub, hxcard, ?_⟩
  rintro ⟨t, ht, htavail⟩
  have htx : Disjoint t x := Finset.disjoint_left.mpr (by
    intro v hvt hvx
    exact (Finset.mem_sdiff.mp (htavail hvt)).2 hvx)
  have hnotin : t ∉ pack := by
    intro htp
    obtain ⟨v, hvt⟩ := hnonempty t ht
    apply (Finset.disjoint_left.mp htx) hvt
    exact Finset.mem_biUnion.mpr ⟨t, htp, hvt⟩
  have hinsert : IsPacking occ available (insert t pack) := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ht
      · exact hp.1 hz
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact htavail.trans Finset.sdiff_subset
      · exact hp.2.1 z hz
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with haeq | hamem
      · rcases Finset.mem_insert.mp hb with hbeq | hbmem
        · exact (hab (haeq.trans hbeq.symm)).elim
        · rw [haeq]
          exact (Finset.disjoint_biUnion_right _ _ _).mp htx b hbmem
      · rcases Finset.mem_insert.mp hb with hbeq | hbmem
        · rw [hbeq]
          exact ((Finset.disjoint_biUnion_right _ _ _).mp htx a hamem).symm
        · exact hp.2.2 a hamem b hbmem hab
  have hic : insert t pack ∈ candidates := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr hinsert.1, hinsert⟩
  have := hmax (insert t pack) hic
  simp [hnotin] at this

/-- A q-packing has an occurrence disjoint from any set of fewer than q vertices. -/
theorem Rich.exists_disjoint (q : ℕ) {occ : Finset (Finset V)}
    {available avoid : Finset V} (hrich : Rich q occ available) (havoid : avoid.card < q) :
    ∃ t ∈ occ, t ⊆ available ∧ Disjoint t avoid := by
  classical
  obtain ⟨pack, hp, hcard⟩ := hrich
  have hex : ∃ t ∈ pack, Disjoint t avoid := by
    by_contra h
    have hhit : ∀ t : ↥pack, ∃ v : V, v ∈ t.val ∧ v ∈ avoid := by
      intro t
      apply Finset.not_disjoint_iff.mp
      intro hdis
      exact h ⟨t.val, t.property, hdis⟩
    choose g hg1 hg2 using hhit
    let f : ↥pack → ↥avoid := fun t => ⟨g t, hg2 t⟩
    have hinj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      by_contra hne
      have hdis := hp.2.2 a.val a.property b.val b.property hne
      have heq : g a = g b := congrArg Subtype.val hab
      exact (Finset.disjoint_left.mp hdis) (hg1 a) (heq ▸ hg1 b)
    have hle : pack.card ≤ avoid.card := Finset.card_le_card_of_injective hinj
    omega
  obtain ⟨t, ht, hdis⟩ := hex
  exact ⟨t, hp.1 ht, hp.2.1 t ht, hdis⟩

/-- Uniform pruning for any finite family of occurrence patterns.  The bound is
    independent of the size of the host vertex set. -/
theorem prune_patterns (q : ℕ) (patterns : Finset P)
    (occ : P → Finset (Finset V))
    (hnonempty : ∀ p ∈ patterns, ∀ t ∈ occ p, t.Nonempty)
    (hsize : ∀ p ∈ patterns, ∀ t ∈ occ p, t.card ≤ q)
    (available : Finset V) :
    ∃ remaining : Finset V, remaining ⊆ available ∧
      (available \ remaining).card ≤ patterns.card * ((q - 1) * q) ∧
      ∀ p ∈ patterns, ¬ Alive (occ p) remaining ∨ Rich q (occ p) remaining := by
  classical
  induction patterns using Finset.strongInduction generalizing available with
  | H patterns ih =>
    by_cases hgood : ∀ p ∈ patterns, ¬ Alive (occ p) available ∨ Rich q (occ p) available
    · exact ⟨available, (by intro x hx; exact hx), by simp, hgood⟩
    · push Not at hgood
      obtain ⟨p, hp, halive, hnrich⟩ := hgood
      obtain ⟨x, hxsub, hxcard, hxkill⟩ := small_hitting_set_of_not_rich q (occ p) available
        (hnonempty p hp) (hsize p hp) hnrich
      have herase : patterns.erase p ⊂ patterns := Finset.erase_ssubset hp
      have hnonempty' : ∀ r ∈ patterns.erase p, ∀ t ∈ occ r, t.Nonempty := by
        intro r hr
        exact hnonempty r (Finset.mem_of_mem_erase hr)
      have hsize' : ∀ r ∈ patterns.erase p, ∀ t ∈ occ r, t.card ≤ q := by
        intro r hr
        exact hsize r (Finset.mem_of_mem_erase hr)
      obtain ⟨remaining, hrem, hcost, hremgood⟩ :=
        ih (patterns.erase p) herase hnonempty' hsize' (available \ x)
      have hsubset : remaining ⊆ available := hrem.trans Finset.sdiff_subset
      refine ⟨remaining, hsubset, ?_, ?_⟩
      · have hsubset' : available \ remaining ⊆ x ∪ ((available \ x) \ remaining) := by
          intro v hv
          simp only [Finset.mem_sdiff, Finset.mem_union] at hv ⊢
          by_cases hvx : v ∈ x
          · exact Or.inl hvx
          · exact Or.inr ⟨⟨hv.1, hvx⟩, hv.2⟩
        have hcard : (patterns.erase p).card + 1 = patterns.card := by
          rw [Finset.card_erase_of_mem hp]
          have := Finset.card_pos.mpr ⟨p, hp⟩
          omega
        calc
          (available \ remaining).card ≤ (x ∪ ((available \ x) \ remaining)).card :=
            Finset.card_le_card hsubset'
          _ ≤ x.card + ((available \ x) \ remaining).card := Finset.card_union_le _ _
          _ ≤ (q - 1) * q + (patterns.erase p).card * ((q - 1) * q) :=
            Nat.add_le_add hxcard hcost
          _ = patterns.card * ((q - 1) * q) := by rw [← hcard, Nat.add_mul]; simp [Nat.add_comm]
      · intro r hr
        by_cases hrp : r = p
        · subst r
          exact Or.inl (not_alive_of_subset hrem hxkill)
        · exact hremgood r (Finset.mem_erase.mpr ⟨hrp, hr⟩)


end Indep713Pruning

/- ## Indep713Choice -/

/- Simultaneously select disjoint occurrences under a bounded total demand. -/


namespace Indep713Choice

variable {I V : Type*}

/-- Greedy selection: if each pattern can avoid every forbidden set of fewer
    than q vertices, and the total number of vertices demanded by the patterns
    is at most q, then one can choose disjoint occurrences for all patterns. -/
theorem select_disjoint (q : ℕ) (parts : Finset I) (size : I → ℕ)
    (occ : I → Finset (Finset V))
    (hpos : ∀ i ∈ parts, 0 < size i)
    (hsize : ∀ i ∈ parts, ∀ t ∈ occ i, t.card ≤ size i)
    (havoid : ∀ i ∈ parts, ∀ avoid : Finset V, avoid.card < q →
      ∃ t ∈ occ i, Disjoint t avoid)
    (hsum : (∑ i ∈ parts, size i) ≤ q) :
    ∃ choose : I → Finset V,
      (∀ i ∈ parts, choose i ∈ occ i) ∧
      (∀ i ∈ parts, ∀ j ∈ parts, i ≠ j → Disjoint (choose i) (choose j)) := by
  classical
  induction parts using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ∅, by simp, by simp⟩
  | @insert a s ha ih =>
    have hspos : ∀ i ∈ s, 0 < size i := fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    have hssize : ∀ i ∈ s, ∀ t ∈ occ i, t.card ≤ size i :=
      fun i hi => hsize i (Finset.mem_insert_of_mem hi)
    have hsavoid : ∀ i ∈ s, ∀ avoid : Finset V, avoid.card < q →
        ∃ t ∈ occ i, Disjoint t avoid :=
      fun i hi => havoid i (Finset.mem_insert_of_mem hi)
    have hsum' : size a + (∑ i ∈ s, size i) ≤ q := by
      simpa [Finset.sum_insert ha] using hsum
    have hsum_s : (∑ i ∈ s, size i) ≤ q := by omega
    obtain ⟨old, hold, hdis⟩ := ih hspos hssize hsavoid hsum_s
    let avoid := s.biUnion old
    have havoid_size : avoid.card < q := by
      have hv : avoid.card ≤ ∑ i ∈ s, size i :=
        (Finset.card_biUnion_le).trans (Finset.sum_le_sum (by
          intro i hi
          exact hssize i hi (old i) (hold i hi)))
      have ha_pos := hpos a (Finset.mem_insert_self a s)
      omega
    obtain ⟨t, ht, htd⟩ := havoid a (Finset.mem_insert_self a s) avoid havoid_size
    let new := Function.update old a t
    refine ⟨new, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with hia | his
      · subst i
        simpa [new] using ht
      · have hia : i ≠ a := by intro heq; subst i; exact ha his
        simpa [new, Function.update_of_ne hia] using hold i his
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with hia | his
      · subst i
        rcases Finset.mem_insert.mp hj with hja | hjs
        · subst j; exact (hij rfl).elim
        · have hja : j ≠ a := by intro heq; subst j; exact ha hjs
          have hd := (Finset.disjoint_biUnion_right t s old).mp htd j hjs
          simpa [new, Function.update_of_ne hja] using hd
      · have hia : i ≠ a := by intro heq; subst i; exact ha his
        rcases Finset.mem_insert.mp hj with hja | hjs
        · subst j
          have hd := ((Finset.disjoint_biUnion_right t s old).mp htd i his).symm
          simpa [new, Function.update_of_ne hia] using hd
        · have hja : j ≠ a := by intro heq; subst j; exact ha hjs
          simpa [new, Function.update_of_ne hia, Function.update_of_ne hja] using
            hdis i his j hjs hij


end Indep713Choice

/- ## Indep713Fans -/

/-
Rooted fans and bounded pruning for arbitrary finite forbidden graphs.  We use
all nonempty petal fibers as patterns; this is a finite superset of the usual
connected-component patterns and avoids assuming the forbidden graph connected.
-/

open Filter SimpleGraph

namespace Indep713Fans

variable {W R V I : Type*}

/-- Forget which petal an outside vertex came from. -/
def collapse : R ⊕ (I × V) → R ⊕ V
  | .inl a => .inl a
  | .inr (_, v) => .inr v

/-- Two outside vertices must lie in the same petal to be adjacent. -/
def Compatible : R ⊕ (I × V) → R ⊕ (I × V) → Prop
  | .inl _, _ => True
  | _, .inl _ => True
  | .inr (i, _), .inr (j, _) => i = j

/-- Glue a family of copies of a graph together on its root; there are no
    edges between distinct petals. -/
def fan (B : SimpleGraph (R ⊕ V)) (I : Type*) : SimpleGraph (R ⊕ (I × V)) where
  Adj x y := B.Adj (collapse x) (collapse y) ∧ Compatible x y
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    cases x with
    | inl a => cases y <;> trivial
    | inr xv =>
      cases xv with
      | mk i v =>
        cases y with
        | inl b => trivial
        | inr yv =>
          cases yv with
          | mk j w => exact h.2.symm⟩
  loopless := ⟨by intro x h; exact B.irrefl h.1⟩

@[simp] lemma fan_adj_root_root (B : SimpleGraph (R ⊕ V)) (a b : R) :
    (fan B I).Adj (.inl a) (.inl b) ↔ B.Adj (.inl a) (.inl b) := by
  simp [fan, collapse, Compatible]

@[simp] lemma fan_adj_root_petal (B : SimpleGraph (R ⊕ V)) (a : R) (i : I) (v : V) :
    (fan B I).Adj (.inl a) (.inr (i, v)) ↔ B.Adj (.inl a) (.inr v) := by
  simp [fan, collapse, Compatible]

@[simp] lemma fan_adj_petal_root (B : SimpleGraph (R ⊕ V)) (a : R) (i : I) (v : V) :
    (fan B I).Adj (.inr (i, v)) (.inl a) ↔ B.Adj (.inr v) (.inl a) := by
  simp [fan, collapse, Compatible]

@[simp] lemma fan_adj_petal_petal (B : SimpleGraph (R ⊕ V)) (i j : I) (v w : V) :
    (fan B I).Adj (.inr (i, v)) (.inr (j, w)) ↔
      B.Adj (.inr v) (.inr w) ∧ i = j := by
  rfl

/-- Restrict the outside of a rooted graph to a finite set, keeping all roots. -/
def restrictOutside (B : SimpleGraph (R ⊕ V)) (s : Finset V) : SimpleGraph (R ⊕ ↥s) :=
  B.comap (Sum.map id Subtype.val)

@[simp] lemma restrictOutside_adj_root_root (B : SimpleGraph (R ⊕ V)) (s : Finset V) (a b : R) :
    (restrictOutside B s).Adj (.inl a) (.inl b) ↔ B.Adj (.inl a) (.inl b) := Iff.rfl

@[simp] lemma restrictOutside_adj_root_petal (B : SimpleGraph (R ⊕ V)) (s : Finset V)
    (a : R) (v : ↥s) :
    (restrictOutside B s).Adj (.inl a) (.inr v) ↔ B.Adj (.inl a) (.inr v.val) := Iff.rfl

@[simp] lemma restrictOutside_adj_petal_petal (B : SimpleGraph (R ⊕ V)) (s : Finset V)
    (v w : ↥s) :
    (restrictOutside B s).Adj (.inr v) (.inr w) ↔ B.Adj (.inr v.val) (.inr w.val) := Iff.rfl

/-- Root assignments and a nonempty set of source vertices to place in a petal.
    Allowing all subsets, not only connected components, is useful: the
    preimage of a single petal is one such subset and distinct petal fibers
    have no edges between them. -/
abbrev Pattern (W R : Type*) := (W → Option R) × Finset W

/-- `t` is the set of outside vertices of an injective occurrence of the
    source set `C`, preserving its internal edges and edges to assigned roots. -/
def Occurrence [Fintype W] (H : SimpleGraph W) (B : SimpleGraph (R ⊕ V))
    (p : Pattern W R) (t : Finset V) : Prop :=
  p.2.Nonempty ∧ (∀ w ∈ p.2, p.1 w = none) ∧
    ∃ g : ↥p.2 → V, Function.Injective g ∧ t = Finset.univ.image g ∧
      (∀ x y : ↥p.2, H.Adj x.val y.val → B.Adj (.inr (g x)) (.inr (g y))) ∧
      (∀ (x : ↥p.2) (u : W) (a : R), p.1 u = some a → H.Adj u x.val →
        B.Adj (.inl a) (.inr (g x)))

/-- All outside-vertex supports of a rooted pattern in the host graph. -/
noncomputable def occurrences [Fintype W] [Fintype V] (H : SimpleGraph W) (B : SimpleGraph (R ⊕ V))
    (p : Pattern W R) : Finset (Finset V) :=
  Finset.univ.filter (Occurrence H B p)

lemma mem_occurrences [Fintype W] [Fintype V] {H : SimpleGraph W} {B : SimpleGraph (R ⊕ V)}
    {p : Pattern W R} {t : Finset V} : t ∈ occurrences H B p ↔ Occurrence H B p t := by
  simp [occurrences]

lemma occurrence_nonempty [Fintype W] [Fintype V] {H : SimpleGraph W}
    {B : SimpleGraph (R ⊕ V)} {p : Pattern W R} {t : Finset V}
    (ht : t ∈ occurrences H B p) : t.Nonempty := by
  obtain ⟨hC, _, g, _, rfl, _, _⟩ := mem_occurrences.mp ht
  obtain ⟨w, hw⟩ := hC
  exact ⟨g ⟨w, hw⟩, Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩⟩

lemma occurrence_card [Fintype W] [Fintype V] {H : SimpleGraph W}
    {B : SimpleGraph (R ⊕ V)} {p : Pattern W R} {t : Finset V}
    (ht : t ∈ occurrences H B p) : t.card = p.2.card := by
  obtain ⟨_, _, g, hg, rfl, _, _⟩ := mem_occurrences.mp ht
  rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_coe]

lemma occurrence_card_le [Fintype W] [Fintype V] {H : SimpleGraph W}
    {B : SimpleGraph (R ⊕ V)} {p : Pattern W R} {t : Finset V}
    (ht : t ∈ occurrences H B p) : t.card ≤ Fintype.card W := by
  rw [occurrence_card ht]
  exact Finset.card_le_univ p.2

/-- All occurrences of all patterns are either absent or q-fold disjointly rich. -/
def Stable [Fintype W] [Fintype V] (H : SimpleGraph W) (B : SimpleGraph (R ⊕ V))
    (s : Finset V) : Prop :=
  ∀ p : Pattern W R,
    ¬ Indep713Pruning.Alive (occurrences H B p) s ∨
      Indep713Pruning.Rich (Fintype.card W) (occurrences H B p) s

/-- After deleting at most a constant depending only on the size of H and the
    root, every rooted subset pattern is stable. -/
theorem exists_stable_pruning [Fintype W] [Fintype R] [Fintype V]
    (H : SimpleGraph W) (B : SimpleGraph (R ⊕ V)) (s : Finset V) :
    ∃ remaining : Finset V, remaining ⊆ s ∧
      (s \ remaining).card ≤
        (((Fintype.card R + 1) ^ Fintype.card W) * (2 ^ Fintype.card W)) *
          ((Fintype.card W - 1) * Fintype.card W) ∧
      Stable H B remaining := by
  classical
  obtain ⟨remaining, hsub, hcost, hstable⟩ :=
    Indep713Pruning.prune_patterns (Fintype.card W) (Finset.univ : Finset (Pattern W R))
      (occurrences H B) (by intro p _ t ht; exact occurrence_nonempty ht)
      (by intro p _ t ht; exact occurrence_card_le ht) s
  refine ⟨remaining, hsub, ?_, ?_⟩
  · convert hcost using 1
    simp [Pattern, Fintype.card_prod, Fintype.card_option,
      Fintype.card_finset]
  · intro p
    exact hstable p (Finset.mem_univ p)


/-- The root coordinate, if any, of a vertex in a fan. -/
def rootCoord : R ⊕ (I × V) → Option R
  | .inl a => some a
  | .inr _ => none

/-- The petal label, if any, of a vertex in a fan. -/
def petalCoord : R ⊕ (I × V) → Option I
  | .inl _ => none
  | .inr (i, _) => some i

/-- The source vertices placed in one particular petal by a map. -/
noncomputable def fiber [Fintype W] (f : W → R ⊕ (I × V)) (i : Option I) : Finset W :=
  Finset.univ.filter (fun w => petalCoord (f w) = i)

/-- The petal labels actually used by a finite source. -/
noncomputable def labels [Fintype W] (f : W → R ⊕ (I × V)) : Finset (Option I) :=
  (Finset.univ.image (fun w => petalCoord (f w))).erase none

lemma mem_fiber [Fintype W] (f : W → R ⊕ (I × V)) (w : W) (i : Option I) :
    w ∈ fiber f i ↔ petalCoord (f w) = i := by simp [fiber]

lemma mem_labels [Fintype W] (f : W → R ⊕ (I × V)) (i : Option I) :
    i ∈ labels f ↔ i ≠ none ∧ ∃ w, petalCoord (f w) = i := by
  simp [labels, eq_comm]

lemma label_of_petal [Fintype W] (f : W → R ⊕ (I × V)) (w : W) (i : I) (v : V)
    (hw : f w = .inr (i, v)) : some i ∈ labels f := by
  apply (mem_labels f (some i)).mpr
  exact ⟨by simp, ⟨w, by simp [hw, petalCoord]⟩⟩

lemma fiber_nonempty [Fintype W] (f : W → R ⊕ (I × V)) {i : Option I}
    (hi : i ∈ labels f) : (fiber f i).Nonempty := by
  obtain ⟨_, w, hw⟩ := (mem_labels f i).mp hi
  exact ⟨w, (mem_fiber f w i).mpr hw⟩

lemma fibers_pairwise_disjoint [Fintype W] (f : W → R ⊕ (I × V)) :
    (↑(labels f) : Set (Option I)).PairwiseDisjoint (fiber f) := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro w hwi hwj
  exact hij ((mem_fiber f w i).mp hwi |>.symm.trans ((mem_fiber f w j).mp hwj))

lemma sum_fiber_card_le [Fintype W] (f : W → R ⊕ (I × V)) :
    (∑ i ∈ labels f, (fiber f i).card) ≤ Fintype.card W := by
  rw [← Finset.card_biUnion (fibers_pairwise_disjoint f)]
  exact Finset.card_le_univ _

lemma rootCoord_some_iff (x : R ⊕ (I × V)) (a : R) :
    rootCoord x = some a ↔ x = .inl a := by
  cases x <;> simp [rootCoord]

lemma fiber_some_has_value [Fintype W] (f : W → R ⊕ (I × V)) (i : I)
    (w : ↥(fiber f (some i))) : ∃ v : V, f w.val = .inr (i, v) := by
  have h := (mem_fiber f w.val (some i)).mp w.property
  cases hx : f w.val with
  | inl a => simp [hx, petalCoord] at h
  | inr pair =>
    obtain ⟨j, v⟩ := pair
    have hji : j = i := by simpa [hx, petalCoord] using h
    subst j
    exact ⟨v, rfl⟩

/-- Every nonempty petal fiber of a forbidden copy in a fan provides an
    occurrence of the corresponding rooted pattern in the original graph. -/
lemma fiber_occurrence_alive [Fintype W] [Fintype V] (H : SimpleGraph W)
    (B : SimpleGraph (R ⊕ V)) (s : Finset V)
    (f : H.Copy (fan (restrictOutside B s) I))
    {i : Option I} (hi : i ∈ labels f) :
    Indep713Pruning.Alive (occurrences H B (rootCoord ∘ f, fiber f i)) s := by
  classical
  have hine : i ≠ none := (mem_labels f i).mp hi |>.1
  cases i with
  | none => exact (hine rfl).elim
  | some j =>
    let orig (w : ↥(fiber f (some j))) : ↥s :=
      Classical.choose (fiber_some_has_value f j w)
    have horig (w : ↥(fiber f (some j))) :
        f w.val = .inr (j, orig w) := Classical.choose_spec (fiber_some_has_value f j w)
    let g (w : ↥(fiber f (some j))) : V := (orig w).val
    have hginj : Function.Injective g := by
      intro x y hxy
      have hval : orig x = orig y := Subtype.ext hxy
      apply Subtype.ext
      apply f.injective
      change f x.val = f y.val
      rw [horig x, horig y, hval]
    let t := Finset.univ.image g
    refine ⟨t, mem_occurrences.mpr ?_, ?_⟩
    · refine ⟨fiber_nonempty f hi, ?_, g, hginj, rfl, ?_, ?_⟩
      · intro w hw
        have h := horig ⟨w, hw⟩
        simp [h, rootCoord]
      · intro x y hxy
        have h := f.toHom.map_adj hxy
        change (fan (restrictOutside B s) I).Adj (f x.val) (f y.val) at h
        rw [horig x, horig y] at h
        exact (fan_adj_petal_petal _ _ _ _ _).mp h |>.1
      · intro x u a hroot hux
        have hfu : f u = .inl a := (rootCoord_some_iff (f u) a).mp hroot
        have h := f.toHom.map_adj hux
        change (fan (restrictOutside B s) I).Adj (f u) (f x.val) at h
        rw [hfu, horig x] at h
        exact (fan_adj_root_petal (restrictOutside B s) a j (orig x)).mp h
    · intro v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
      exact (orig x).property



/-- Stable patterns allow simultaneous replacement of all used petal fibers
    by pairwise vertex-disjoint occurrences inside one original petal. -/
lemma select_fiber_supports [Fintype W] [Fintype V] (H : SimpleGraph W)
    (B : SimpleGraph (R ⊕ V)) (s : Finset V) (hstable : Stable H B s)
    (f : H.Copy (fan (restrictOutside B s) I)) :
    ∃ choose : Option I → Finset V,
      (∀ i ∈ labels f, Occurrence H B (rootCoord ∘ f, fiber f i) (choose i) ∧
        choose i ⊆ s) ∧
      (∀ i ∈ labels f, ∀ j ∈ labels f, i ≠ j → Disjoint (choose i) (choose j)) := by
  classical
  let occ (i : Option I) : Finset (Finset V) :=
    (occurrences H B (rootCoord ∘ f, fiber f i)).filter (fun t => t ⊆ s)
  have hrich : ∀ i ∈ labels f,
      Indep713Pruning.Rich (Fintype.card W) (occurrences H B (rootCoord ∘ f, fiber f i)) s := by
    intro i hi
    rcases hstable (rootCoord ∘ f, fiber f i) with hnone | hrich
    · exact (hnone (fiber_occurrence_alive H B s f hi)).elim
    · exact hrich
  obtain ⟨choose, hchoose, hdis⟩ := Indep713Choice.select_disjoint
    (Fintype.card W) (labels f) (fun i => (fiber f i).card) occ
    (by
      intro i hi
      exact Finset.card_pos.mpr (fiber_nonempty f hi))
    (by
      intro i hi t ht
      have ht' : t ∈ occurrences H B (rootCoord ∘ f, fiber f i) :=
        (Finset.mem_filter.mp ht).1
      exact (occurrence_card ht').le)
    (by
      intro i hi avoid hav
      obtain ⟨t, ht, hts, htd⟩ := Indep713Pruning.Rich.exists_disjoint _ (hrich i hi) hav
      exact ⟨t, Finset.mem_filter.mpr ⟨ht, hts⟩, htd⟩)
    (sum_fiber_card_le f)
  refine ⟨choose, ?_, hdis⟩
  intro i hi
  have ht := Finset.mem_filter.mp (hchoose i hi)
  exact ⟨mem_occurrences.mp ht.1, ht.2⟩



/-- A copy in a stable fan can be relocated into the single original graph. -/
theorem copy_back_of_stable [Fintype W] [Fintype V] (H : SimpleGraph W)
    (B : SimpleGraph (R ⊕ V)) (s : Finset V) (hstable : Stable H B s)
    (f : H.Copy (fan (restrictOutside B s) I)) : Nonempty (H.Copy B) := by
  classical
  obtain ⟨chosen, hchosen, hdis⟩ := select_fiber_supports H B s hstable f
  have hmaps : ∀ i : ↥(labels f), ∃ g : ↥(fiber f i.val) → V,
      Function.Injective g ∧ chosen i.val = Finset.univ.image g ∧
      (∀ x y : ↥(fiber f i.val), H.Adj x.val y.val → B.Adj (.inr (g x)) (.inr (g y))) ∧
      (∀ (x : ↥(fiber f i.val)) (u : W) (a : R), (rootCoord ∘ f) u = some a →
        H.Adj u x.val → B.Adj (.inl a) (.inr (g x))) := by
    intro i
    obtain ⟨_, _, g, hg, himage, hadj, hroot⟩ := (hchosen i.val i.property).1
    exact ⟨g, hg, himage, hadj, hroot⟩
  choose g hginj himage hgadj hgroot using hmaps
  let out (i : Option I) (hi : i ∈ labels f) (w : W) (hw : w ∈ fiber f i) : V :=
    g ⟨i, hi⟩ ⟨w, hw⟩
  have hout_mem (i : Option I) (hi : i ∈ labels f) (w : W) (hw : w ∈ fiber f i) :
      out i hi w hw ∈ chosen i := by
    rw [himage ⟨i, hi⟩]
    exact Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩
  let put (w : W) : R ⊕ V :=
    match hfw : f w with
    | .inl a => .inl a
    | .inr (i, v) => .inr (out (some i) (label_of_petal f w i v hfw) w
        ((mem_fiber f w (some i)).mpr (by simp [hfw, petalCoord])))
  have put_root (w : W) (a : R) (hw : f w = .inl a) : put w = .inl a := by
    dsimp [put]
    split <;> simp_all
  have put_petal (w : W) (i : I) (v : ↥s) (hw : f w = .inr (i, v))
      (hi : some i ∈ labels f) (hwi : w ∈ fiber f (some i)) :
      put w = .inr (out (some i) hi w hwi) := by
    dsimp [put]
    split <;> simp_all
  have hputinj : Function.Injective put := by
    intro x y heq
    cases hx : f x with
    | inl a =>
      cases hy : f y with
      | inl b =>
        rw [put_root x a hx, put_root y b hy] at heq
        have hab : a = b := Sum.inl.inj heq
        apply f.injective
        change f x = f y
        rw [hx, hy, hab]
      | inr ypair =>
        obtain ⟨j, v⟩ := ypair
        have hj : some j ∈ labels f := label_of_petal f y j v hy
        have hyj : y ∈ fiber f (some j) := (mem_fiber f y _).mpr (by simp [hy, petalCoord])
        rw [put_root x a hx, put_petal y j v hy hj hyj] at heq
        contradiction
    | inr xpair =>
      obtain ⟨i, u⟩ := xpair
      have hi : some i ∈ labels f := label_of_petal f x i u hx
      have hxi : x ∈ fiber f (some i) := (mem_fiber f x _).mpr (by simp [hx, petalCoord])
      cases hy : f y with
      | inl b =>
        rw [put_petal x i u hx hi hxi, put_root y b hy] at heq
        contradiction
      | inr ypair =>
        obtain ⟨j, v⟩ := ypair
        have hj : some j ∈ labels f := label_of_petal f y j v hy
        have hyj : y ∈ fiber f (some j) := (mem_fiber f y _).mpr (by simp [hy, petalCoord])
        rw [put_petal x i u hx hi hxi, put_petal y j v hy hj hyj] at heq
        have hv : out (some i) hi x hxi = out (some j) hj y hyj := Sum.inr.inj heq
        by_cases hij : i = j
        · subst j
          have hsub : (⟨x, hxi⟩ : ↥(fiber f (some i))) = ⟨y, hyj⟩ :=
            hginj ⟨some i, hi⟩ hv
          exact congrArg Subtype.val hsub
        · have hne : some i ≠ some j := by simpa using hij
          have hD := hdis (some i) hi (some j) hj hne
          have hmemx := hout_mem (some i) hi x hxi
          have hmemy := hout_mem (some j) hj y hyj
          exact (((Finset.disjoint_left.mp hD) hmemx) (hv ▸ hmemy)).elim
  have hputadj : ∀ {x y}, H.Adj x y → B.Adj (put x) (put y) := by
    intro x y hxy
    have hfadj := f.toHom.map_adj hxy
    change (fan (restrictOutside B s) I).Adj (f x) (f y) at hfadj
    cases hx : f x with
    | inl a =>
      cases hy : f y with
      | inl b =>
        rw [hx, hy] at hfadj
        rw [put_root x a hx, put_root y b hy]
        exact (fan_adj_root_root (restrictOutside B s) a b).mp hfadj
      | inr ypair =>
        obtain ⟨j, v⟩ := ypair
        have hj : some j ∈ labels f := label_of_petal f y j v hy
        have hyj : y ∈ fiber f (some j) := (mem_fiber f y _).mpr (by simp [hy, petalCoord])
        rw [put_root x a hx, put_petal y j v hy hj hyj]
        have hroot : (rootCoord ∘ f) x = some a := by simp [hx, rootCoord]
        exact hgroot ⟨some j, hj⟩ ⟨y, hyj⟩ x a hroot hxy
    | inr xpair =>
      obtain ⟨i, u⟩ := xpair
      have hi : some i ∈ labels f := label_of_petal f x i u hx
      have hxi : x ∈ fiber f (some i) := (mem_fiber f x _).mpr (by simp [hx, petalCoord])
      cases hy : f y with
      | inl b =>
        rw [put_petal x i u hx hi hxi, put_root y b hy]
        have hroot : (rootCoord ∘ f) y = some b := by simp [hy, rootCoord]
        exact (hgroot ⟨some i, hi⟩ ⟨x, hxi⟩ y b hroot hxy.symm).symm
      | inr ypair =>
        obtain ⟨j, v⟩ := ypair
        have hj : some j ∈ labels f := label_of_petal f y j v hy
        have hyj : y ∈ fiber f (some j) := (mem_fiber f y _).mpr (by simp [hy, petalCoord])
        rw [hx, hy] at hfadj
        have hij : i = j := ((fan_adj_petal_petal (restrictOutside B s) i j u v).mp hfadj).2
        subst j
        rw [put_petal x i u hx hi hxi, put_petal y i v hy hj hyj]
        exact hgadj ⟨some i, hi⟩ ⟨x, hxi⟩ ⟨y, hyj⟩ hxy
  let hom : H →g B := ⟨put, hputadj⟩
  exact ⟨hom.toCopy hputinj⟩

/-- Pruned rooted fans of an H-free graph remain H-free, for any index type. -/
theorem free_fan_of_stable [Fintype W] [Fintype V] (H : SimpleGraph W)
    (B : SimpleGraph (R ⊕ V)) (s : Finset V) (hstable : Stable H B s)
    (hfree : H.Free B) (I : Type*) : H.Free (fan (restrictOutside B s) I) := by
  rintro ⟨f⟩
  exact hfree (copy_back_of_stable H B s hstable f)

/-- Uniform bounded pruning to a rooted graph whose arbitrary fans are H-free. -/
theorem exists_fan_safe_pruning [Fintype W] [Fintype R] [Fintype V]
    (H : SimpleGraph W) (B : SimpleGraph (R ⊕ V)) (s : Finset V) (hfree : H.Free B) :
    ∃ remaining : Finset V, remaining ⊆ s ∧
      (s \ remaining).card ≤
        (((Fintype.card R + 1) ^ Fintype.card W) * (2 ^ Fintype.card W)) *
          ((Fintype.card W - 1) * Fintype.card W) ∧
      ∀ I : Type*, H.Free (fan (restrictOutside B remaining) I) := by
  obtain ⟨remaining, hsub, hcost, hstable⟩ := exists_stable_pruning H B s
  exact ⟨remaining, hsub, hcost, fun I => free_fan_of_stable H B remaining hstable hfree I⟩



end Indep713Fans

/- ## Indep713FanEdges -/

/- Edge counts for rooted fans, and a linear extremal lower bound from a
fan-safe rooted template. -/

open Filter SimpleGraph

namespace Indep713FanEdges

variable {R V I : Type*}
open Indep713Fans

/-- The canonical embedding of a single copy into its fan. -/
def petalEmbedding (B : SimpleGraph (R ⊕ V)) (i : I) : B ↪g fan B I where
  toFun := Sum.elim Sum.inl (fun v => Sum.inr (i, v))
  inj' := by
    intro x y h
    cases x <;> cases y <;> simp_all
  map_rel_iff' := by
    intro x y
    change (fan B I).Adj (Sum.elim Sum.inl (fun v => Sum.inr (i, v)) x)
      (Sum.elim Sum.inl (fun v => Sum.inr (i, v)) y) ↔ B.Adj x y
    cases x with
    | inl a => cases y <;> simp [fan, collapse, Compatible]
    | inr a => cases y <;> simp [fan, collapse, Compatible]

@[simp] lemma petalEmbedding_inl (B : SimpleGraph (R ⊕ V)) (i : I) (a : R) :
    petalEmbedding B i (.inl a) = .inl a := rfl
@[simp] lemma petalEmbedding_inr (B : SimpleGraph (R ⊕ V)) (i : I) (v : V) :
    petalEmbedding B i (.inr v) = .inr (i, v) := rfl

/-- The edges with at least one outside endpoint are replicated in every petal. -/
noncomputable def outsideEdges [Fintype R] [Fintype V] (B : SimpleGraph (R ⊕ V)) :
    Finset (Sym2 (R ⊕ V)) :=
  B.edgeFinset.filter (fun e => ∃ v : V, Sum.inr v ∈ e)

lemma outsideEdges_subset [Fintype R] [Fintype V] (B : SimpleGraph (R ⊕ V)) :
    outsideEdges B ⊆ B.edgeFinset := Finset.filter_subset _ _

/-- Each outside edge in each petal gives a distinct edge of the fan. -/
noncomputable def fanEdge [Fintype R] [Fintype V] (B : SimpleGraph (R ⊕ V))
    (p : I × ↥(outsideEdges B)) : (fan B I).edgeSet :=
  (petalEmbedding B p.1).toCopy.mapEdgeSet
    ⟨p.2.val, mem_edgeFinset.mp ((outsideEdges_subset B) p.2.property)⟩

lemma fanEdge_injective [Fintype R] [Fintype V] (B : SimpleGraph (R ⊕ V)) :
    Function.Injective (fanEdge (I := I) B) := by
  classical
  intro ⟨i, e⟩ ⟨j, d⟩ heq
  obtain ⟨v, hv⟩ := (Finset.mem_filter.mp e.property).2
  have hm : Sym2.map (petalEmbedding B i) e.val = Sym2.map (petalEmbedding B j) d.val := by
    exact congrArg Subtype.val heq
  have hvin : (Sum.inr (i, v) : R ⊕ (I × V)) ∈ Sym2.map (petalEmbedding B j) d.val := by
    rw [← hm]
    apply Sym2.mem_map.mpr
    exact ⟨.inr v, hv, by simp⟩
  obtain ⟨w, _, hw⟩ := Sym2.mem_map.mp hvin
  have hij : i = j := by
    cases w with
    | inl a => simp at hw
    | inr z =>
      simp only [petalEmbedding_inr, Sum.inr.injEq, Prod.mk.injEq] at hw
      exact hw.1.symm
  subst j
  have hed : (⟨e.val, mem_edgeFinset.mp ((outsideEdges_subset B) e.property)⟩ : B.edgeSet) =
      ⟨d.val, mem_edgeFinset.mp ((outsideEdges_subset B) d.property)⟩ := by
    apply (petalEmbedding B i).toCopy.mapEdgeSet.injective
    exact heq
  have hval : e.val = d.val := congrArg (fun x : B.edgeSet => x.val) hed
  have hed' : e = d := Subtype.ext hval
  simp [hed']

/-- The linear-in-the-number-of-petals part of the fan edge count. -/
theorem outside_edges_mul_le_fan [Fintype R] [Fintype V] [Fintype I]
    (B : SimpleGraph (R ⊕ V)) :
    Fintype.card I * (outsideEdges B).card ≤ (fan B I).edgeFinset.card := by
  classical
  have h := Fintype.card_le_of_injective (fanEdge (I := I) B) (fanEdge_injective B)
  simpa [Fintype.card_prod, Fintype.card_coe, edgeFinset_card] using h

/-- At most `choose(|R|,2)` edges can be lost by ignoring root-root edges. -/
theorem edge_card_le_outside_add_roots [Fintype R] [Fintype V]
    (B : SimpleGraph (R ⊕ V)) :
    B.edgeFinset.card ≤ (outsideEdges B).card + (Fintype.card R).choose 2 := by
  classical
  let roots : Finset (R ⊕ V) := Finset.univ.image Sum.inl
  have hrootcard : roots.card = Fintype.card R := by
    simp [roots, Finset.card_image_of_injective _ Sum.inl_injective]
  have hpred (e : Sym2 (R ⊕ V)) :
      (¬ ∃ v : V, Sum.inr v ∈ e) ↔ e.toFinset ⊆ roots := by
    constructor
    · intro h z hz
      cases z with
      | inl a => simp [roots]
      | inr v => exact (h ⟨v, Sym2.mem_toFinset.mp hz⟩).elim
    · intro h ⟨v, hv⟩
      have hz := h (Sym2.mem_toFinset.mpr hv)
      simp [roots] at hz
  have heq : (B.edgeFinset.filter (fun e => ¬ ∃ v : V, Sum.inr v ∈ e)).card =
      (B.induce (↑roots : Set (R ⊕ V))).edgeFinset.card := by
    rw [← card_filter_edgeFinset_toFinset_subset roots]
    congr 1
    exact Finset.filter_congr (fun e _ => hpred e)
  have hbound : (B.edgeFinset.filter (fun e => ¬ ∃ v : V, Sum.inr v ∈ e)).card ≤
      (Fintype.card R).choose 2 := by
    rw [heq]
    have hb := card_edgeFinset_le_card_choose_two (G := B.induce (↑roots : Set (R ⊕ V)))
    simpa [Fintype.card_coe, hrootcard] using hb
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := B.edgeFinset) (fun e => ∃ v : V, Sum.inr v ∈ e)
  change (outsideEdges B).card +
    (B.edgeFinset.filter (fun e => ¬ ∃ v : V, Sum.inr v ∈ e)).card = _ at hpartition
  omega

/-- A convenient lower bound needing only the original template edge count and
    root size, rather than an exact root-edge count. -/
theorem template_edges_mul_le_fan [Fintype R] [Fintype V] [Fintype I]
    (B : SimpleGraph (R ⊕ V)) :
    Fintype.card I * (B.edgeFinset.card - (Fintype.card R).choose 2) ≤
      (fan B I).edgeFinset.card := by
  have h := edge_card_le_outside_add_roots B
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr h)).trans (outside_edges_mul_le_fan B)


/-- Injectively rename the labels of a fan. -/
def renameFan {J : Type*} (B : SimpleGraph (R ⊕ V)) (e : I ↪ J) :
    fan B I ↪g fan B J where
  toFun := Sum.map id (Prod.map e id)
  inj' := by
    intro x y h
    cases x <;> cases y <;> simp_all [Prod.ext_iff, e.injective.eq_iff]
  map_rel_iff' := by
    intro x y
    change (fan B J).Adj (Sum.map id (Prod.map e id) x)
      (Sum.map id (Prod.map e id) y) ↔ (fan B I).Adj x y
    cases x with
    | inl a => cases y <;> simp [fan, collapse, Compatible]
    | inr x =>
      obtain ⟨i, v⟩ := x
      cases y with
      | inl b => simp [fan, collapse, Compatible]
      | inr y =>
        obtain ⟨j, w⟩ := y
        simp [fan, collapse, Compatible, e.injective.eq_iff]

/-- A fan padded by at most one petal's worth of isolated vertices embeds as a
    (not necessarily induced) subgraph of a fan with one additional petal.
    This also works when the forbidden graph has isolated vertices. -/
def paddedCopy (B : SimpleGraph (R ⊕ V)) {T : Type*} (e : T ↪ V) :
    ((fan B I) ⊕g (⊥ : SimpleGraph T)).Copy (fan B (Option I)) := by
  let ei : I ↪ Option I := ⟨some, Option.some_injective I⟩
  let rename : fan B I ↪g fan B (Option I) := renameFan B ei
  let f : (R ⊕ (I × V)) ⊕ T → R ⊕ (Option I × V) :=
    Sum.elim rename (fun t => .inr (none, e t))
  have hf_inj : Function.Injective f := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hxy : rename x = rename y := h
        exact congrArg Sum.inl (rename.injective hxy)
      | inr y =>
        cases x with
        | inl a =>
          change (Sum.inl a : R ⊕ (Option I × V)) = .inr (none, e y) at h
          cases h
        | inr p =>
          obtain ⟨i, v⟩ := p
          simp [f, rename, renameFan, ei] at h
    | inr x =>
      cases y with
      | inl y =>
        cases y with
        | inl a =>
          change (Sum.inr (none, e x) : R ⊕ (Option I × V)) = .inl a at h
          cases h
        | inr p =>
          obtain ⟨i, v⟩ := p
          simp [f, rename, renameFan, ei] at h
      | inr y =>
        have he : e x = e y := by simpa [f] using h
        exact congrArg Sum.inr (e.injective he)
  let hom : (fan B I ⊕g (⊥ : SimpleGraph T)) →g fan B (Option I) := {
    toFun := f
    map_rel' := by
      intro x y h
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          have hxy : (fan B I).Adj x y := sum_adj_inl.mp h
          exact rename.toHom.map_adj hxy
        | inr y => simp [SimpleGraph.sum_adj] at h
      | inr x =>
        cases y with
        | inl y => simp [SimpleGraph.sum_adj] at h
        | inr y => simp [SimpleGraph.sum_adj] at h
  }
  exact hom.toCopy hf_inj

lemma edge_card_sum_bot {X T : Type*} [Fintype X] [Fintype T] (G : SimpleGraph X) :
    (G ⊕g (⊥ : SimpleGraph T)).edgeFinset.card = G.edgeFinset.card := by
  classical
  simp only [edgeFinset_card]
  rw [Fintype.card_congr (edgeSetSumEquiv : (G ⊕g (⊥ : SimpleGraph T)).edgeSet ≃
    G.edgeSet ⊕ (⊥ : SimpleGraph T).edgeSet)]
  simp

/-- A fan-safe finite template yields an explicit lower bound at every order.
    The leftover vertices are padded in a spare petal rather than assuming
    that the forbidden graph has no isolated vertices. -/
theorem extremal_ge_repeated_template {W : Type*} [Fintype R] [Fintype V]
    (H : SimpleGraph W) (B : SimpleGraph (R ⊕ V))
    (hV : 0 < Fintype.card V) (hsafe : ∀ k : ℕ, H.Free (fan B (Option (Fin k))))
    {n : ℕ} (hn : Fintype.card R ≤ n) :
    ((n - Fintype.card R) / Fintype.card V) * (outsideEdges B).card ≤ extremalNumber n H := by
  classical
  let k := (n - Fintype.card R) / Fintype.card V
  let r := (n - Fintype.card R) % Fintype.card V
  have hr : r ≤ Fintype.card V := (Nat.mod_lt _ hV).le
  let e : Fin r ↪ V := (Fin.castLEEmb hr).trans (Fintype.equivFin V).symm.toEmbedding
  let G : SimpleGraph ((R ⊕ (Fin k × V)) ⊕ Fin r) :=
    fan B (Fin k) ⊕g (⊥ : SimpleGraph (Fin r))
  have hfree : H.Free G := by
    intro ⟨f⟩
    exact hsafe k ⟨(paddedCopy (I := Fin k) B e).comp f⟩
  have hc : Fintype.card ((R ⊕ (Fin k × V)) ⊕ Fin r) = n := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hd := Nat.div_add_mod (n - Fintype.card R) (Fintype.card V)
    change Fintype.card V * k + r = n - Fintype.card R at hd
    have hs := Nat.sub_add_cancel hn
    nlinarith
  calc
    k * (outsideEdges B).card ≤ (fan B (Fin k)).edgeFinset.card := by
      simpa using outside_edges_mul_le_fan (I := Fin k) B
    _ = G.edgeFinset.card := (edge_card_sum_bot _).symm
    _ ≤ extremalNumber n H := by
      have h := card_edgeFinset_le_extremalNumber hfree
      simpa [hc] using h



open Topology

/-- The number of whole petals that fit in n vertices, divided by n, tends to
    the reciprocal petal size. -/
lemma tendsto_petal_repetitions (root petal : ℕ) (hp : 0 < petal) :
    Tendsto (fun n : ℕ => (((n - root) / petal : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / (petal : ℝ))) := by
  have hpR : (0 : ℝ) < petal := by exact_mod_cast hp
  have hlow : Tendsto (fun n : ℕ => (1 / (petal : ℝ)) -
      (((root + petal : ℕ) : ℝ) / (petal : ℝ)) / (n : ℝ))
      atTop (𝓝 (1 / (petal : ℝ))) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat
      (((root + petal : ℕ) : ℝ) / (petal : ℝ))).const_sub (1 / (petal : ℝ))
  have hupper : Tendsto (fun _ : ℕ => (1 / (petal : ℝ)))
      atTop (𝓝 (1 / (petal : ℝ))) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupper
  · filter_upwards [eventually_ge_atTop root, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hN : n ≤ root + petal * ((n - root) / petal) + petal := by
      have hd := Nat.div_add_mod (n - root) petal
      have hm := Nat.mod_lt (n - root) hp
      have hs := Nat.sub_add_cancel hn
      omega
    have hNR : (n : ℝ) ≤ (root : ℝ) + (petal : ℝ) * (((n - root) / petal : ℕ) : ℝ) +
        (petal : ℝ) := by exact_mod_cast hN
    have hd : ((n : ℝ) - ((root + petal : ℕ) : ℝ)) / (petal : ℝ) ≤
        (((n - root) / petal : ℕ) : ℝ) := by
      apply (div_le_iff₀ hpR).2
      push_cast
      linarith
    have hd' := div_le_div_of_nonneg_right hd hnR.le
    have heq : ((n : ℝ) - ((root + petal : ℕ) : ℝ)) / (petal : ℝ) / (n : ℝ) =
        1 / (petal : ℝ) - (((root + petal : ℕ) : ℝ) / (petal : ℝ)) / (n : ℝ) := by
      field_simp
    rwa [heq] at hd'
  · filter_upwards [eventually_ge_atTop root, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hN : petal * ((n - root) / petal) ≤ n := by
      have hd : petal * ((n - root) / petal) ≤ n - root := by
        simpa [Nat.mul_comm] using Nat.div_mul_le_self (n - root) petal
      omega
    have hNR : (petal : ℝ) * (((n - root) / petal : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hN
    have hd : (((n - root) / petal : ℕ) : ℝ) ≤ (n : ℝ) / (petal : ℝ) := by
      apply (le_div_iff₀ hpR).2
      nlinarith
    have hd' := div_le_div_of_nonneg_right hd hnR.le
    have heq : ((n : ℝ) / (petal : ℝ)) / (n : ℝ) = 1 / (petal : ℝ) := by
      field_simp
    rwa [heq] at hd'

/-- Each fan-safe rooted template gives an eventual lower bound at every real
    density strictly below its outside-edge density. -/
theorem template_eventual_lower {W : Type*} [Fintype R] [Fintype V]
    (H : SimpleGraph W) (B : SimpleGraph (R ⊕ V))
    (hV : 0 < Fintype.card V)
    (hsafe : ∀ k : ℕ, H.Free (fan B (Option (Fin k))))
    {c : ℝ} (hc : c < ((outsideEdges B).card : ℝ) / (Fintype.card V : ℝ)) :
    ∀ᶠ n : ℕ in atTop, c < (extremalNumber n H : ℝ) / n := by
  have ht : Tendsto (fun n : ℕ =>
      ((((n - Fintype.card R) / Fintype.card V : ℕ) : ℝ) / (n : ℝ)) *
        ((outsideEdges B).card : ℝ)) atTop
      (𝓝 (((outsideEdges B).card : ℝ) / (Fintype.card V : ℝ))) := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_petal_repetitions (Fintype.card R) (Fintype.card V) hV).mul_const
        ((outsideEdges B).card : ℝ)
  have hevent := (tendsto_order.1 ht).1 c hc
  filter_upwards [hevent, eventually_ge_atTop (Fintype.card R)] with n hlim hn
  have hnat := extremal_ge_repeated_template H B hV hsafe hn
  have hR : ((((n - Fintype.card R) / Fintype.card V : ℕ) : ℝ) *
      ((outsideEdges B).card : ℝ)) ≤ (extremalNumber n H : ℝ) := by exact_mod_cast hnat
  have hdiv := div_le_div_of_nonneg_right hR (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  have heq : ((((n - Fintype.card R) / Fintype.card V : ℕ) : ℝ) / (n : ℝ)) *
      ((outsideEdges B).card : ℝ) =
      (((((n - Fintype.card R) / Fintype.card V : ℕ) : ℝ) *
        ((outsideEdges B).card : ℝ)) / (n : ℝ)) := by ring
  rw [heq] at hlim
  exact hlim.trans_le hdiv



end Indep713FanEdges

/- ## Indep713Profiles -/

/-
Compactness for normalized maximal weight profiles.  It replaces an explicit
sorting of degrees by the maximum sum of k vertex weights.  The resulting
subsequence controls the weight of any fixed number of vertices outside a
bounded-size maximizing root.
-/

open Filter
open Topology

namespace Indep713Profiles

/-- Maximum total weight carried by at most k elements. -/
noncomputable def topWeight {X : Type*} [Fintype X] (w : X → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Finset X => s.card ≤ k)).sup (fun s => ∑ x ∈ s, w x)

lemma weight_le_top {X : Type*} [Fintype X] (w : X → ℕ) {k : ℕ} (s : Finset X)
    (hs : s.card ≤ k) : (∑ x ∈ s, w x) ≤ topWeight w k := by
  classical
  unfold topWeight
  exact Finset.le_sup (s := Finset.univ.filter (fun t : Finset X => t.card ≤ k))
    (f := fun t : Finset X => ∑ x ∈ t, w x) (b := s) (by simp [hs])

lemma topWeight_le_total {X : Type*} [Fintype X] (w : X → ℕ) (k : ℕ) :
    topWeight w k ≤ ∑ x, w x := by
  classical
  apply Finset.sup_le
  intro s hs
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ s)

lemma monotone_topWeight {X : Type*} [Fintype X] (w : X → ℕ) : Monotone (topWeight w) := by
  intro k l hkl
  apply Finset.sup_le
  intro s hs
  have hsk : s.card ≤ k := (Finset.mem_filter.mp hs).2
  exact weight_le_top w s (hsk.trans hkl)

/-- The maximum is achieved, even for an empty vertex type. -/
lemma exists_top_set {X : Type*} [Fintype X] (w : X → ℕ) (k : ℕ) :
    ∃ s : Finset X, s.card ≤ k ∧ (∑ x ∈ s, w x) = topWeight w k := by
  classical
  let candidates : Finset (Finset X) := Finset.univ.filter (fun s : Finset X => s.card ≤ k)
  have hempty : (∅ : Finset X) ∈ candidates := by simp [candidates]
  obtain ⟨s, hs, hsmax⟩ := Finset.exists_max_image candidates (fun s => ∑ x ∈ s, w x) ⟨_, hempty⟩
  refine ⟨s, (Finset.mem_filter.mp hs).2, ?_⟩
  apply le_antisymm
  · exact weight_le_top w s (Finset.mem_filter.mp hs).2
  · apply Finset.sup_le
    exact hsmax

/-- The weight of a disjoint set D is bounded by the increase in top weight
    from K to K+|D| when A maximizes the K-profile. -/
lemma weight_outside_top {X : Type*} [Fintype X] (w : X → ℕ)
    {K R : ℕ} {A D : Finset X} (hA : A.card ≤ K)
    (hmax : (∑ x ∈ A, w x) = topWeight w K)
    (hdis : Disjoint A D) (hD : D.card ≤ R) :
    topWeight w K + (∑ x ∈ D, w x) ≤ topWeight w (K + R) := by
  classical
  have hc : (A ∪ D).card ≤ K + R := by
    rw [Finset.card_union_of_disjoint hdis]
    omega
  have h := weight_le_top w (A ∪ D) hc
  rw [Finset.sum_union hdis, hmax] at h
  exact h

/-- A bounded sequence of nondecreasing profiles has a common convergent
    subsequence whose tails are uniformly small for every fixed later index. -/
theorem diagonal_profile_tail (P : ℕ → ℕ → ℝ) (C : ℝ)
    (hbounded : ∀ j k, 0 ≤ P j k ∧ P j k ≤ C)
    (hmono : ∀ j, Monotone (P j)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ R : ℕ,
        ∀ᶠ j : ℕ in atTop, P (σ j) (K + R) - P (σ j) K < ε := by
  have hcompact : IsCompact {a : ℕ → ℝ | ∀ k, a k ∈ Set.Icc (0 : ℝ) C} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hin : ∀ j, P j ∈ {a : ℕ → ℝ | ∀ k, a k ∈ Set.Icc (0 : ℝ) C} := by
    intro j k
    exact hbounded j k
  obtain ⟨a, ha, σ, hσ, hlim⟩ := hcompact.tendsto_subseq hin
  have hcoord (k : ℕ) : Tendsto (fun j => P (σ j) k) atTop (𝓝 (a k)) := by
    have h := (tendsto_pi_nhds.mp hlim) k
    exact h
  have hmono_a : Monotone a := by
    intro k l hkl
    exact le_of_tendsto_of_tendsto (hcoord k) (hcoord l)
      (Filter.Eventually.of_forall (fun j => hmono (σ j) hkl))
  have hbdd : BddAbove (Set.range a) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (ha k).2
  refine ⟨σ, hσ, ?_⟩
  intro ε hε
  have hlt : (⨆ k, a k) - ε / 2 < ⨆ k, a k := by linarith
  obtain ⟨K, hK⟩ := exists_lt_of_lt_ciSup hlt
  refine ⟨K, ?_⟩
  intro R
  have htail : a (K + R) - a K < ε := by
    have hmax := le_ciSup hbdd (K + R)
    linarith
  exact (tendsto_order.1 ((hcoord (K + R)).sub (hcoord K))).2 ε htail

/-- On one common subsequence, for every epsilon there is a bounded root A
    such that deleting any fixed number R of vertices outside A costs less
    than epsilon times the scale.  K is chosen before R. -/
theorem cheap_deletions_along_subseq
    {X : ℕ → Type*} [∀ n, Fintype (X n)]
    (w : ∀ n, X n → ℕ) (scale : ℕ → ℝ) (C : ℝ)
    (hscale : ∀ n, 0 ≤ scale n)
    (hpositive : ∀ᶠ n in atTop, 0 < scale n)
    (hbound : ∀ n, (((∑ x, w n x : ℕ) : ℝ) / scale n) ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ R : ℕ,
        ∀ᶠ j : ℕ in atTop, ∃ A : Finset (X (σ j)), A.card ≤ K ∧
          ∀ D : Finset (X (σ j)), Disjoint A D → D.card ≤ R →
            ((∑ x ∈ D, w (σ j) x : ℕ) : ℝ) < ε * scale (σ j) := by
  classical
  let P (n k : ℕ) : ℝ := (topWeight (w n) k : ℝ) / scale n
  have hPbound : ∀ j k, 0 ≤ P j k ∧ P j k ≤ C := by
    intro j k
    refine ⟨div_nonneg (Nat.cast_nonneg _) (hscale j), ?_⟩
    have ht : (topWeight (w j) k : ℝ) ≤ ((∑ x, w j x : ℕ) : ℝ) := by
      exact_mod_cast topWeight_le_total (w j) k
    exact (div_le_div_of_nonneg_right ht (hscale j)).trans (hbound j)
  have hPmono : ∀ j, Monotone (P j) := by
    intro j k l hkl
    have h : (topWeight (w j) k : ℝ) ≤ (topWeight (w j) l : ℝ) := by
      exact_mod_cast monotone_topWeight (w j) hkl
    exact div_le_div_of_nonneg_right h (hscale j)
  obtain ⟨σ, hσ, htail⟩ := diagonal_profile_tail P C hPbound hPmono
  refine ⟨σ, hσ, ?_⟩
  intro ε hε
  obtain ⟨K, hK⟩ := htail ε hε
  refine ⟨K, ?_⟩
  intro R
  have hpos' : ∀ᶠ j in atTop, 0 < scale (σ j) := hσ.tendsto_atTop.eventually hpositive
  filter_upwards [hK R, hpos'] with j hj hsj
  obtain ⟨A, hcard, hmax⟩ := exists_top_set (w (σ j)) K
  refine ⟨A, hcard, ?_⟩
  intro D hdis hD
  have hnat := weight_outside_top (w (σ j)) hcard hmax hdis hD
  have hreal : (topWeight (w (σ j)) K : ℝ) + ((∑ x ∈ D, w (σ j) x : ℕ) : ℝ) ≤
      (topWeight (w (σ j)) (K + R) : ℝ) := by exact_mod_cast hnat
  have hratio : ((∑ x ∈ D, w (σ j) x : ℕ) : ℝ) / scale (σ j) ≤
      P (σ j) (K + R) - P (σ j) K := by
    dsimp [P]
    have := div_le_div_of_nonneg_right hreal hsj.le
    rw [add_div] at this
    linarith
  exact (div_lt_iff₀ hsj).mp (hratio.trans_lt hj)


end Indep713Profiles

/- ## Indep713GraphPrune -/

/-
Degree-cost bound for pruning, and a rooted decomposition of an arbitrary
finite host graph. -/

open Filter SimpleGraph

namespace Indep713GraphPrune

open Indep713Fans Indep713FanEdges
variable {X W : Type*} [Fintype X]

/-- Deleting a set of vertices costs at most the sum of their original degrees. -/
theorem edge_loss_le_degree_sum (G : SimpleGraph X) (D : Finset X) :
    G.edgeFinset.card ≤ (G.induce (↑Dᶜ : Set X)).edgeFinset.card +
      ∑ x ∈ D, G.degree x := by
  classical
  let inside := G.edgeFinset.filter (fun e => e.toFinset ⊆ Dᶜ)
  let lost := G.edgeFinset.filter (fun e => ¬ e.toFinset ⊆ Dᶜ)
  have hcover : lost ⊆ D.biUnion (fun x => G.incidenceFinset x) := by
    intro e he
    have he' := Finset.mem_filter.mp he
    obtain ⟨x, hxe, hxnot⟩ := Finset.not_subset.mp he'.2
    have hxD : x ∈ D := by simpa using hxnot
    apply Finset.mem_biUnion.mpr
    refine ⟨x, hxD, (mem_incidenceFinset G x e).mpr ?_⟩
    change e ∈ G.edgeSet ∧ x ∈ e
    exact ⟨mem_edgeFinset.mp he'.1, Sym2.mem_toFinset.mp hxe⟩
  have hlost : lost.card ≤ ∑ x ∈ D, G.degree x := by
    calc
      lost.card ≤ (D.biUnion (fun x => G.incidenceFinset x)).card := Finset.card_le_card hcover
      _ ≤ ∑ x ∈ D, (G.incidenceFinset x).card := Finset.card_biUnion_le
      _ = ∑ x ∈ D, G.degree x := by simp
  have hinside : inside.card = (G.induce (↑Dᶜ : Set X)).edgeFinset.card :=
    card_filter_edgeFinset_toFinset_subset Dᶜ
  have hpartition : inside.card + lost.card = G.edgeFinset.card :=
    Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (fun e => e.toFinset ⊆ Dᶜ)
  omega

/-- Vertices outside a chosen root. -/
abbrev Outside (A : Finset X) := {x : X // x ∉ A}

/-- Split the host vertices into root and outside. -/
noncomputable def splitEquiv (A : Finset X) : ↥A ⊕ Outside A ≃ X :=
  Equiv.sumCompl (fun x => x ∈ A)

/-- The original graph, reindexed by the root and the outside. -/
noncomputable def rooted (G : SimpleGraph X) (A : Finset X) : SimpleGraph (↥A ⊕ Outside A) :=
  G.comap (splitEquiv A)

omit [Fintype X] in
lemma rooted_free {H : SimpleGraph W} {G : SimpleGraph X} (A : Finset X) (h : H.Free G) :
    H.Free (rooted G A) := by
  exact (free_congr_right (Iso.comap (splitEquiv A) G)).mpr h

/-- The original vertices deleted when a subset of outside vertices is kept. -/
noncomputable def deleted (A : Finset X) (s : Finset (Outside A)) : Finset X :=
  (Finset.univ \ s).image Subtype.val

lemma deleted_card (A : Finset X) (s : Finset (Outside A)) :
    (deleted A s).card = (Finset.univ \ s).card := by
  simp [deleted, Finset.card_image_of_injective _ Subtype.val_injective]

lemma deleted_disjoint (A : Finset X) (s : Finset (Outside A)) : Disjoint A (deleted A s) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hd
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hd
  exact v.property (hv ▸ hx)

lemma root_not_deleted (A : Finset X) (s : Finset (Outside A)) (a : ↥A) :
    a.val ∉ deleted A s :=
  (Finset.disjoint_left.mp (deleted_disjoint A s)) a.property

lemma kept_not_deleted (A : Finset X) (s : Finset (Outside A)) (v : ↥s) :
    v.val.val ∉ deleted A s := by
  intro hd
  obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hd
  have huval : u = v.val := Subtype.ext heq
  subst u
  exact (Finset.mem_sdiff.mp hu).2 v.property

/-- Identify the root plus remaining outside with the surviving host vertices. -/
noncomputable def survivorMap (A : Finset X) (s : Finset (Outside A)) :
    ↥A ⊕ ↥s → ↥((deleted A s)ᶜ) :=
  Sum.elim
    (fun a => ⟨a.val, Finset.mem_compl.mpr (root_not_deleted A s a)⟩)
    (fun v => ⟨v.val.val, Finset.mem_compl.mpr (kept_not_deleted A s v)⟩)

lemma survivorMap_injective (A : Finset X) (s : Finset (Outside A)) :
    Function.Injective (survivorMap A s) := by
  intro x y h
  have hv : (survivorMap A s x).val = (survivorMap A s y).val := congrArg Subtype.val h
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      apply congrArg Sum.inl
      exact Subtype.ext hv
    | inr b =>
      have hval : a.val = b.val.val := hv
      exact (b.val.property (hval ▸ a.property)).elim
  | inr a =>
    cases y with
    | inl b =>
      have hval : a.val.val = b.val := hv
      exact (a.val.property (hval.symm ▸ b.property)).elim
    | inr b =>
      apply congrArg Sum.inr
      apply Subtype.ext
      exact Subtype.ext hv

lemma survivorMap_surjective (A : Finset X) (s : Finset (Outside A)) :
    Function.Surjective (survivorMap A s) := by
  classical
  intro z
  by_cases hA : z.val ∈ A
  · refine ⟨Sum.inl ⟨z.val, hA⟩, ?_⟩
    apply Subtype.ext
    rfl
  · have hs : (⟨z.val, hA⟩ : Outside A) ∈ s := by
      by_contra hs
      have hd : z.val ∈ deleted A s := by
        apply Finset.mem_image.mpr
        refine ⟨⟨z.val, hA⟩, ?_, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩
      exact (Finset.mem_compl.mp z.property) hd
    refine ⟨Sum.inr ⟨⟨z.val, hA⟩, hs⟩, ?_⟩
    apply Subtype.ext
    rfl

noncomputable def survivorEquiv (A : Finset X) (s : Finset (Outside A)) :
    ↥A ⊕ ↥s ≃ ↥((deleted A s)ᶜ) :=
  Equiv.ofBijective (survivorMap A s) ⟨survivorMap_injective A s, survivorMap_surjective A s⟩

/-- The pruned rooted graph is isomorphic to the graph induced on surviving
    original vertices. -/
noncomputable def restrictedIso (G : SimpleGraph X) (A : Finset X) (s : Finset (Outside A)) :
    restrictOutside (rooted G A) s ≃g G.induce (↑((deleted A s)ᶜ) : Set X) where
  toEquiv := survivorEquiv A s
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> rfl

/-- A convenient uniform pruning bound in terms only of the forbidden order
    and the maximum root size. -/
def pruningCost (q K : ℕ) : ℕ :=
  (((K + 1) ^ q) * (2 ^ q)) * ((q - 1) * q)

lemma pruningCost_mono (q : ℕ) : Monotone (pruningCost q) := by
  intro K L h
  unfold pruningCost
  gcongr

/-- The pruned graph has fan-safe repetitions, and the deleted original
    vertices are outside the root and have an explicit constant cardinality. -/
theorem exists_rooted_template [Fintype W] (H : SimpleGraph W) (G : SimpleGraph X)
    (hfree : H.Free G) (A : Finset X) (K : ℕ) (hA : A.card ≤ K) :
    ∃ s : Finset (Outside A),
      (deleted A s).card ≤ pruningCost (Fintype.card W) K ∧
      Disjoint A (deleted A s) ∧
      G.edgeFinset.card ≤ (restrictOutside (rooted G A) s).edgeFinset.card +
        ∑ x ∈ deleted A s, G.degree x ∧
      (∀ k : ℕ, H.Free (fan (restrictOutside (rooted G A) s) (Option (Fin k)))) := by
  classical
  obtain ⟨s, _, hcost, hsafe⟩ :=
    exists_fan_safe_pruning H (rooted G A) Finset.univ (rooted_free A hfree)
  refine ⟨s, ?_, deleted_disjoint A s, ?_, fun k => hsafe (Option (Fin k))⟩
  · rw [deleted_card]
    have hcost' : (Finset.univ \ s).card ≤ pruningCost (Fintype.card W) A.card := by
      convert hcost using 1
      · congr 1
        ext x
        simp
      · simp [pruningCost, Fintype.card_coe]
    exact hcost'.trans (pruningCost_mono _ hA)
  · have h := edge_loss_le_degree_sum G (deleted A s)
    rw [← (restrictedIso G A s).card_edgeFinset_eq] at h
    exact h

/-- The surviving outside has at most the original host order. -/
lemma remaining_card_le (A : Finset X) (s : Finset (Outside A)) :
    s.card ≤ Fintype.card X := by
  have h1 : s.card ≤ Fintype.card (Outside A) := Finset.card_le_univ _
  have h2 : Fintype.card (Outside A) ≤ Fintype.card X :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  exact h1.trans h2

/-- If the host is larger than the root and the uniform pruning budget, at
    least one outside vertex survives. -/
lemma remaining_card_pos (A : Finset X) (s : Finset (Outside A)) (K R : ℕ)
    (hA : A.card ≤ K) (hD : (deleted A s).card ≤ R)
    (hlarge : K + R < Fintype.card X) : 0 < s.card := by
  classical
  have hsplit : A.card + Fintype.card (Outside A) = Fintype.card X := by
    have h := Fintype.card_congr (splitEquiv A)
    simpa [Fintype.card_sum, Fintype.card_coe] using h
  have hparts := Finset.card_add_card_compl s
  have hd : (sᶜ).card = (deleted A s).card := by
    rw [deleted_card, ← Finset.compl_eq_univ_sdiff]
  omega


/-- A host graph with a bounded root and cheap deletion outside the root gives
    an eventual lower density, uniformly for all sufficiently large orders. -/
theorem eventual_lower_of_cheap_root [Fintype W] (H : SimpleGraph W)
    (G : SimpleGraph X) (hfree : H.Free G) (A : Finset X) (K : ℕ)
    (hA : A.card ≤ K)
    (hlarge : K + pruningCost (Fintype.card W) K < Fintype.card X)
    (δ : ℝ)
    (hcheap : ∀ D : Finset X, Disjoint A D →
      D.card ≤ pruningCost (Fintype.card W) K →
      ((∑ x ∈ D, G.degree x : ℕ) : ℝ) < δ * (Fintype.card X : ℝ)) :
    ∀ c : ℝ, c < (G.edgeFinset.card : ℝ) / (Fintype.card X : ℝ) - δ -
      ((K.choose 2 : ℕ) : ℝ) / (Fintype.card X : ℝ) →
      ∀ᶠ n : ℕ in atTop, c < (extremalNumber n H : ℝ) / n := by
  classical
  obtain ⟨s, hD, hdis, hedge, hsafe⟩ := exists_rooted_template H G hfree A K hA
  let B := restrictOutside (rooted G A) s
  have hs : 0 < s.card := remaining_card_pos A s K (pruningCost (Fintype.card W) K)
    hA hD hlarge
  have hsc : 0 < Fintype.card ↥s := by simpa [Fintype.card_coe] using hs
  have hN : 0 < Fintype.card X := by omega
  have hNR : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast hN
  have hSR : (0 : ℝ) < (Fintype.card ↥s : ℝ) := by exact_mod_cast hsc
  have hsN : (Fintype.card ↥s : ℝ) ≤ (Fintype.card X : ℝ) := by
    exact_mod_cast (show Fintype.card ↥s ≤ Fintype.card X by
      simpa [Fintype.card_coe] using remaining_card_le A s)
  have hloss := hcheap (deleted A s) hdis hD
  change G.edgeFinset.card ≤ B.edgeFinset.card + ∑ x ∈ deleted A s, G.degree x at hedge
  have hedgeB := edge_card_le_outside_add_roots B
  have hroot : (Fintype.card ↥A).choose 2 ≤ K.choose 2 := by
    apply Nat.choose_le_choose
    simpa [Fintype.card_coe] using hA
  have hnat : G.edgeFinset.card ≤ (outsideEdges B).card + K.choose 2 +
      ∑ x ∈ deleted A s, G.degree x := by omega
  have hreal : (G.edgeFinset.card : ℝ) ≤ ((outsideEdges B).card : ℝ) +
      ((K.choose 2 : ℕ) : ℝ) + ((∑ x ∈ deleted A s, G.degree x : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hstrict : (G.edgeFinset.card : ℝ) < ((outsideEdges B).card : ℝ) +
      ((K.choose 2 : ℕ) : ℝ) + δ * (Fintype.card X : ℝ) := by linarith
  have hdiv := div_lt_div_of_pos_right hstrict hNR
  have hnne : (Fintype.card X : ℝ) ≠ 0 := ne_of_gt hNR
  have hlower : (G.edgeFinset.card : ℝ) / (Fintype.card X : ℝ) - δ -
      ((K.choose 2 : ℕ) : ℝ) / (Fintype.card X : ℝ) <
      ((outsideEdges B).card : ℝ) / (Fintype.card X : ℝ) := by
    rw [add_div, add_div, mul_div_cancel_right₀ _ hnne] at hdiv
    linarith
  have hdenom : ((outsideEdges B).card : ℝ) / (Fintype.card X : ℝ) ≤
      ((outsideEdges B).card : ℝ) / (Fintype.card ↥s : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hSR hsN
  intro c hc
  exact template_eventual_lower H B hsc hsafe (hc.trans (hlower.trans_le hdenom))



end Indep713GraphPrune

/- ## Indep713Lower -/
/- An independent inspection of elementary extremal-number lower bounds. -/

open Filter SimpleGraph

namespace Indep713LinearLower

def paired (n : ℕ) : SimpleGraph (Fin n) where
  Adj v w := v ≠ w ∧ v.val / 2 = w.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def leftEnd {n : ℕ} (i : Fin (n / 2)) : Fin n :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

def rightEnd {n : ℕ} (i : Fin (n / 2)) : Fin n :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

lemma paired_adj_end {n : ℕ} (i : Fin (n / 2)) :
    (paired n).Adj (leftEnd i) (rightEnd i) := by
  change leftEnd i ≠ rightEnd i ∧ (leftEnd i).val / 2 = (rightEnd i).val / 2
  constructor
  · intro h
    have := congrArg Fin.val h
    simp only [leftEnd, rightEnd] at this
    omega
  · simp only [leftEnd, rightEnd]
    omega

lemma paired_unique {n : ℕ} {v u w : Fin n}
    (h₁ : (paired n).Adj v u) (h₂ : (paired n).Adj v w) : u = w := by
  change v ≠ u ∧ v.val / 2 = u.val / 2 at h₁
  change v ≠ w ∧ v.val / 2 = w.val / 2 at h₂
  have hvu : v.val ≠ u.val := fun h => h₁.1 (Fin.ext h)
  have hvw : v.val ≠ w.val := fun h => h₂.1 (Fin.ext h)
  apply Fin.ext
  omega

def pairEdge {n : ℕ} (i : Fin (n / 2)) : (paired n).edgeSet :=
  ⟨s(leftEnd i, rightEnd i), (mem_edgeSet _).mpr (paired_adj_end i)⟩

lemma pairEdge_injective (n : ℕ) : Function.Injective (@pairEdge n) := by
  intro i j h
  have heq := congrArg Subtype.val h
  apply Fin.ext
  rcases Sym2.eq_iff.mp heq with hleft | hswap
  · have h := congrArg Fin.val hleft.1
    simp only [leftEnd] at h
    omega
  · have h := congrArg Fin.val hswap.1
    simp only [leftEnd, rightEnd] at h
    omega

lemma paired_card (n : ℕ) : n / 2 ≤ (paired n).edgeFinset.card := by
  rw [edgeFinset_card]
  simpa using Fintype.card_le_of_injective (@pairEdge n) (pairEdge_injective n)

def starEdge {n : ℕ} (h : 0 < n) (i : Fin (n / 2)) :
    (starGraph (⟨0, h⟩ : Fin n)).edgeSet :=
  ⟨s(⟨0,h⟩, rightEnd i), (mem_edgeSet _).mpr (by
    rw [starGraph_adj_center_iff]
    intro heq
    have heq' := congrArg Fin.val heq
    simp only [rightEnd] at heq'
    omega)⟩

lemma starEdge_injective {n : ℕ} (h : 0 < n) : Function.Injective (starEdge h) := by
  intro i j hij
  have heq := congrArg Subtype.val hij
  apply Fin.ext
  rcases Sym2.eq_iff.mp heq with hleft | hswap
  · have h := congrArg Fin.val hleft.2
    simp only [rightEnd] at h
    omega
  · have h := congrArg Fin.val hswap.1
    simp only [rightEnd] at h
    omega

lemma star_card {n : ℕ} (h : 0 < n) :
    n / 2 ≤ (starGraph (⟨0,h⟩ : Fin n)).edgeFinset.card := by
  rw [edgeFinset_card]
  simpa using Fintype.card_le_of_injective (starEdge h) (starEdge_injective h)

lemma paired_free_of_two_adjacent {W : Type*} (H : SimpleGraph W)
    {v u w : W} (h₁ : H.Adj v u) (h₂ : H.Adj v w) (hne : u ≠ w)
    (n : ℕ) : H.Free (paired n) := by
  intro hcopy
  obtain ⟨f⟩ := hcopy
  apply hne
  exact f.injective (paired_unique (f.toHom.map_adj h₁) (f.toHom.map_adj h₂))

lemma star_free_of_unique_neighbors {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hu : ∀ v u w, H.Adj v u → H.Adj v w → u = w)
    (hcard : 2 ≤ H.edgeFinset.card) {V : Type*} (r : V) : H.Free (starGraph r) := by
  intro hcopy
  obtain ⟨f⟩ := hcopy
  have hle : H.edgeFinset.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro e₁ e₂ he₁ he₂
    induction e₁ using Sym2.inductionOn with
    | _ a b =>
      induction e₂ using Sym2.inductionOn with
      | _ c d =>
        have hab : H.Adj a b := by simpa using he₁
        have hcd : H.Adj c d := by simpa using he₂
        have hab' := f.toHom.map_adj hab
        have hcd' := f.toHom.map_adj hcd
        rw [starGraph_adj] at hab' hcd'
        rw [Sym2.eq_iff]
        rcases hab'.2 with ha | hb <;> rcases hcd'.2 with hc | hd
        · have hac : a = c := f.injective (ha.trans hc.symm)
          subst c
          exact Or.inl ⟨rfl, hu a b d hab hcd⟩
        · have had : a = d := f.injective (ha.trans hd.symm)
          subst d
          exact Or.inr ⟨rfl, hu a b c hab hcd.symm⟩
        · have hbc : b = c := f.injective (hb.trans hc.symm)
          subst c
          exact Or.inr ⟨hu b a d hab.symm hcd, rfl⟩
        · have hbd : b = d := f.injective (hb.trans hd.symm)
          subst d
          exact Or.inl ⟨hu b a c hab.symm hcd.symm, rfl⟩
  omega

theorem universal_linear_lower {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hcard : 2 ≤ H.edgeFinset.card) (n : ℕ) : n / 2 ≤ extremalNumber n H := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases hu : ∀ v u w, H.Adj v u → H.Adj v w → u = w
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    calc
      n / 2 ≤ (starGraph (⟨0, hp⟩ : Fin n)).edgeFinset.card := star_card hp
      _ ≤ extremalNumber (Fintype.card (Fin n)) H :=
        card_edgeFinset_le_extremalNumber (star_free_of_unique_neighbors H hu hcard _)
      _ = extremalNumber n H := by simp
  · push Not at hu
    obtain ⟨v, u, w, h₁, h₂, hne⟩ := hu
    calc
      n / 2 ≤ (paired n).edgeFinset.card := paired_card n
      _ ≤ extremalNumber (Fintype.card (Fin n)) H :=
        card_edgeFinset_le_extremalNumber (paired_free_of_two_adjacent H h₁ h₂ hne n)
      _ = extremalNumber n H := by simp

end Indep713LinearLower

/- ## Indep713All -/

/-
Linear limits for extremal numbers of arbitrary finite forbidden graphs.
No connectedness or bipartiteness hypothesis is used.
-/

open Filter SimpleGraph
open Topology

namespace Indep713All

open Indep713Profiles Indep713GraphPrune

/-- Extremal edge density on the linear scale. -/
noncomputable def density {W : Type*} (H : SimpleGraph W) (n : ℕ) : ℝ :=
  (extremalNumber n H : ℝ) / (n : ℝ)

set_option linter.style.haveILetI false in
/-- Every nonempty finite forbidden graph with a global linear upper bound has
    a limit for its normalized extremal number. -/
theorem density_tendsto_of_linear {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hne : H ≠ ⊥) (C : ℝ)
    (hu : ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ)) :
    ∃ L : ℝ, Tendsto (density H) atTop (𝓝 L) := by
  classical
  have hC : 0 ≤ C := by
    have h := hu 1
    simp only [Nat.cast_one, mul_one] at h
    exact (Nat.cast_nonneg _).trans h
  have hzero (n : ℕ) : 0 ≤ density H n := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hupper (n : ℕ) : density H n ≤ C := by
    by_cases hn : n = 0
    · simp [density, hn, hC]
    · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      apply (div_le_iff₀ hnR).2
      exact hu n
  have hbdhi : IsBoundedUnder (· ≤ ·) atTop (density H) :=
    isBoundedUnder_of ⟨C, hupper⟩
  have hbdlo : IsBoundedUnder (· ≥ ·) atTop (density H) :=
    isBoundedUnder_of ⟨0, hzero⟩
  have hcohi : IsCoboundedUnder (· ≤ ·) atTop (density H) :=
    IsCoboundedUnder.of_frequently_ge (Eventually.of_forall hzero).frequently
  have hcolo : IsCoboundedUnder (· ≥ ·) atTop (density H) :=
    IsCoboundedUnder.of_frequently_le (Eventually.of_forall hupper).frequently
  let L : ℝ := limsup (density H) atTop
  have hcluster : MapClusterPt L atTop (density H) := MapClusterPt.limsup hcohi hbdhi
  obtain ⟨τ, hτ, hτlim⟩ := hcluster.tendsto_subseq
  let m : ℕ → ℕ := fun j => τ (j + 1)
  have hmpos (j : ℕ) : 0 < m j := by
    have h := hτ.id_le (j + 1)
    change j + 1 ≤ τ (j + 1) at h
    dsimp [m]
    omega
  have hmtop : Tendsto m atTop atTop :=
    hτ.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have hmlim : Tendsto (fun j => density H (m j)) atTop (𝓝 L) :=
    hτlim.comp (tendsto_add_atTop_nat 1)
  have hgraphs : ∀ j, ∃ G : SimpleGraph (Fin (m j)), H.Free G ∧
      G.edgeFinset.card = extremalNumber (m j) H := by
    intro j
    obtain ⟨G, dG, hG⟩ := exists_isExtremal_free (V := Fin (m j)) hne
    letI : DecidableRel G.Adj := dG
    refine ⟨G, hG.1, ?_⟩
    have hc := card_edgeFinset_of_isExtremal_free hG
    simp only [Fintype.card_fin] at hc
    convert hc using 1
    congr 1
    ext e
    simp only [mem_edgeFinset]
  choose G hGfree hGcard using hgraphs
  have hweights : ∀ j, (((∑ v : Fin (m j), (G j).degree v : ℕ) : ℝ) / (m j : ℝ)) ≤ 2 * C := by
    intro j
    have hsum : (∑ v : Fin (m j), (G j).degree v) = 2 * extremalNumber (m j) H := by
      rw [(G j).sum_degrees_eq_twice_card_edges, hGcard j]
    have hsumR : ((∑ v : Fin (m j), (G j).degree v : ℕ) : ℝ) =
        2 * (extremalNumber (m j) H : ℝ) := by exact_mod_cast hsum
    have hmR : (0 : ℝ) < (m j : ℝ) := by exact_mod_cast hmpos j
    rw [hsumR]
    apply (div_le_iff₀ hmR).2
    have hh := hu (m j)
    nlinarith
  obtain ⟨σ, hσ, hcheap⟩ := cheap_deletions_along_subseq
    (X := fun j => Fin (m j)) (fun j v => (G j).degree v) (fun j => (m j : ℝ)) (2 * C)
    (fun j => Nat.cast_nonneg (m j))
    (Eventually.of_forall (fun j => by exact_mod_cast hmpos j)) hweights
  have hmσtop : Tendsto (fun j => m (σ j)) atTop atTop := hmtop.comp hσ.tendsto_atTop
  have hmσlim : Tendsto (fun j => density H (m (σ j))) atTop (𝓝 L) :=
    hmlim.comp hσ.tendsto_atTop
  have hLinf : L ≤ liminf (density H) atTop := by
    apply (le_liminf_iff hcolo hbdlo).2
    intro c hc
    let δ : ℝ := (L - c) / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hnearL : c + 2 * δ < L := by dsimp [δ]; linarith
    obtain ⟨K, hK⟩ := hcheap δ hδ
    let R := pruningCost (Fintype.card W) K
    have heA := hK R
    have helarge : ∀ᶠ j in atTop, K + R < m (σ j) :=
      hmσtop.eventually (eventually_gt_atTop (K + R))
    have henear : ∀ᶠ j in atTop, c + 2 * δ < density H (m (σ j)) :=
      (tendsto_order.1 hmσlim).1 (c + 2 * δ) hnearL
    have hsmalllim : Tendsto (fun j : ℕ => ((K.choose 2 : ℕ) : ℝ) / (m (σ j) : ℝ))
        atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat _).comp hmσtop
    have hesmall : ∀ᶠ j in atTop, ((K.choose 2 : ℕ) : ℝ) / (m (σ j) : ℝ) < δ :=
      (tendsto_order.1 hsmalllim).2 δ hδ
    have hgood : ∀ᶠ j in atTop,
        (∃ A : Finset (Fin (m (σ j))), A.card ≤ K ∧
          ∀ D : Finset (Fin (m (σ j))), Disjoint A D → D.card ≤ R →
            ((∑ x ∈ D, (G (σ j)).degree x : ℕ) : ℝ) < δ * (m (σ j) : ℝ)) ∧
        K + R < m (σ j) ∧ c + 2 * δ < density H (m (σ j)) ∧
          ((K.choose 2 : ℕ) : ℝ) / (m (σ j) : ℝ) < δ := by
      filter_upwards [heA, helarge, henear, hesmall] with j hA hl hn hs
      exact ⟨hA, hl, hn, hs⟩
    obtain ⟨j, ⟨A, hA, hAcost⟩, hlarge, hnear, hsmall⟩ := hgood.exists
    have hthreshold : c < ((G (σ j)).edgeFinset.card : ℝ) /
        (Fintype.card (Fin (m (σ j))) : ℝ) - δ -
        ((K.choose 2 : ℕ) : ℝ) / (Fintype.card (Fin (m (σ j))) : ℝ) := by
      simp only [Fintype.card_fin, hGcard] 
      change c < density H (m (σ j)) - δ -
        ((K.choose 2 : ℕ) : ℝ) / (m (σ j) : ℝ)
      linarith
    have hcost' : ∀ D : Finset (Fin (m (σ j))), Disjoint A D →
        D.card ≤ pruningCost (Fintype.card W) K →
        ((∑ x ∈ D, (G (σ j)).degree x : ℕ) : ℝ) <
          δ * (Fintype.card (Fin (m (σ j))) : ℝ) := by
      simpa only [Fintype.card_fin] using hAcost
    have hlarge' : K + pruningCost (Fintype.card W) K < Fintype.card (Fin (m (σ j))) := by
      simpa only [Fintype.card_fin] using hlarge
    exact eventual_lower_of_cheap_root H (G (σ j)) (hGfree (σ j)) A K hA hlarge' δ hcost' c hthreshold
  exact ⟨L, tendsto_of_le_liminf_of_limsup_le hLinf (le_refl L) hbdhi hbdlo⟩


/-- The extremal number of any graph is bounded by the edge count of the
    complete graph, without any assumption on the forbidden graph. -/
lemma extremal_le_choose_two {W : Type*} (H : SimpleGraph W) (n : ℕ) :
    extremalNumber n H ≤ n.choose 2 := by
  classical
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ _
  exact card_edgeFinset_le_card_choose_two

/-- An asymptotic linear bound may be made global: the finite initial segment
    is controlled using the complete-graph bound. -/
lemma global_linear_bound_of_bigO {W : Type*} (H : SimpleGraph W)
    (hO : Asymptotics.IsBigO atTop
      (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) := by
  obtain ⟨C, hC, hO⟩ := hO.exists_pos
  have hevent : ∀ᶠ n : ℕ in atTop, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) := by
    filter_upwards [hO.bound] with n hn
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (extremalNumber n H : ℝ) from Nat.cast_nonneg _),
      abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _)] at hn
    exact hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  refine ⟨max C (N : ℝ), le_trans hC.le (le_max_left _ _), ?_⟩
  intro n
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  · have hnN : n ≤ N := by omega
    have hnat : extremalNumber n H ≤ n ^ 2 :=
      (extremal_le_choose_two H n).trans (Nat.choose_le_pow n 2)
    have hreal : (extremalNumber n H : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
    have hnR : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    calc
      (extremalNumber n H : ℝ) ≤ (n : ℝ) ^ 2 := hreal
      _ = (n : ℝ) * n := by ring
      _ ≤ (N : ℝ) * n := mul_le_mul_of_nonneg_right hnR hn0
      _ ≤ max C (N : ℝ) * n := mul_le_mul_of_nonneg_right (le_max_right _ _) hn0

/-- Once there are at least as many host vertices as forbidden vertices, an
    edgeless forbidden graph embeds into every graph. -/
lemma extremal_bot_eq_zero {W : Type*} [Fintype W] {n : ℕ} (hn : Fintype.card W ≤ n) :
    extremalNumber n (⊥ : SimpleGraph W) = 0 := by
  classical
  have hbound : extremalNumber (Fintype.card (Fin n)) (⊥ : SimpleGraph W) ≤ 0 := by
    apply (extremalNumber_le_iff (⊥ : SimpleGraph W) 0).2
    intro G _ hfree
    let e : W ↪ Fin n := (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb hn)
    exact (hfree ⟨SimpleGraph.Copy.bot e⟩).elim
  have hbound' : extremalNumber n (⊥ : SimpleGraph W) ≤ 0 := by simpa using hbound
  omega

/-- Linear O(n) already gives convergence of ex(n,H)/n for every finite
    forbidden graph, including edgeless graphs. -/
theorem density_tendsto_of_bigO {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hO : Asymptotics.IsBigO atTop
      (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ))) :
    ∃ c : ℝ, Tendsto (density H) atTop (𝓝 c) := by
  classical
  by_cases hne : H ≠ ⊥
  · obtain ⟨C, _, hu⟩ := global_linear_bound_of_bigO H hO
    exact density_tendsto_of_linear H hne C hu
  · have hbot : H = ⊥ := not_ne_iff.mp hne
    subst H
    refine ⟨0, ?_⟩
    apply (tendsto_congr' ?_).mp (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (Fintype.card W)] with n hn
    simp [density, extremal_bot_eq_zero hn]

/-- The universal matching-or-star construction makes every forbidden graph
    with two or more edges have linear-density limit at least 1/2. -/
lemma half_le_density_limit {W : Type*} [Fintype W] (H : SimpleGraph W)
    (he : 2 ≤ H.edgeFinset.card) {c : ℝ}
    (hc : Tendsto (density H) atTop (𝓝 c)) : (1 / 2 : ℝ) ≤ c := by
  have hfloor : Tendsto (fun n : ℕ => (((n / 2 : ℕ) : ℝ) / (n : ℝ)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using Indep713FanEdges.tendsto_petal_repetitions 0 2 (by decide)
  have hle : ∀ᶠ n : ℕ in atTop,
      (((n / 2 : ℕ) : ℝ) / (n : ℝ)) ≤ density H n := by
    filter_upwards with n
    have hn : (((n / 2 : ℕ) : ℝ)) ≤ (extremalNumber n H : ℝ) := by
      exact_mod_cast Indep713LinearLower.universal_linear_lower H he n
    exact div_le_div_of_nonneg_right hn (Nat.cast_nonneg n)
  exact le_of_tendsto_of_tendsto hfloor hc hle

/-- **General linear-limit theorem.** For every finite graph with at least two
    edges, a linear big-O bound on its extremal number implies a positive linear
    equivalent.  The coefficient is in fact at least 1/2.  No connectedness or
    bipartiteness assumptions are made. -/
theorem linear_equivalent_of_bigO {W : Type*} [Fintype W] (H : SimpleGraph W)
    (he : 2 ≤ H.edgeFinset.card)
    (hO : Asymptotics.IsBigO atTop
      (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ))) :
    ∃ c : ℝ, (1 / 2 : ℝ) ≤ c ∧
      Tendsto (density H) atTop (𝓝 c) ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => c * (n : ℝ)) := by
  classical
  obtain ⟨c, hc⟩ := density_tendsto_of_bigO H hO
  have hc_half := half_le_density_limit H he hc
  have hcpos : 0 < c := by linarith
  refine ⟨c, hc_half, hc, ?_⟩
  have hpos : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    exact ne_of_gt (mul_pos hcpos hnpos)
  apply (Asymptotics.isEquivalent_iff_tendsto_one hpos).2
  have hd := hc.div_const c
  rw [div_self (ne_of_gt hcpos)] at hd
  change Tendsto (fun n : ℕ => (extremalNumber n H : ℝ) / (c * (n : ℝ))) atTop (𝓝 1)
  convert hd using 1
  funext n
  dsimp [density]
  rw [mul_comm, div_mul_eq_div_div]

/-- A version with the power-law format in which the exponent is exactly 1. -/
theorem linear_power_valid_of_bigO {W : Type*} [Fintype W] (H : SimpleGraph W)
    (he : 2 ≤ H.edgeFinset.card)
    (hO : Asymptotics.IsBigO atTop
      (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ))) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) := by
  obtain ⟨c, hc, _, hequiv⟩ := linear_equivalent_of_bigO H he hO
  refine ⟨1, c, by norm_num, by linarith, ?_⟩
  simpa only [Real.rpow_one] using hequiv



end Indep713All
