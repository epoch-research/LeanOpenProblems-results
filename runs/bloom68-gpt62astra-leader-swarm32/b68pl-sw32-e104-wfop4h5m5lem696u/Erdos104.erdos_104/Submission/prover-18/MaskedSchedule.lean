import Submission.SeedRate

/-! # Native masked schedules on actual marks

Take `P` to be the sites and `E` to be the marks **after** restriction. Each
`inc e` is the full three-element row of `e`. A `Schedule` remembers the
actual mark of every link; no Hall reallocation or mark quotient is needed
when every two distinct sites have at most one common mark. The arbitrary
mask may depend on the whole selected list of marks at its owner.

Seed extraction is `Triple.masked_two_layer_seeds` with the uniform cost
bound `Rate.eventual_cost`. The resulting rule is the native `Triple.layer`
rule, so no decoding, regularity, or geometric hypothesis is hidden here.
-/

namespace Erdos104.Seed.MaskedSchedule

open Finset Triple

universe u v

variable {P : Type u} {E : Type v} [DecidableEq P] {L : ℕ}

/-- All actual marks on a site, with no reindexing or erasure of multiplicity. -/
def star [Fintype E] (inc : E → Finset P) (p : P) : Finset E :=
  univ.filter (fun e ↦ p ∈ inc e)

/-- The cap is on the actual labels `E`, not on the image finset of rows. -/
def PairCapOne [Fintype E] (inc : E → Finset P) : Prop :=
  ∀ p q : P, p ≠ q → (univ.filter (fun e ↦ p ∈ inc e ∧ q ∈ inc e)).card ≤ 1

/-- An incidence-level formulation useful when upstream already has a
uniqueness proof rather than a count. -/
theorem pairCapOne_iff [Fintype E] {inc : E → Finset P} : PairCapOne inc ↔
    ∀ {p q : P}, p ≠ q → ∀ {e f : E}, p ∈ inc e → q ∈ inc e →
      p ∈ inc f → q ∈ inc f → e = f := by
  constructor
  · intro hc p q hpq e f hpe hqe hpf hqf
    exact card_le_one_iff.mp (hc p q hpq)
      (mem_filter.mpr ⟨mem_univ _, hpe, hqe⟩) (mem_filter.mpr ⟨mem_univ _, hpf, hqf⟩)
  · intro h p q hpq
    apply card_le_one_iff.mpr
    intro e f he hf
    exact h hpq (mem_filter.mp he).2.1 (mem_filter.mp he).2.2
      (mem_filter.mp hf).2.1 (mem_filter.mp hf).2.2

/-- Alternative input: intersections of distinct mark rows have size at most one. -/
theorem pairCapOne_of_inter [Fintype E] {inc : E → Finset P}
    (hlin : ∀ e f, e ≠ f → (inc e ∩ inc f).card ≤ 1) : PairCapOne inc := by
  apply pairCapOne_iff.mpr
  intro p q hpq e f hpe hqe hpf hqf
  by_contra hef
  exact hpq (card_le_one_iff.mp (hlin e f hef) (mem_inter.mpr ⟨hpe, hpf⟩)
    (mem_inter.mpr ⟨hqe, hqf⟩))

/-- If linearity was expressed for *distinct row values*, an injective
mark-to-row map transfers it to cap one for the original marks. -/
theorem pairCapOne_of_injective_rows [Fintype E] {inc : E → Finset P}
    (hinj : Function.Injective inc)
    (hlin : ∀ e f, inc e ≠ inc f → (inc e ∩ inc f).card ≤ 1) : PairCapOne inc :=
  pairCapOne_of_inter (fun e f hef ↦ hlin e f (hinj.ne hef))

/-- Selected ordered lists of actual marks, and the native links read off
from their two other sites. The erasure equality preserves the entire row. -/
structure Schedule (inc : E → Finset P) (L : ℕ) where
  mark : P → Fin L ↪ E
  links : Links P L
  owner_mem : ∀ p i, p ∈ inc (mark p i)
  erase_owner : ∀ p i, (inc (mark p i)).erase p = {links.left p i, links.right p i}
  partners_ne : ∀ p i, links.left p i ≠ links.right p i

namespace Schedule
variable {inc : E → Finset P}

/-- Convenient form for transporting back to the three original incidence slots. -/
theorem row_eq (s : Schedule inc L) (p : P) (i : Fin L) :
    inc (s.mark p i) = {p, s.links.left p i, s.links.right p i} := by
  rw [← insert_erase (s.owner_mem p i), s.erase_owner]

theorem left_facts (s : Schedule inc L) (p : P) (i : Fin L) :
    s.links.left p i ≠ p ∧ s.links.left p i ∈ inc (s.mark p i) := by
  apply mem_erase.mp
  rw [s.erase_owner]; simp

theorem right_facts (s : Schedule inc L) (p : P) (i : Fin L) :
    s.links.right p i ≠ p ∧ s.links.right p i ∈ inc (s.mark p i) := by
  apply mem_erase.mp
  rw [s.erase_owner]; simp

/-- Build the native links *without changing the supplied order* of the two
partners in any selected mark. All three link axioms follow from pair-cap. -/
def ofPartners [Fintype E] (w : P → Fin L ↪ E) (left right : P → Fin L → P)
    (howner : ∀ p i, p ∈ inc (w p i))
    (herase : ∀ p i, (inc (w p i)).erase p = {left p i, right p i})
    (hne : ∀ p i, left p i ≠ right p i) (hcap : PairCapOne inc) : Schedule inc L := by
  have ht (p : P) (i : Fin L) : inc (w p i) = {p, left p i, right p i} := by
    rw [← insert_erase (howner p i), herase]
  have a (p : P) (i : Fin L) : left p i ≠ p ∧ left p i ∈ inc (w p i) := by
    apply mem_erase.mp; rw [herase]; simp
  have b (p : P) (i : Fin L) : right p i ≠ p ∧ right p i ∈ inc (w p i) := by
    apply mem_erase.mp; rw [herase]; simp
  let h : Links P L := {
    left := left
    right := right
    il := by
      intro p i j he
      apply (w p).injective
      exact pairCapOne_iff.mp hcap (a p i).1.symm (howner p i) (a p i).2 (howner p j)
        (by rw [he]; exact (a p j).2)
    ir := by
      intro p i j he
      apply (w p).injective
      exact pairCapOne_iff.mp hcap (b p i).1.symm (howner p i) (b p i).2 (howner p j)
        (by rw [he]; exact (b p j).2)
    pair_sep := by
      intro p q i j hl hr
      have ef : w p i = w q j := pairCapOne_iff.mp hcap (hne p i) (a p i).2 (b p i).2
        (by rw [hl]; exact (a q j).2) (by rw [hr]; exact (b q j).2)
      have hq : q ∈ ({p, left p i, right p i} : Finset P) := by
        rw [← ht, ef]; exact howner q j
      rcases mem_insert.mp hq with eq | mem
      · exact eq.symm
      · have : q ∈ (inc (w q j)).erase q := by rw [herase, ← hl, ← hr]; exact mem
        exact ((mem_erase.mp this).1 rfl).elim }
  exact ⟨w, h, howner, herase, hne⟩

/-- Choose an orientation on each already-selected row; the input mark list
itself is preserved definitionally. -/
noncomputable def ofMarks [Fintype E] (w : P → Fin L ↪ E) (hw : ∀ p i, p ∈ inc (w p i))
    (hthree : ∀ e, (inc e).card = 3) (hcap : PairCapOne inc) : Schedule inc L := by
  classical
  have two (p : P) (i : Fin L) : ((inc (w p i)).erase p).card = 2 := by
    rw [card_erase_of_mem (hw p i), hthree]
  choose a b hab he using fun p i ↦ card_eq_two.mp (two p i)
  exact ofPartners w a b hw he hab hcap

@[simp] theorem ofMarks_mark [Fintype E] (w : P → Fin L ↪ E) (hw : ∀ p i, p ∈ inc (w p i))
    (hthree : ∀ e, (inc e).card = 3) (hcap : PairCapOne inc) :
    (ofMarks w hw hthree hcap).mark = w := rfl

/-- The linearly many slots at each owner can be filled independently. No
chromatic factor, global loss or fresh mark type is needed. -/
noncomputable def ofDegree [Fintype E] (inc : E → Finset P) (L : ℕ)
    (hthree : ∀ e, (inc e).card = 3) (hcap : PairCapOne inc)
    (hdegree : ∀ p, L ≤ (star inc p).card) : Schedule inc L := by
  classical
  have choices (p : P) : ∃ w : Fin L ↪ E, ∀ i, p ∈ inc (w i) := by
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
      (show Fintype.card (Fin L) ≤ (star inc p).card by simpa using hdegree p)
    exact ⟨f, fun i ↦ (mem_filter.mp (hf ⟨i, rfl⟩)).2⟩
  choose w hw using choices
  exact ofMarks w hw hthree hcap

/-- Native depth-two validity for a mask that may depend on an entire selected star. -/
abbrev Covers (s : Schedule inc L) (Good : P → (Fin L ↪ E) → Finset (Trip (Fin L)))
    (S : Finset P) : Prop :=
  let G := fun p ↦ Good p (s.mark p)
  ∀ p, (layer s.links G (layer s.links G leaf)).valid S p

end Schedule

/-- Ordered slot of a native `Trip`. -/
def slot {X : Type*} (t : Trip X) : Fin 3 → X := ![t.1, t.2.1, t.2.2]

/-- For each of the three row slots, partner slot `0` means left and `1`
means right. This ordering is used at both levels. -/
def neighbor (h : Links P L) (p : P) (t : Trip (Fin L)) (a : Fin 3) : Fin 2 → P :=
  ![h.left p (slot t a), h.right p (slot t a)]

omit [DecidableEq P] in
/-- The exact indexed form of the native one-layer rule. -/
theorem layer_valid_iff {h : Links P L} {G : P → Finset (Trip (Fin L))} {R : Rule P}
    {S : Finset P} {p : P} : (layer h G R).valid S p ↔
      ∃ t ∈ G p, ∀ a b, R.valid S (neighbor h p t a b) := by
  constructor
  · rintro ⟨t, ht, ⟨a₀, b₀⟩, ⟨a₁, b₁⟩, a₂, b₂⟩
    refine ⟨t, ht, ?_⟩
    intro a b
    fin_cases a <;> fin_cases b <;> assumption
  · rintro ⟨t, ht, x⟩
    exact ⟨t, ht, ⟨x 0 0, x 0 1⟩, ⟨x 1 0, x 1 1⟩, x 2 0, x 2 1⟩

/-- An explicit certificate at one root: one ordered root triple, six
ordered child triples, and 36 (possibly repeated) leaf sites in `S`. Both
levels are checked against exactly the supplied owner-specific mask. -/
structure Tree (h : Links P L) (G : P → Finset (Trip (Fin L))) (S : Finset P) (p : P) where
  root : Trip (Fin L)
  root_mem : root ∈ G p
  child : Fin 3 → Fin 2 → Trip (Fin L)
  child_mem : ∀ a b, child a b ∈ G (neighbor h p root a b)
  leaf_mem : ∀ a b c d, neighbor h (neighbor h p root a b) (child a b) c d ∈ S

omit [DecidableEq P] in
/-- Equivalence with the transported native rule; this just unpacks the
witnesses and is not a second extraction algorithm. -/
theorem tree_iff_valid {h : Links P L} {G : P → Finset (Trip (Fin L))} {S : Finset P} {p : P} :
    Nonempty (Tree h G S p) ↔ (layer h G (layer h G leaf)).valid S p := by
  constructor
  · rintro ⟨tr⟩
    exact layer_valid_iff.mpr ⟨tr.root, tr.root_mem, fun a b ↦ layer_valid_iff.mpr
      ⟨tr.child a b, tr.child_mem a b, tr.leaf_mem a b⟩⟩
  · intro hv
    obtain ⟨root, hr, kids⟩ := layer_valid_iff.mp hv
    choose child hc hl using fun a b ↦ layer_valid_iff.mp (kids a b)
    exact ⟨⟨root, hr, child, hc, hl⟩⟩

/-- The actual seed as a subtype, indexed by row/partner/row/partner. -/
def Tree.seed {h : Links P L} {G : P → Finset (Trip (Fin L))} {S : Finset P} {p : P}
    (tr : Tree h G S p) (a : Fin 3) (b : Fin 2) (c : Fin 3) (d : Fin 2) : S :=
  ⟨_, tr.leaf_mem a b c d⟩

/-- Choose a completely explicit tree at each site, still on the original
mark schedule. This finite choice can be made before any coordinate evaluation. -/
noncomputable def Schedule.tree {inc : E → Finset P} (s : Schedule inc L)
    {Good : P → (Fin L ↪ E) → Finset (Trip (Fin L))} {S : Finset P}
    (hv : s.Covers Good S) (p : P) : Tree s.links (fun q ↦ Good q (s.mark q)) S p :=
  Classical.choice (tree_iff_valid.mpr (hv p))

/-- On a fixed native link family the uniform rate requires only density of
its own mask. In particular it need not be pulled back from endpoint-pair tests. -/
theorem uniform_for_links (d B : ℕ) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {P : Type u} [DecidableEq P] [Fintype P], n₀ ≤ Fintype.card P →
      ∀ {L : ℕ}, Fintype.card P ≤ d * L → ∀ (h : Links P L) (G : P → Finset (Trip (Fin L))),
        (∀ p, L ^ 3 ≤ B * (G p).card) → ∃ S : Finset P,
          (∀ p, (layer h G (layer h G leaf)).valid S p) ∧
          (S.card : ℝ) ≤ ε * Real.sqrt (Fintype.card P) := by
  obtain ⟨n₀, hc⟩ := Filter.eventually_atTop.mp (Rate.eventual_cost d B hε)
  refine ⟨n₀, ?_⟩
  intro P _ _ hn L hL h G hG
  obtain ⟨k, hk, hkL, hcost⟩ := hc (Fintype.card P) hn L hL
  obtain ⟨S, valid, sz⟩ := masked_two_layer_seeds hk hB hkL h G hG
  exact ⟨S, valid, sz.trans hcost⟩

/-- One cutoff depending only on `d, B, ε`. For each restricted linear
three-uniform event the theorem returns the same actual mark roster, native
links and a small set of sites certifying **every** root. -/
theorem uniform_masked_schedule (d B : ℕ) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {P : Type u} [DecidableEq P] [Fintype P], n₀ ≤ Fintype.card P →
      ∀ {L : ℕ}, Fintype.card P ≤ d * L → ∀ {E : Type v} [Fintype E] (inc : E → Finset P),
        (∀ e, (inc e).card = 3) → PairCapOne inc → (∀ p, L ≤ (star inc p).card) →
        ∀ (Good : P → (Fin L ↪ E) → Finset (Trip (Fin L))),
          (∀ p (w : Fin L ↪ E), (∀ i, p ∈ inc (w i)) → L ^ 3 ≤ B * (Good p w).card) →
          ∃ (s : Schedule inc L) (S : Finset P), s.Covers Good S ∧
            (S.card : ℝ) ≤ ε * Real.sqrt (Fintype.card P) := by
  obtain ⟨n₀, hs⟩ := uniform_for_links.{u} d B hB hε
  refine ⟨n₀, ?_⟩
  intro P _ _ hn L hL E _ inc hthree hcap hdegree Good hGood
  let s := Schedule.ofDegree inc L hthree hcap hdegree
  obtain ⟨S, valid, sz⟩ := hs hn hL s.links (fun p ↦ Good p (s.mark p))
    (fun p ↦ hGood p (s.mark p) (s.owner_mem p))
  exact ⟨s, S, valid, sz⟩

end Erdos104.Seed.MaskedSchedule
