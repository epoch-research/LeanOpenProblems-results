import FormalConjecturesUtil

/-!
# Lifting through almost-full finite graph cells

`DenseCells J G C` bounds *ordered missing pairs* on each base edge, with
error at most `1 / 10^9`. No regularity is required of individual rows.
The estimates are in natural numbers; in particular there is no rounding
convention or divisibility assumption. A bag may even be empty. Fresh-bag
existence uses positive degree at the particular base vertex being extended.
-/

namespace Wire713.WireCell

open Finset
open scoped Classical

variable {I V : Type*}

/-- Points in the target bag which this sheet misses. -/
noncomputable def missed (G : SimpleGraph V) (v : V) (t : Finset V) : Finset V :=
  t.filter fun u ↦ ¬ G.Adj v u

/-- Number of ordered missing pairs in the cell, by rows. -/
noncomputable def missCount (G : SimpleGraph V) (s t : Finset V) : ℕ :=
  ∑ v ∈ s, (missed G v t).card

/-- Density hypothesis only on the edges of the current (possibly peeled) base. -/
def DenseCells (J : SimpleGraph I) (G : SimpleGraph V) (C : I → Finset V) : Prop :=
  ∀ ⦃i j⦄, J.Adj i j → 1000000000 * missCount G (C i) (C j) ≤ (C i).card * (C j).card

/-- Row deficiency is at most a `1/q` fraction of this particular bag. -/
def RowDense (G : SimpleGraph V) (q : ℕ) (v : V) (t : Finset V) : Prop :=
  q * (missed G v t).card ≤ t.card

/-- In a specified cell, sheets which are not dense into its other bag. -/
noncomputable def badRows (G : SimpleGraph V) (q : ℕ) (s t : Finset V) : Finset V :=
  s.filter fun v ↦ ¬ RowDense G q v t

-- The sets above are canonical. Statements involving Mathlib's external
-- finsets/counts admit the caller's decidability and local-finiteness instances.
private noncomputable abbrev stdRow (G : SimpleGraph V) (v : V) : DecidablePred (G.Adj v) :=
  inferInstance
private noncomputable abbrev stdNonedge (G : SimpleGraph V) : DecidableRel (fun x y ↦ ¬G.Adj x y) :=
  inferInstance

/-- Row density directly as a lower bound on the number of adjacent sheets. -/
theorem rowDense_iff {G : SimpleGraph V} {q : ℕ} {v : V} {t : Finset V}
    [d : DecidablePred (G.Adj v)] (hq : 0 < q) :
    RowDense G q v t ↔ (q - 1) * t.card ≤ q * (t.filter (G.Adj v)).card := by
  have eq : d = stdRow G v := Subsingleton.elim _ _
  subst d
  have h := card_filter_add_card_filter_not (s := t) (G.Adj v)
  change (t.filter (G.Adj v)).card + (missed G v t).card = t.card at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [RowDense, ← h]
  simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_add]
  omega

theorem missCount_eq_interedges (G : SimpleGraph V) [d : DecidableRel (fun x y ↦ ¬G.Adj x y)]
    (s t : Finset V) :
    missCount G s t = (Rel.interedges (fun x y ↦ ¬G.Adj x y) s t).card := by
  have eq : d = stdNonedge G := Subsingleton.elim _ _
  subst d
  simp only [missCount, missed, Rel.interedges, card_filter, sum_product]

/-- Bridge to Mathlib's ordinary (present) interedge count. -/
theorem interedges_add_missCount (G : SimpleGraph V) [DecidableRel G.Adj] (s t : Finset V) :
    (G.interedges s t).card + missCount G s t = s.card * t.card := by
  rw [missCount_eq_interedges]
  exact Rel.card_interedges_add_card_interedges_compl G.Adj s t

/-- Construct the integer hypothesis from the real near-full density cutoff. -/
theorem denseCells_of_edgeDensity {J : SimpleGraph I} {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : I → Finset V}
    (h : ∀ ⦃i j⦄, J.Adj i j →
      1 - 1 / (1000000000 : ℝ) ≤ (G.edgeDensity (C i) (C j) : ℝ)) : DenseCells J G C := by
  intro i j hij
  have hm := interedges_add_missCount G (C i) (C j)
  by_cases hz : (C i).card * (C j).card = 0
  · omega
  have hp : 0 < ((C i).card : ℝ) * (C j).card := by exact_mod_cast Nat.pos_of_ne_zero hz
  have he := h hij
  rw [SimpleGraph.edgeDensity_def] at he
  push_cast at he
  have hd := (le_div_iff₀ hp).mp he
  have hm' : ((G.interedges (C i) (C j)).card : ℝ) + (missCount G (C i) (C j) : ℝ) =
      ((C i).card : ℝ) * (C j).card := by exact_mod_cast hm
  have hr : (1000000000 : ℝ) * (missCount G (C i) (C j) : ℝ) ≤
      ((C i).card : ℝ) * (C j).card := by linarith
  exact_mod_cast hr

/- ### Counting exceptions, first by rows and then by bags -/

/-- Elementary finite Markov bound with a strict test for exceptions. The strict
inequality also handles a zero denominator. -/
private theorem count_exceptions {α : Type*} (s : Finset α) (f : α → ℕ) (b q cap : ℕ)
    (h : b * (q * ∑ x ∈ s, f x) ≤ s.card * cap) :
    b * (s.filter fun x ↦ ¬ q * f x ≤ cap).card ≤ s.card := by
  let t := s.filter fun x ↦ ¬ q * f x ≤ cap
  change b * t.card ≤ s.card
  by_contra hn
  replace hn := lt_of_not_ge hn
  have hb : 0 < b := Nat.pos_of_ne_zero fun e ↦ by simp [e] at hn
  have ht : t.Nonempty := card_ne_zero.mp fun e ↦ by simp [e] at hn
  have hlt : t.card * cap < q * ∑ x ∈ s, f x := calc
    _ = ∑ _x ∈ t, cap := by simp
    _ < ∑ x ∈ t, q * f x := sum_lt_sum_of_nonempty ht fun x hx ↦
      lt_of_not_ge (mem_filter.mp hx).2
    _ ≤ ∑ x ∈ s, q * f x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
    _ = _ := (mul_sum ..).symm
  have hc := (Nat.mul_le_mul_right cap hn.le).trans_lt (by
    rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hlt hb)
  exact (not_lt_of_ge h) hc

theorem badRows_card {J : SimpleGraph I} {G : SimpleGraph V} {C : I → Finset V}
    (h : DenseCells J G C) {i j : I} (hij : J.Adj i j) (b q : ℕ)
    (hbq : b * q ≤ 1000000000) : b * (badRows G q (C i) (C j)).card ≤ (C i).card := by
  have e : badRows G q (C i) (C j) =
      (C i).filter fun v ↦ ¬ q * (missed G v (C j)).card ≤ (C j).card := by
    ext x; simp [badRows, RowDense]
  rw [e]
  apply count_exceptions (C i) (fun v ↦ (missed G v (C j)).card) b q (C j).card
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ hbq).trans (h hij)

variable [Fintype I]

private noncomputable abbrev stdNeighbors (J : SimpleGraph I) (i : I) : Fintype (J.neighborSet i) :=
  inferInstance

/-- Base neighbors into which the sheet is not 19/20-dense. -/
noncomputable def badBags (J : SimpleGraph I) (G : SimpleGraph V) (C : I → Finset V)
    (i : I) (v : V) : Finset I :=
  (J.neighborFinset i).filter fun j ↦ ¬ RowDense G 20 v (C j)

/-- The good sheets, defined in terms of the *fraction of bags*, not weighted by bag size. -/
noncomputable def good (J : SimpleGraph I) (G : SimpleGraph V) (C : I → Finset V) (i : I) :
    Finset V := (C i).filter fun v ↦ 20 * (badBags J G C i v).card ≤ J.degree i

variable {J : SimpleGraph I} {G : SimpleGraph V} {C : I → Finset V} {i j : I} {u v w : V}

@[simp] theorem mem_good [d : Fintype (J.neighborSet i)] : v ∈ good J G C i ↔
    v ∈ C i ∧ 20 * (badBags J G C i v).card ≤ J.degree i := by
  have eq : d = stdNeighbors J i := Subsingleton.elim _ _
  subst d
  exact mem_filter

theorem good_subset : good J G C i ⊆ C i := filter_subset _ _

/-- The key transpose of the row-exception counts. -/
theorem sum_badBags (J : SimpleGraph I) (G : SimpleGraph V) (C : I → Finset V) (i : I)
    [d : Fintype (J.neighborSet i)] :
    ∑ v ∈ C i, (badBags J G C i v).card =
      ∑ j ∈ J.neighborFinset i, (badRows G 20 (C i) (C j)).card := by
  have eq : d = stdNeighbors J i := Subsingleton.elim _ _
  subst d
  simp only [badBags, badRows, card_filter]
  exact sum_comm

/-- At least 19/20 of each bag is good (all are good at an isolated base vertex). -/
theorem good_card (h : DenseCells J G C) (i : I) :
    19 * (C i).card ≤ 20 * (good J G C i).card := by
  have he : 20 * (20 * ∑ v ∈ C i, (badBags J G C i v).card) ≤ (C i).card * J.degree i := calc
    _ = ∑ j ∈ J.neighborFinset i, 400 * (badRows G 20 (C i) (C j)).card := by
      rw [sum_badBags, ← mul_sum, ← Nat.mul_assoc]
    _ ≤ ∑ _j ∈ J.neighborFinset i, (C i).card := sum_le_sum fun j hj ↦
      badRows_card h ((J.mem_neighborFinset i j).mp hj) 400 20 (by decide)
    _ = _ := by simp [Nat.mul_comm]
  have hb := count_exceptions (C i) (fun v ↦ (badBags J G C i v).card) 20 20 (J.degree i) he
  have hc := card_filter_add_card_filter_not (s := C i)
    (fun v ↦ 20 * (badBags J G C i v).card ≤ J.degree i)
  unfold good
  omega

/-- Each good sheet is dense into at least 19/20 of the neighboring bags. -/
theorem many_dense_bags [d : Fintype (J.neighborSet i)] (hv : v ∈ good J G C i) :
    19 * J.degree i ≤ 20 * ((J.neighborFinset i).filter fun j ↦ RowDense G 20 v (C j)).card := by
  have eq : d = stdNeighbors J i := Subsingleton.elim _ _
  subst d
  have hb := (mem_good.mp hv).2
  have hc := card_filter_add_card_filter_not (s := J.neighborFinset i)
    (fun j ↦ RowDense G 20 v (C j))
  change _ + (badBags J G C i v).card = J.degree i at hc
  omega

/- ### Fresh neighbor bags for wires and books -/

private theorem two_losses {α : Type*} {s t : Finset α} (hst : s ⊆ t) (p q : α → Prop) :
    s.card ≤ (s.filter fun x ↦ p x ∧ q x).card + (t.filter fun x ↦ ¬p x).card +
      (t.filter fun x ↦ ¬q x).card := by
  let a := s.filter fun x ↦ p x ∧ q x
  let b := t.filter fun x ↦ ¬p x
  let c := t.filter fun x ↦ ¬q x
  have cover : s ⊆ a ∪ b ∪ c := by
    intro x hx
    by_cases hp : p x <;> by_cases hq : q x <;> simp [a, b, c, hx, hst hx, hp, hq]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- Fresh neighboring bags into which both sheets are dense. -/
noncomputable def freshBags (J : SimpleGraph I) (G : SimpleGraph V) (C : I → Finset V)
    (i : I) (used : Finset I) (v w : V) : Finset I :=
  ((J.neighborFinset i) \ used).filter fun j ↦ RowDense G 20 v (C j) ∧ RowDense G 20 w (C j)

@[simp] theorem mem_freshBags {used : Finset I} : j ∈ freshBags J G C i used v w ↔
    J.Adj i j ∧ j ∉ used ∧ RowDense G 20 v (C j) ∧ RowDense G 20 w (C j) := by
  simp [freshBags, and_assoc]

/-- At most one tenth of the degree in used bags leaves at least four fifths available. -/
theorem freshBags_card [d : Fintype (J.neighborSet i)] (hv : v ∈ good J G C i) (hw : w ∈ good J G C i) {used : Finset I}
    (hused : 10 * used.card ≤ J.degree i) :
    4 * J.degree i ≤ 5 * (freshBags J G C i used v w).card := by
  have eq : d = stdNeighbors J i := Subsingleton.elim _ _
  subst d
  have hv' := (mem_good.mp hv).2
  have hw' := (mem_good.mp hw).2
  have h := two_losses (s := J.neighborFinset i \ used) (t := J.neighborFinset i) sdiff_subset
    (fun j ↦ RowDense G 20 v (C j)) (fun j ↦ RowDense G 20 w (C j))
  change _ ≤ (freshBags J G C i used v w).card + (badBags J G C i v).card +
    (badBags J G C i w).card at h
  have hs := card_le_card_sdiff_add_card (s := J.neighborFinset i) (t := used)
  rw [J.card_neighborFinset_eq_degree] at hs
  omega

/-- The common good neighbors in one proposed bag. -/
noncomputable def commonGood (J : SimpleGraph I) (G : SimpleGraph V) (C : I → Finset V)
    (j : I) (v w : V) : Finset V := (good J G C j).filter fun u ↦ G.Adj v u ∧ G.Adj w u

@[simp] theorem mem_commonGood : u ∈ commonGood J G C j v w ↔
    u ∈ good J G C j ∧ G.Adj v u ∧ G.Adj w u := mem_filter

theorem commonGood_card (h : DenseCells J G C) (hv : RowDense G 20 v (C j))
    (hw : RowDense G 20 w (C j)) : 17 * (C j).card ≤ 20 * (commonGood J G C j v w).card := by
  have hg := good_card h j
  have hc := two_losses (good_subset (J := J) (G := G) (C := C) (i := j)) (G.Adj v) (G.Adj w)
  change _ ≤ (commonGood J G C j v w).card + (missed G v (C j)).card + (missed G w (C j)).card at hc
  unfold RowDense at hv hw
  omega

/-- Find a fresh base neighbor for a wire with both ports in the same bag. -/
theorem fresh_common [Fintype (J.neighborSet i)] (h : DenseCells J G C) (hv : v ∈ good J G C i) (hw : w ∈ good J G C i)
    (hd : 0 < J.degree i) {used : Finset I} (hused : 10 * used.card ≤ J.degree i) :
    ∃ j, J.Adj i j ∧ j ∉ used ∧ RowDense G 20 v (C j) ∧ RowDense G 20 w (C j) ∧
      17 * (C j).card ≤ 20 * (commonGood J G C j v w).card := by
  have hc := freshBags_card hv hw hused
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (freshBags J G C i used v w).card by omega)
  obtain ⟨hij, hfree, hvj, hwj⟩ := mem_freshBags.mp hj
  exact ⟨j, hij, hfree, hvj, hwj, commonGood_card h hvj hwj⟩

/-- Good adjacent outer endpoints in `j` whose rows are also dense back into `i`. -/
noncomputable def bookChoices (J : SimpleGraph I) (G : SimpleGraph V) (C : I → Finset V)
    (i j : I) (v : V) : Finset V :=
  (good J G C j).filter fun u ↦ G.Adj v u ∧ RowDense G 20 u (C i)

@[simp] theorem mem_bookChoices : u ∈ bookChoices J G C i j v ↔
    u ∈ good J G C j ∧ G.Adj v u ∧ RowDense G 20 u (C i) := mem_filter

theorem bookChoices_card (h : DenseCells J G C) (hij : J.Adj i j) (hv : RowDense G 20 v (C j)) :
    17 * (C j).card ≤ 20 * (bookChoices J G C i j v).card := by
  have hg := good_card h j
  have hb := badRows_card h hij.symm 20 20 (by decide)
  have hc := two_losses (good_subset (J := J) (G := G) (C := C) (i := j)) (G.Adj v)
    (fun u ↦ RowDense G 20 u (C i))
  change _ ≤ (bookChoices J G C i j v).card + (missed G v (C j)).card +
    (badRows G 20 (C j) (C i)).card at hc
  unfold RowDense at hv
  omega

/-- Find a fresh base bag and many possible reciprocal book endpoints in it. -/
theorem fresh_book [Fintype (J.neighborSet i)] (h : DenseCells J G C) (hv : v ∈ good J G C i) (hd : 0 < J.degree i)
    {used : Finset I} (hused : 10 * used.card ≤ J.degree i) :
    ∃ j, J.Adj i j ∧ j ∉ used ∧ RowDense G 20 v (C j) ∧
      17 * (C j).card ≤ 20 * (bookChoices J G C i j v).card := by
  obtain ⟨j, hij, hfree, hjv, _, _⟩ := fresh_common h hv hv hd hused
  exact ⟨j, hij, hfree, hjv, bookChoices_card h hij hjv⟩

/- ### Assigning all seed flags simultaneously -/

variable {A : Type*}

/-- Over a fixed old core, strengthen a good sheet's row bound just in the
prescribed neighboring old bags. This preselection does not assume that the
original good pools are superregular across a prescribed seed flag. -/
noncomputable def seedPool (J : SimpleGraph I) (G : SimpleGraph V) (C : I → Finset V)
    (k : A → I) (core : Finset A) (i : I) : Finset V :=
  good J G C i \ (core.filter fun a ↦ J.Adj i (k a)).biUnion
    (fun a ↦ badRows G 1000 (C i) (C (k a)))

@[simp] theorem mem_seedPool {k : A → I} {core : Finset A} :
    v ∈ seedPool J G C k core i ↔ v ∈ good J G C i ∧
      ∀ a ∈ core, J.Adj i (k a) → RowDense G 1000 v (C (k a)) := by
  simp only [seedPool, mem_sdiff, mem_biUnion, badRows, mem_filter]
  constructor
  · rintro ⟨hv, he⟩
    refine ⟨hv, fun a ha hij ↦ ?_⟩
    by_contra hrow
    exact he ⟨a, ⟨ha, hij⟩, good_subset hv, hrow⟩
  · rintro ⟨hv, hr⟩
    exact ⟨hv, fun ⟨a, ⟨ha, hij⟩, _, hn⟩ ↦ hn (hr a ha hij)⟩

private theorem scaled_union {α β : Type*} (s : Finset α) (f : α → Finset β) (q n : ℕ)
    (h : ∀ a ∈ s, q * (f a).card ≤ n) : q * (s.biUnion f).card ≤ s.card * n := calc
  _ ≤ q * ∑ a ∈ s, (f a).card := Nat.mul_le_mul_left _ card_biUnion_le
  _ = ∑ a ∈ s, q * (f a).card := mul_sum ..
  _ ≤ ∑ _a ∈ s, n := sum_le_sum h
  _ = _ := by simp

/-- More than nine tenths survive even the stricter designated row tests. -/
theorem seedPool_card (h : DenseCells J G C) (k : A → I) (core : Finset A) (hc : core.card ≤ 33)
    (i : I) : 917 * (C i).card ≤ 1000 * (seedPool J G C k core i).card := by
  let near := core.filter fun a ↦ J.Adj i (k a)
  let bad := fun a ↦ badRows G 1000 (C i) (C (k a))
  have hn : near.card ≤ 33 := (card_filter_le ..).trans hc
  have he : 1000 * (near.biUnion bad).card ≤ 33 * (C i).card :=
    (scaled_union near bad 1000 (C i).card (fun a ha ↦
      badRows_card h (mem_filter.mp ha).2 1000 1000 (by decide))).trans (Nat.mul_le_mul_right _ hn)
  have hp := card_le_card_sdiff_add_card (s := good J G C i) (t := near.biUnion bad)
  change _ ≤ (seedPool J G C k core i).card + (near.biUnion bad).card at hp
  have hg := good_card h i
  omega

variable [Fintype A]

/-- Total number of labels prescribed at each bag, including non-seed padding labels. -/
noncomputable def load (k : A → I) (i : I) : ℕ := (univ.filter fun a ↦ k a = i).card

omit [Fintype I] in
theorem load_pos (k : A → I) (a : A) : 0 < load k (k a) :=
  card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

/-- One greedy seed step, valid with all earlier assignments fixed. Only their
seed-pool membership is needed: at most 33 exceptional adjacency sets and the
used sheets *at the designated bag* must be avoided. -/
theorem exists_seed_next (h : DenseCells J G C) (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (k : A → I) (core : Finset A) (hc : core.card ≤ 33)
    (hl : ∀ i, 5 * load k i ≤ 4 * (C i).card) (S : Finset A) (f : A → V)
    (hf : ∀ b ∈ S, f b ∈ seedPool J G C k core (k b)) (a : A) :
    ∃ v ∈ seedPool J G C k core (k a), (∀ b ∈ S, v ≠ f b) ∧
      ∀ b ∈ S, b ∈ core → a ∈ core → J.Adj (k b) (k a) → G.Adj (f b) v := by
  let i := k a
  let here := (S.filter fun b ↦ k b = i).image f
  let nbr := core.filter fun b ↦ b ∈ S ∧ a ∈ core ∧ J.Adj (k b) i
  let block := nbr.biUnion fun b ↦ missed G (f b) (C i)
  have hh : here.card ≤ load k i := card_image_le.trans (card_le_card (by
    intro x hx; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩))
  have hn : nbr.card ≤ 33 := (card_filter_le ..).trans hc
  have hb : 1000 * block.card ≤ 33 * (C i).card := by
    refine (scaled_union nbr _ 1000 (C i).card ?_).trans (Nat.mul_le_mul_right _ hn)
    intro b hbn
    obtain ⟨_, hbS, hac, hbi⟩ := mem_filter.mp hbn
    exact (mem_seedPool.mp (hf b hbS)).2 a hac hbi
  have ht : ¬ seedPool J G C k core i ⊆ here ∪ block := by
    intro hsub
    have hsize := (card_le_card hsub).trans (card_union_le here block)
    have hp := seedPool_card h k core hc i
    have hload := hl i
    have hpos : 0 < load k i := load_pos k a
    omega
  obtain ⟨v, hv, hnmem⟩ := not_subset.mp ht
  have hvi : v ∈ C i := good_subset (mem_seedPool.mp hv).1
  refine ⟨v, hv, ?_, ?_⟩
  · intro b hb eq
    by_cases hbi : k b = i
    · exact hnmem (mem_union_left _ (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hbi⟩, eq.symm⟩))
    · exact (disjoint_left.mp (hd hbi)) (good_subset (mem_seedPool.mp (hf b hb)).1) (eq ▸ hvi)
  · intro b hb hbc hac hab
    by_contra hnedge
    exact hnmem (mem_union_right _ (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hbc, hb, hac, hab⟩,
      mem_filter.mpr ⟨hvi, hnedge⟩⟩))

/-- Direct finite selection (no independence assumption). Assign every label
injectively, preserving *all* base edges on the core. In particular this
simultaneously enforces any prescribed 26 seed flags on at most 33 labels. -/
theorem exists_seedPool_sheets (h : DenseCells J G C) (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (k : A → I) (core : Finset A) (hc : core.card ≤ 33)
    (hl : ∀ i, 5 * load k i ≤ 4 * (C i).card) :
    ∃ f : A ↪ V, (∀ a, f a ∈ seedPool J G C k core (k a)) ∧
      ∀ a ∈ core, ∀ b ∈ core, J.Adj (k a) (k b) → G.Adj (f a) (f b) := by
  have init (a : A) : (C (k a)).Nonempty := by
    have hpos := load_pos k a
    have hsize := hl (k a)
    exact card_pos.mp (by omega)
  have assign (S : Finset A) : ∃ f : A → V, Set.InjOn f (S : Set A) ∧
      (∀ a ∈ S, f a ∈ seedPool J G C k core (k a)) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ∈ core → b ∈ core → J.Adj (k a) (k b) → G.Adj (f a) (f b) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun a ↦ (init a).choose, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨f, hinj, hf, hflags⟩ := ih
      obtain ⟨v, hv, hfresh, hedge⟩ := exists_seed_next h hd k core hc hl S f hf a
      let g := Function.update f a v
      have ga : g a = v := Function.update_self ..
      have gold (b : A) (hb : b ∈ S) : g b = f b :=
        Function.update_of_ne (show b ≠ a from fun eq ↦ ha (eq ▸ hb)) ..
      refine ⟨g, ?_, ?_, ?_⟩
      · rw [coe_insert, Set.injOn_insert (show a ∉ (S : Set A) from ha)]
        refine ⟨hinj.congr (fun x hx ↦ (gold x hx).symm), ?_⟩
        rintro ⟨b, hb, hba⟩
        exact hfresh b hb (ga ▸ (gold b hb ▸ hba.symm))
      · intro b hb
        rcases mem_insert.mp hb with rfl | hb
        · simpa only [ga] using hv
        · simpa only [gold b hb] using hf b hb
      · intro x hx y hy hxc hyc hxy
        rcases mem_insert.mp hx with hxa | hxS
        · subst x
          have hyS := (mem_insert.mp hy).resolve_left (fun e ↦ hxy.ne (congrArg k e.symm))
          rw [ga, gold _ hyS]; exact (hedge _ hyS hyc hxc hxy.symm).symm
        · rcases mem_insert.mp hy with hya | hyS
          · subst y; rw [gold _ hxS, ga]; exact hedge _ hxS hxc hyc hxy
          · rw [gold _ hxS, gold _ hyS]; exact hflags _ hxS _ hyS hxc hyc hxy
  obtain ⟨f, hf, hp, he⟩ := assign univ
  refine ⟨⟨f, by simpa using hf⟩, fun a ↦ hp a (mem_univ a), ?_⟩
  exact fun a ha b hb ↦ he a (mem_univ a) b (mem_univ b) ha hb

/-- Public good-pool form of bounded simultaneous seed assignment. -/
theorem exists_seed_sheets (h : DenseCells J G C) (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (k : A → I) (core : Finset A) (hc : core.card ≤ 33)
    (hl : ∀ i, 5 * load k i ≤ 4 * (C i).card) :
    ∃ f : A ↪ V, (∀ a, f a ∈ good J G C (k a)) ∧
      ∀ a ∈ core, ∀ b ∈ core, J.Adj (k a) (k b) → G.Adj (f a) (f b) := by
  obtain ⟨f, hf, he⟩ := exists_seedPool_sheets h hd k core hc hl
  exact ⟨f, fun a ↦ (mem_seedPool.mp (hf a)).1, he⟩

/-- Version for up to three groups of `L` sheet labels per bag. `L` is a
group size, not the lower bound on bag sizes: the latter must leave slack. -/
theorem exists_seed_sheets_three (h : DenseCells J G C) (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (k : A → I) (core : Finset A) (hc : core.card ≤ 33) (L : ℕ)
    (hl : ∀ i, load k i ≤ 3 * L) (hroom : ∀ i, 15 * L ≤ 4 * (C i).card) :
    ∃ f : A ↪ V, (∀ a, f a ∈ good J G C (k a)) ∧
      ∀ a ∈ core, ∀ b ∈ core, J.Adj (k a) (k b) → G.Adj (f a) (f b) :=
  exists_seed_sheets h hd k core hc fun i ↦ by have := hl i; have := hroom i; omega

end Wire713.WireCell
