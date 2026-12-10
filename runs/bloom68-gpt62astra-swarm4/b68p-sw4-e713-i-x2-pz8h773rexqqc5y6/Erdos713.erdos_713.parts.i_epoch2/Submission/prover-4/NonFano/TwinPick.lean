import Mathlib

/-!
# Picking full twin classes from favorite lists

A center `w` exhibits a list `s` on an ordered pair of its neighbors when the common
neighborhood of that pair is exactly `s`. The two coordinates may coincide. Given a
favorite nine-element list at each center of `X`, keep precisely the centers whose
lists stay inside `X`. The estimates count pairs (not distinct lists), so repetitions
of a favorite among several centers do not invalidate the loss bound.
-/

namespace NonFano.TwinPick

open Finset
open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered pairs of neighbors of `w` not exhibiting the list `s`. -/
def badPairs (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (s : Finset V) : Finset (V × V) :=
  ((G.neighborFinset w).product (G.neighborFinset w)).filter
    (fun p => G.neighborFinset p.1 ∩ G.neighborFinset p.2 ≠ s)

/-- Ordered pairs of neighbors of `w` exhibiting precisely the list `s`. -/
def goodPairs (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (s : Finset V) : Finset (V × V) :=
  ((G.neighborFinset w).product (G.neighborFinset w)).filter
    (fun p => G.neighborFinset p.1 ∩ G.neighborFinset p.2 = s)

/-- The (absolute) error budget counts pairs in units of `d²`. -/
structure IsFavorite (G : SimpleGraph V) [DecidableRel G.Adj] (d u : ℝ) (w : V) (s : Finset V) : Prop where
  card_eq : s.card = 9
  self_mem : w ∈ s
  bad_le : ((badPairs G w s).card : ℝ) ≤ u * d ^ 2

/-- Keep the centered lists that avoid all initially exceptional vertices. -/
def survivors (X : Finset V) (S : V → Finset V) : Finset V := X.filter (fun w => S w ⊆ X)

/-- A union of entire favorite nine-sets, with an absolute loss bound and uniformly
small within-class neighborhood symmetric differences. -/
structure IsTwinSelection (G : SimpleGraph V) [DecidableRel G.Adj] (d u : ℝ)
    (X : Finset V) (S : V → Finset V) (T : Finset V) : Prop where
  subset : T ⊆ X
  discard_le : (Finset.univ \ T).card ≤ 73 * (Finset.univ \ X).card
  block_card : ∀ w ∈ T, (S w).card = 9
  mem_block : ∀ w ∈ T, w ∈ S w
  block_subset : ∀ w ∈ T, S w ⊆ T
  agree : ∀ w ∈ T, ∀ z ∈ S w, S z = S w
  symmDiff_le : ∀ w ∈ T, ∀ z ∈ S w,
    (((G.neighborFinset w) ∆ (G.neighborFinset z)).card : ℝ) ≤ 4 * u * d

section Local

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d u : ℝ} {w z : V} {s t : Finset V}

private lemma in_square_iff (p : V × V) (v : V) :
    p ∈ (G.neighborFinset v).product (G.neighborFinset v) ↔
      v ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 := by
  simp only [product_eq_sprod, mem_product, mem_inter, SimpleGraph.mem_neighborFinset]
  exact and_congr (G.adj_comm _ _) (G.adj_comm _ _)

/-- Every exhibited pair is also an ordered neighbor pair at *every* vertex on its list. -/
lemma goodPairs_subset_square (hz : z ∈ s) :
    goodPairs G w s ⊆ (G.neighborFinset z).product (G.neighborFinset z) := by
  intro p hp
  have he := (mem_filter.mp hp).2
  exact (in_square_iff (G := G) p z).2 (he.symm ▸ hz)

lemma card_goodPairs_add_badPairs (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (s : Finset V) :
    (goodPairs G w s).card + (badPairs G w s).card = G.degree w ^ 2 := by
  unfold goodPairs badPairs
  rw [card_filter_add_card_filter_not, product_eq_sprod, card_product, SimpleGraph.card_neighborFinset_eq_degree, sq]

omit [DecidableEq V] in
private lemma degree_lower (hd : 0 < d) (hu : u ≤ 1 / 16)
    (hlo : (1 - u) * d ≤ (G.degree w : ℝ)) : 3/4 * d ≤ (G.degree w : ℝ) := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hd.le) hlo
  linarith only [hu]

/-- Every good center supplies at least `d²/2` pairs exhibiting its own list. -/
lemma IsFavorite.goodPairs_lower (h : IsFavorite G d u w s) (hd : 0 < d) (hu : u ≤ 1 / 16)
    (hlo : (1 - u) * d ≤ (G.degree w : ℝ)) : d ^ 2 / 2 ≤ ((goodPairs G w s).card : ℝ) := by
  have htotal : ((goodPairs G w s).card : ℝ) + (badPairs G w s).card = (G.degree w : ℝ) ^ 2 := by
    exact_mod_cast card_goodPairs_add_badPairs G w s
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3/4 * d) (degree_lower hd hu hlo) 2
  nlinarith only [htotal, hsq, h.bad_le, mul_le_mul_of_nonneg_right hu (sq_nonneg d)]

/-- If `z` is on `w`'s list, the good pairs at `w` are pairs in the common
neighborhood. They cannot all be exceptions at `z`, so the two favorites agree. -/
lemma IsFavorite.eq_of_mem (hw : IsFavorite G d u w s) (hz : IsFavorite G d u z t)
    (hd : 0 < d) (hu : u ≤ 1 / 16) (hlo : (1 - u) * d ≤ (G.degree w : ℝ))
    (hzs : z ∈ s) : t = s := by
  by_contra hne
  have hsub : goodPairs G w s ⊆ badPairs G z t := by
    intro p hp
    refine mem_filter.mpr ⟨goodPairs_subset_square hzs hp, ?_⟩
    exact fun he => hne (he.symm.trans (mem_filter.mp hp).2)
  have hc : ((goodPairs G w s).card : ℝ) ≤ (badPairs G z t).card := by
    exact_mod_cast card_le_card hsub
  nlinarith only [hw.goodPairs_lower hd hu hlo, hc, hz.bad_le,
    mul_le_mul_of_nonneg_right hu (sq_nonneg d), sq_pos_of_pos hd]

/-- An absent neighbor `x` costs a whole row of `degree w` exceptional ordered pairs.
This one-sided conclusion does not require `z` to be good. -/
lemma IsFavorite.sdiff_le (hw : IsFavorite G d u w s) (hd : 0 < d) (hu : u ≤ 1 / 16)
    (hlo : (1 - u) * d ≤ (G.degree w : ℝ)) (hzs : z ∈ s) :
    (((G.neighborFinset w) \ (G.neighborFinset z)).card : ℝ) ≤ 2 * u * d := by
  have hsub : ((G.neighborFinset w) \ (G.neighborFinset z)).product (G.neighborFinset w) ⊆
      badPairs G w s := by
    intro p hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    obtain ⟨hxw, hxz⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hxw, hy⟩, ?_⟩
    intro he
    exact hxz (mem_product.mp ((in_square_iff (G := G) p z).2 (he.symm ▸ hzs))).1
  have hc : (((G.neighborFinset w) \ (G.neighborFinset z)).card : ℝ) * G.degree w ≤
      (badPairs G w s).card := by
    have h := card_le_card hsub
    rw [product_eq_sprod, card_product, SimpleGraph.card_neighborFinset_eq_degree] at h
    exact_mod_cast h
  have hdeg : d / 2 ≤ (G.degree w : ℝ) := by linarith only [degree_lower hd hu hlo, hd]
  apply (mul_le_mul_iff_left₀ hd).mp
  nlinarith only [mul_le_mul_of_nonneg_left hdeg
    (Nat.cast_nonneg (α := ℝ) (((G.neighborFinset w) \ (G.neighborFinset z)).card)), hc, hw.bad_le]

/-- For good centers the agreement is reciprocal, hence so is the overlap estimate. -/
lemma IsFavorite.symmDiff_le (hw : IsFavorite G d u w s) (hz : IsFavorite G d u z t)
    (hd : 0 < d) (hu : u ≤ 1 / 16) (hlw : (1 - u) * d ≤ (G.degree w : ℝ))
    (hlz : (1 - u) * d ≤ (G.degree z : ℝ)) (hzs : z ∈ s) :
    (((G.neighborFinset w) ∆ (G.neighborFinset z)).card : ℝ) ≤ 4 * u * d := by
  have hwt : w ∈ t := (hw.eq_of_mem hz hd hu hlw hzs).symm ▸ hw.self_mem
  rw [Finset.symmDiff_def]
  have hc := card_union_le (G.neighborFinset w \ G.neighborFinset z)
    (G.neighborFinset z \ G.neighborFinset w)
  calc
    _ ≤ (((G.neighborFinset w \ G.neighborFinset z).card : ℝ) +
          (G.neighborFinset z \ G.neighborFinset w).card) := by exact_mod_cast hc
    _ ≤ 4 * u * d := by linarith only [hw.sdiff_le hd hu hlw hzs, hz.sdiff_le hd hu hlz hwt]

end Local

section Charging

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d u : ℝ}
variable {X : Finset V} {S : V → Finset V}

/-- An ordered pair can supply at most nine centers: as soon as it is charged, its
actual list has size nine, and every charging center belongs to that same list. -/
theorem pair_load_le_nine (hf : ∀ w ∈ X, IsFavorite G d u w (S w)) (p : V × V) :
    (X.filter (fun w => p ∈ goodPairs G w (S w))).card ≤ 9 := by
  let U := X.filter (fun w => p ∈ goodPairs G w (S w))
  change U.card ≤ 9
  by_cases hU : U.Nonempty
  · obtain ⟨w, hw⟩ := hU
    obtain ⟨hwX, hwp⟩ := mem_filter.mp hw
    have he : G.neighborFinset p.1 ∩ G.neighborFinset p.2 = S w := (mem_filter.mp hwp).2
    have hsub : U ⊆ S w := by
      intro v hv
      obtain ⟨hvX, hvp⟩ := mem_filter.mp hv
      rw [← he, (mem_filter.mp hvp).2]
      exact (hf v hvX).self_mem
    exact (card_le_card hsub).trans_eq (hf w hwX).card_eq
  · simp [not_nonempty_iff_eq_empty.mp hU]

/-- A vertex `z`, good or not, occurs on at most 72 centered favorite lists.
The left side counts centers, even when their lists coincide. -/
theorem multiplicity_le (hd : 0 < d) (hu : u ≤ 1 / 16)
    (hlo : ∀ w ∈ X, (1 - u) * d ≤ (G.degree w : ℝ))
    (hf : ∀ w ∈ X, IsFavorite G d u w (S w)) (z : V) (hmax : (G.degree z : ℝ) ≤ 2 * d) :
    (X.filter (fun w => z ∈ S w)).card ≤ 72 := by
  let C := X.filter (fun w => z ∈ S w)
  let P := (G.neighborFinset z).product (G.neighborFinset z)
  let r := fun (w : V) (p : V × V) => p ∈ goodPairs G w (S w)
  have hrow : ∀ w ∈ C, d ^ 2 / 2 ≤ ((bipartiteAbove r P w).card : ℝ) := by
    intro w hw
    obtain ⟨hwX, hzs⟩ := mem_filter.mp hw
    have hin : goodPairs G w (S w) ⊆ bipartiteAbove r P w := fun _ hp =>
      (mem_bipartiteAbove r).mpr ⟨goodPairs_subset_square hzs hp, hp⟩
    exact ((hf w hwX).goodPairs_lower hd hu (hlo w hwX)).trans (by exact_mod_cast card_le_card hin)
  have hcol : ∀ p ∈ P, ((bipartiteBelow r C p).card : ℝ) ≤ 9 := by
    intro p _
    have hfC : ∀ w ∈ C, IsFavorite G d u w (S w) := fun w hw => hf w (mem_filter.mp hw).1
    exact_mod_cast pair_load_le_nine hfC p
  have hcount := card_nsmul_le_card_nsmul r hrow hcol
  have hP : (P.card : ℝ) = (G.degree z : ℝ) ^ 2 := by
    exact_mod_cast (show P.card = G.degree z ^ 2 by simp [P, sq])
  rw [nsmul_eq_mul, nsmul_eq_mul, hP] at hcount
  have hC : (C.card : ℝ) ≤ 72 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hd)).mp
    nlinarith only [hcount, pow_le_pow_left₀ (Nat.cast_nonneg _) hmax 2]
  exact_mod_cast hC

end Charging

/-- A union bound over the *original* exceptional set. No iteration of the pruning
is necessary. This combinatorial step works for any uniform multiplicity bound. -/
theorem survivors_discard_le (X : Finset V) (S : V → Finset V) (K : ℕ)
    (hload : ∀ z ∉ X, (X.filter (fun w => z ∈ S w)).card ≤ K) :
    (univ \ survivors X S).card ≤ (K + 1) * (univ \ X).card := by
  let O := univ \ X
  let T := survivors X S
  let fiber := fun z => X.filter (fun w => z ∈ S w)
  have cover : X \ T ⊆ O.biUnion fiber := by
    intro w hw
    obtain ⟨hwX, hwT⟩ := mem_sdiff.mp hw
    have hn : ¬ S w ⊆ X := fun hs => hwT (mem_filter.mpr ⟨hwX, hs⟩)
    obtain ⟨z, hzs, hzX⟩ := not_subset.mp hn
    exact mem_biUnion.mpr ⟨z, mem_sdiff.mpr ⟨mem_univ z, hzX⟩, mem_filter.mpr ⟨hwX, hzs⟩⟩
  have hrejected : (X \ T).card ≤ O.card * K := calc
    _ ≤ (O.biUnion fiber).card := card_le_card cover
    _ ≤ ∑ z ∈ O, (fiber z).card := card_biUnion_le
    _ ≤ O.card * K := O.sum_le_card_nsmul _ K (fun z hz => hload z (mem_sdiff.mp hz).2)
  have h₁ : O.card + X.card = (univ : Finset V).card := card_sdiff_add_card_eq_card X.subset_univ
  have h₂ := card_sdiff_add_card_eq_card T.subset_univ
  have h₃ := card_sdiff_add_card_eq_card (show T ⊆ X from filter_subset _ _)
  calc
    _ = O.card + (X \ T).card := by change (univ \ T).card = _; omega
    _ ≤ O.card + O.card * K := Nat.add_le_add_left hrejected _
    _ = (K + 1) * O.card := by ring

/-- Deterministic extraction from a given favorite map. Its values outside `X` do
not matter. An upper degree bound on typical vertices sharper than `2*d` is not needed. -/
theorem select (G : SimpleGraph V) [DecidableRel G.Adj] (d u : ℝ) (X : Finset V) (S : V → Finset V)
    (hd : 0 < d) (hu : u ≤ 1/16) (hmax : ∀ z, (G.degree z : ℝ) ≤ 2 * d)
    (hlo : ∀ w ∈ X, (1-u)*d ≤ (G.degree w : ℝ))
    (hf : ∀ w ∈ X, IsFavorite G d u w (S w)) :
    IsTwinSelection G d u X S (survivors X S) := by
  have hmem {w : V} (hw : w ∈ survivors X S) : w ∈ X ∧ S w ⊆ X := mem_filter.mp hw
  have hagree {w z : V} (hw : w ∈ survivors X S) (hz : z ∈ S w) : S z = S w :=
    (hf w (hmem hw).1).eq_of_mem (hf z ((hmem hw).2 hz)) hd hu (hlo w (hmem hw).1) hz
  refine ⟨fun _ hw => (hmem hw).1,
    survivors_discard_le X S 72 (fun z _ => multiplicity_le hd hu hlo hf z (hmax z)),
    fun w hw => (hf w (hmem hw).1).card_eq, fun w hw => (hf w (hmem hw).1).self_mem,
    ?_, fun _ hw _ hz => hagree hw hz, ?_⟩
  · intro w hw z hz
    exact mem_filter.mpr ⟨(hmem hw).2 hz, hagree hw hz ▸ (hmem hw).2⟩
  · intro w hw z hz
    have hzX := (hmem hw).2 hz
    exact (hf w (hmem hw).1).symmDiff_le (hf z hzX) hd hu (hlo w (hmem hw).1) (hlo z hzX) hz

/-- Pointwise-existence version: choose favorites on `X` and return the map together
with the union of its full surviving classes. -/
theorem exists_selection (G : SimpleGraph V) [DecidableRel G.Adj] (d u : ℝ) (X : Finset V)
    (hd : 0 < d) (hu : u ≤ 1/16) (hmax : ∀ z, (G.degree z : ℝ) ≤ 2 * d)
    (hlo : ∀ w ∈ X, (1-u)*d ≤ (G.degree w : ℝ))
    (hf : ∀ w ∈ X, ∃ s, IsFavorite G d u w s) :
    ∃ (T : Finset V) (S : V → Finset V), (∀ w ∈ X, IsFavorite G d u w (S w)) ∧
      IsTwinSelection G d u X S T := by
  let S (w : V) : Finset V := if hw : w ∈ X then (hf w hw).choose else ∅
  have hS (w : V) (hw : w ∈ X) : IsFavorite G d u w (S w) := by
    simpa only [S, dif_pos hw] using (hf w hw).choose_spec
  exact ⟨survivors X S, S, hS, select G d u X S hd hu hmax hlo hS⟩

namespace IsTwinSelection

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d u : ℝ}
variable {X T : Finset V} {S : V → Finset V} (h : IsTwinSelection G d u X S T)
include h

lemma existsUnique_block (w : V) (hw : w ∈ T) : ∃! b, b ∈ T.image S ∧ w ∈ b := by
  refine ⟨S w, ⟨mem_image_of_mem S hw, h.mem_block w hw⟩, ?_⟩
  rintro b ⟨hb, hwb⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
  exact (h.agree v hv w hwb).symm

/-- The actual `Finpartition` into the deduplicated favorite lists. -/
def partition : Finpartition T :=
  Finpartition.ofExistsUnique (T.image S)
    (by intro b hb; obtain ⟨v, hv, rfl⟩ := mem_image.mp hb; exact h.block_subset v hv)
    h.existsUnique_block
    (by intro he; obtain ⟨v, hv, hv0⟩ := mem_image.mp he
        exact (nonempty_iff_ne_empty.mp ⟨v, h.mem_block v hv⟩) hv0)

@[simp] lemma partition_parts : h.partition.parts = T.image S := rfl

lemma partition_part (w : V) (hw : w ∈ T) : h.partition.part w = S w :=
  h.partition.part_eq_of_mem (mem_image_of_mem S hw) (h.mem_block w hw)

lemma biUnion_blocks : (T.image S).biUnion id = T := h.partition.biUnion_parts

lemma blocks_disjoint : ((T.image S : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id :=
  h.partition.disjoint

lemma card_eq_nine_mul : T.card = 9 * (T.image S).card := by
  rw [← h.partition.sum_card_parts, partition_parts]
  have hcard (b : Finset V) (hb : b ∈ T.image S) : b.card = 9 := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
    exact h.block_card w hw
  rw [sum_const_nat hcard, Nat.mul_comm]

end IsTwinSelection

end NonFano.TwinPick
