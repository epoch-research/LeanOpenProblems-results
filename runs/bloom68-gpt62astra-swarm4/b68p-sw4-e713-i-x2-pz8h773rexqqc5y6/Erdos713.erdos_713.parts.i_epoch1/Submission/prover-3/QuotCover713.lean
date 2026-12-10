import Submission.QuotDefs713

/-!
# Ordered-pair counts for block quotients

`smallPairs_le_of_under` charges fine pairs with no surviving common neighbor to
small original codegree or to the loss of ordered wedges. `d_dense_le` counts
actual flags from a single block; `flags_under_sub_le` bounds pruning losses by
block rectangles. No covering of the entire vertex set by blocks is required.
-/

namespace Erdos713.Quotient
open SimpleGraph Finset Stab
open scoped Classical
variable {V : Type*} [Fintype V]

private theorem neighbors_mono {H G : SimpleGraph V} (h : H ≤ G) (x : V) :
    N H x ⊆ N G x := fun _ hy => (G.mem_neighborFinset ..).mpr (h ((H.mem_neighborFinset ..).mp hy))

private theorem degree_mono {H G : SimpleGraph V} (h : H ≤ G) (x : V) :
    d H x ≤ d G x := Nat.cast_le.mpr (card_le_card (neighbors_mono h x))

private theorem codegree_mono {H G : SimpleGraph V} (h : H ≤ G) (x y : V) :
    codeg H x y ≤ codeg G x y :=
  Nat.cast_le.mpr (card_le_card (inter_subset_inter (neighbors_mono h x) (neighbors_mono h y)))

/-- Count ordered wedges, with the two endpoints allowed to coincide. -/
private theorem total_codeg (G : SimpleGraph V) :
    ∑ p : V × V, codeg G p.1 p.2 = ∑ z, (d G z)^2 := by
  classical
  have fibers (p : V × V) :
      (univ.filter fun z => p ∈ N G z ×ˢ N G z) = N G p.1 ∩ N G p.2 := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_inter, N, mem_neighborFinset]
    rw [G.adj_comm z p.1, G.adj_comm z p.2]
  calc
    ∑ p : V × V, codeg G p.1 p.2 =
        ∑ p : V × V, ∑ z : V, if p ∈ N G z ×ˢ N G z then (1 : ℝ) else 0 := by
      apply sum_congr rfl; intro p _
      rw [sum_boole, fibers]
    _ = ∑ z : V, ∑ p : V × V, if p ∈ N G z ×ˢ N G z then (1 : ℝ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl; intro z _
      rw [sum_boole, filter_mem_eq_of_subset (subset_univ _), card_product, Nat.cast_mul, sq]

/-- A fine pair can lose its last witness only at the expense of its old codegree. -/
private theorem smallPairs_charge {G H : SimpleGraph V} (h : H ≤ G) {Δ b : ℝ}
    (hΔ : ∀ x, d G x ≤ Δ) (hb : 0 < b) :
    smallPairs H 1 ≤ smallPairs G b + 2*Δ*(flags G - flags H)/b := by
  classical
  have loss : ∑ p : V × V, (codeg G p.1 p.2 - codeg H p.1 p.2) ≤
      2*Δ*(flags G - flags H) := calc
    ∑ p : V × V, (codeg G p.1 p.2 - codeg H p.1 p.2) =
        ∑ z, ((d G z)^2 - (d H z)^2) := by
      rw [sum_sub_distrib, total_codeg, total_codeg, sum_sub_distrib]
    _ ≤ ∑ z, 2*Δ*(d G z - d H z) := by
      apply sum_le_sum; intro z _
      have hdeg := degree_mono h z
      rw [sq, sq, mul_self_sub_mul_self]
      exact mul_le_mul_of_nonneg_right (by linarith [hΔ z]) (sub_nonneg.mpr hdeg)
    _ = _ := by rw [← mul_sum, sum_sub_distrib]
  have indicator (K : SimpleGraph V) (t : ℝ) : smallPairs K t =
      ∑ p : V × V, if codeg K p.1 p.2 < t then (1 : ℝ) else 0 := (sum_boole ..).symm
  have charge : b * smallPairs H 1 ≤ b * smallPairs G b +
      ∑ p : V × V, (codeg G p.1 p.2 - codeg H p.1 p.2) := by
    rw [indicator H 1, indicator G b, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro p _
    have hmono := codegree_mono h p.1 p.2
    by_cases hz : codeg H p.1 p.2 < 1
    · have hzero : codeg H p.1 p.2 = 0 := Nat.cast_eq_zero.mpr (Nat.cast_lt_one.mp hz)
      by_cases hs : codeg G p.1 p.2 < b
      · simp only [if_pos hz, if_pos hs, mul_one]; linarith
      · rw [if_pos hz, if_neg hs, mul_one, mul_zero, zero_add, hzero, sub_zero]
        exact le_of_not_gt hs
    · rw [if_neg hz, mul_zero]
      split_ifs <;> simp only [mul_one, mul_zero, zero_add] <;> linarith only [hmono, hb]
  have hdiff : smallPairs H 1 - smallPairs G b ≤ 2*Δ*(flags G - flags H)/b :=
    (le_div_iff₀ hb).mpr (by nlinarith only [charge, loss])
  linarith only [hdiff]

omit [Fintype V] in
private theorem block_unique {B : Finset (Finset V)} (hdis : (B : Set (Finset V)).PairwiseDisjoint id)
    {U W : B} {x : V} (hU : x ∈ U.val) (hW : x ∈ W.val) : U = W := by
  apply Subtype.ext
  by_contra ne
  exact disjoint_left.mp (hdis U.property W.property ne) hU hW

private theorem codeg_lt_one_iff (G : SimpleGraph V) (x y : V) :
    codeg G x y < 1 ↔ ∀ z, ¬(G.Adj x z ∧ G.Adj y z) := by
  simp only [codeg, Nat.cast_lt_one, card_eq_zero, eq_empty_iff_forall_notMem, mem_inter, N,
    mem_neighborFinset]

/-- Disjointness identifies both endpoint blocks and, crucially, the block of a witness. -/
private theorem no_witness_under (G : SimpleGraph V) {B : Finset (Finset V)} (F : SimpleGraph B)
    (hdis : (B : Set (Finset V)).PairwiseDisjoint id) {U W : B} {x y : V}
    (hx : x ∈ U.val) (hy : y ∈ W.val) (hF : codeg F U W < 1) :
    codeg (under G F) x y < 1 := by
  apply (codeg_lt_one_iff _ _ _).mpr
  rintro z ⟨⟨_, A, C, hxA, hzC, hAC⟩, ⟨_, D, E, hyD, hzE, hDE⟩⟩
  have eA := block_unique hdis hx hxA
  have eD := block_unique hdis hy hyD
  have eE := block_unique hdis hzC hzE
  subst A; subst D; subst E
  exact (codeg_lt_one_iff F U W).mp hF C ⟨hAC, hDE⟩

/-- Lift every ordered quotient pair of codegree zero to its entire block rectangle. -/
theorem smallPairs_le_of_under (G : SimpleGraph V) (B : Finset (Finset V)) (F : SimpleGraph B)
    {l Δ b : ℝ} (hdis : (B : Set (Finset V)).PairwiseDisjoint id)
    (hl : 0 < l) (hlo : ∀ U ∈ B, l ≤ (U.card : ℝ)) (hΔ : ∀ x, d G x ≤ Δ) (hb : 0 < b) :
    l^2 * smallPairs F 1 ≤ smallPairs G b + 2*Δ*(flags G - flags (under G F))/b := by
  classical
  let S := (univ : Finset (B × B)).filter fun p => codeg F p.1 p.2 < 1
  let rect (p : B × B) := p.1.val ×ˢ p.2.val
  have hd : (S : Set (B × B)).PairwiseDisjoint rect := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr; intro a ha hb'
    apply hpq
    exact Prod.ext (block_unique hdis (mem_product.mp ha).1 (mem_product.mp hb').1)
      (block_unique hdis (mem_product.mp ha).2 (mem_product.mp hb').2)
  have hsub : S.biUnion rect ⊆ (univ : Finset (V × V)).filter
      (fun a => codeg (under G F) a.1 a.2 < 1) := by
    intro a ha
    obtain ⟨p,hp,ha⟩ := mem_biUnion.mp ha
    exact mem_filter.mpr ⟨mem_univ _, no_witness_under G F hdis (mem_product.mp ha).1
      (mem_product.mp ha).2 (mem_filter.mp hp).2⟩
  calc
    l^2 * smallPairs F 1 = ∑ _ ∈ S, l^2 := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ S, ((rect p).card : ℝ) := by
      apply sum_le_sum; intro p _
      simp only [rect, card_product, Nat.cast_mul, sq]
      exact mul_le_mul (hlo _ p.1.property) (hlo _ p.2.property) hl.le (Nat.cast_nonneg _)
    _ = ((S.biUnion rect).card : ℝ) := by rw [card_biUnion hd, Nat.cast_sum]
    _ ≤ smallPairs (under G F) 1 := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ _ := smallPairs_charge (under_le G F) hΔ hb

private theorem interedges_univ_right (G : SimpleGraph V) (U : Finset V) :
    ((Rel.interedges G.Adj U univ).card : ℝ) = ∑ x ∈ U, d G x := by
  classical
  simp only [Rel.interedges, card_filter, sum_product, Nat.cast_sum, d, N, neighborFinset_eq_filter]

/-- The dense neighbors of `U` occupy disjoint pools of actual flags leaving `U`. -/
theorem d_dense_le (G : SimpleGraph V) (B : Finset (Finset V)) {θ l Δ : ℝ}
    (hdis : (B : Set (Finset V)).PairwiseDisjoint id) (hl : 0 < l)
    (hlo : ∀ U ∈ B, l ≤ (U.card : ℝ)) (hθ : θ < 1) (hΔ : ∀ x, d G x ≤ Δ) (U : B) :
    d (dense G B θ) U ≤ Δ / ((1-θ)*l) := by
  classical
  let T := N (dense G B θ) U
  let A (W : B) := Rel.interedges G.Adj U.val W.val
  have lower (W : B) (hW : W ∈ T) : (U.val.card : ℝ) * ((1-θ)*l) ≤ ((A W).card : ℝ) := by
    have ha := ((dense G B θ).mem_neighborFinset U W).mp hW
    have hm : miss G U.val W.val ≤ θ * (U.val.card : ℝ) * (W.val.card : ℝ) := ha.2
    have hc : ((A W).card : ℝ) + miss G U.val W.val = (U.val.card : ℝ) * W.val.card := by
      exact_mod_cast Rel.card_interedges_add_card_interedges_compl G.Adj U.val W.val
    calc
      (U.val.card : ℝ) * ((1-θ)*l) = ((U.val.card : ℝ) * (1-θ)) * l := (mul_assoc ..).symm
      _ ≤ ((U.val.card : ℝ) * (1-θ)) * W.val.card :=
        mul_le_mul_of_nonneg_left (hlo _ W.property) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hθ.le))
      _ ≤ _ := by nlinarith only [hm, hc]
  have hd : (T : Set B).PairwiseDisjoint A := by
    intro W _ W' _ hne
    exact Rel.interedges_disjoint_right G.Adj U.val
      (hdis W.property W'.property (fun h => hne (Subtype.ext h)))
  have sub : T.biUnion A ⊆ Rel.interedges G.Adj U.val univ := by
    apply biUnion_subset_iff_forall_subset.mpr
    intro W _; exact Rel.interedges_mono (Subset.rfl) (subset_univ _)
  have count : (U.val.card : ℝ) * (d (dense G B θ) U * ((1-θ)*l)) ≤ (U.val.card : ℝ)*Δ := calc
    (U.val.card : ℝ) * (d (dense G B θ) U * ((1-θ)*l)) =
        ∑ _ ∈ T, (U.val.card : ℝ) * ((1-θ)*l) := by
      rw [sum_const, nsmul_eq_mul]; dsimp only [T, d]; ring
    _ ≤ ∑ W ∈ T, ((A W).card : ℝ) := sum_le_sum lower
    _ = ((T.biUnion A).card : ℝ) := by rw [card_biUnion hd, Nat.cast_sum]
    _ ≤ ((Rel.interedges G.Adj U.val univ).card : ℝ) := Nat.cast_le.mpr (card_le_card sub)
    _ = ∑ x ∈ U.val, d G x := interedges_univ_right G _
    _ ≤ ∑ _ ∈ U.val, Δ := sum_le_sum fun x _ => hΔ x
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  exact (le_div_iff₀ (mul_pos (sub_pos.mpr hθ) hl)).mpr
    (le_of_mul_le_mul_left count (hl.trans_le (hlo _ U.property)))

private noncomputable abbrev flagSet (G : SimpleGraph V) : Finset (V × V) :=
  Rel.interedges G.Adj univ univ

private theorem mem_flagSet {G : SimpleGraph V} {p : V × V} :
    p ∈ flagSet G ↔ G.Adj p.1 p.2 := by simp [flagSet, Rel.mem_interedges_iff]

private theorem flags_sub_eq {G H : SimpleGraph V} (h : H ≤ G) :
    flags G - flags H = ((flagSet G \ flagSet H).card : ℝ) := by
  classical
  have hs : flagSet H ⊆ flagSet G := fun _ hm => mem_flagSet.mpr (h (mem_flagSet.mp hm))
  rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
  simp only [flagSet, interedges_univ_right, flags]

/-- Each removed fine flag belongs to a rectangle over a removed ordered quotient flag.
The upper bound works even without pairwise disjointness of the blocks. -/
theorem flags_under_sub_le (G : SimpleGraph V) (B : Finset (Finset V)) (F F' : SimpleGraph B)
    {s : ℝ} (hhi : ∀ U ∈ B, (U.card : ℝ) ≤ s) (hF : F' ≤ F) :
    flags (under G F) - flags (under G F') ≤ s^2 * (flags F - flags F') := by
  classical
  let T := flagSet F \ flagSet F'
  let rect (p : B × B) := p.1.val ×ˢ p.2.val
  have sub : flagSet (under G F) \ flagSet (under G F') ⊆ T.biUnion rect := by
    intro p hp
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
    obtain ⟨hG, U, W, hx, hy, hUW⟩ := mem_flagSet.mp hp
    apply mem_biUnion.mpr
    refine ⟨(U,W), mem_sdiff.mpr ⟨mem_flagSet.mpr hUW, ?_⟩, mem_product.mpr ⟨hx, hy⟩⟩
    intro h'
    exact hn (mem_flagSet.mpr ⟨hG, U, W, hx, hy, mem_flagSet.mp h'⟩)
  calc
    flags (under G F) - flags (under G F') =
        ((flagSet (under G F) \ flagSet (under G F')).card : ℝ) := flags_sub_eq (under_mono G hF)
    _ ≤ ((T.biUnion rect).card : ℝ) := Nat.cast_le.mpr (card_le_card sub)
    _ ≤ ∑ p ∈ T, ((rect p).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := T) (t := rect))
    _ ≤ ∑ _ ∈ T, s^2 := by
      apply sum_le_sum; intro p _
      simp only [rect, card_product, Nat.cast_mul, sq]
      exact mul_le_mul (hhi _ p.1.property) (hhi _ p.2.property) (Nat.cast_nonneg _)
        ((Nat.cast_nonneg _).trans (hhi _ p.1.property))
    _ = s^2 * (flags F - flags F') := by
      rw [flags_sub_eq hF, sum_const, nsmul_eq_mul, mul_comm]
      congr 3
      ext p; simp only [T, mem_sdiff, mem_flagSet]

end Erdos713.Quotient
