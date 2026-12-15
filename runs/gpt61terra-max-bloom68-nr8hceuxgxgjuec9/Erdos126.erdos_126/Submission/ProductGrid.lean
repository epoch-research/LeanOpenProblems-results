import Submission.Basic

/-!
# Equal-size product grids

The divisibility comparison is proved by counting, at each prime power,
residue fibers of the two sets.  The real comparison uses the increasing
matching between two equally large finite sets.
-/

namespace Erdos126Support.ProductGrid

open Finset

lemma pair_diff_pos {B : Finset ℕ} {ab : ℕ × ℕ} (h : ab ∈ orderedPairs B) :
    0 < ab.2 - ab.1 := by
  have ht : ab.1 < ab.2 := (Finset.mem_filter.mp h).2
  omega

lemma delta_pos (B : Finset ℕ) : 0 < delta B := by
  unfold delta
  exact Finset.prod_pos fun _ h => pair_diff_pos h

/-- Ordered pairs satisfying a relation, including diagonal pairs. -/
def allPairCount (B : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] : ℕ :=
  ((B ×ˢ B).filter fun ab => R ab.1 ab.2).card

/-- Increasing pairs satisfying a relation. -/
def edgePairCount (B : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] : ℕ :=
  ((orderedPairs B).filter fun ab => R ab.1 ab.2).card

/-- Ordered cross-pairs satisfying a relation. -/
def crossPairCount (U V : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] : ℕ :=
  ((U ×ˢ V).filter fun ab => R ab.1 ab.2).card

def fiberCount {α : Type*} [DecidableEq α] (B : Finset ℕ) (f : ℕ → α) (r : α) : ℕ :=
  (B.filter fun a => f a = r).card

lemma crossPairCount_eq_sum (U V : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] :
    crossPairCount U V R = ∑ a ∈ U, (V.filter fun b => R a b).card := by
  unfold crossPairCount
  rw [card_eq_sum_ones, sum_filter, sum_product]
  simp

lemma allPairCount_eq_sum (B : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] :
    allPairCount B R = ∑ a ∈ B, (B.filter fun b => R a b).card := by
  exact crossPairCount_eq_sum B B R

lemma sum_fiber_counts {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset ℕ) (f : ℕ → α) (k : α → ℕ) :
    (∑ a ∈ B, k (f a)) = ∑ r : α, fiberCount B f r * k r := by
  have h := Finset.sum_fiberwise_of_maps_to
      (s := B) (t := Finset.univ) (g := f) (fun _ _ => Finset.mem_univ _) (fun x => k (f x))
  calc
    _ = ∑ r : α, ∑ a ∈ B.filter (fun a => f a = r), k (f a) := h.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      have heq : (∑ a ∈ B.filter (fun a => f a = r), k (f a)) =
          ∑ _a ∈ B.filter (fun a => f a = r), k r := by
        apply Finset.sum_congr rfl
        intro a ha
        exact congrArg k (Finset.mem_filter.mp ha).2
      rw [heq]
      simp [fiberCount]

/-- The cross-residue count is controlled by the two squared fiber counts. -/
lemma twice_cross_le_all_equal {α : Type*} [Fintype α] [DecidableEq α]
    (U V : Finset ℕ) (f : ℕ → α) (e : α ≃ α) :
    2 * crossPairCount U V (fun a b => f b = e (f a)) ≤
      allPairCount U (fun a b => f b = f a) +
      allPairCount V (fun a b => f b = f a) := by
  let c : α → ℕ := fiberCount U f
  let d : α → ℕ := fiberCount V f
  have hc : crossPairCount U V (fun a b => f b = e (f a)) =
      ∑ r : α, c r * d (e r) := by
    rw [crossPairCount_eq_sum]
    exact sum_fiber_counts U f (fun x => d (e x))
  have hu : allPairCount U (fun a b => f b = f a) = ∑ r : α, c r * c r := by
    rw [allPairCount_eq_sum]
    exact sum_fiber_counts U f c
  have hv : allPairCount V (fun a b => f b = f a) = ∑ r : α, d r * d r := by
    rw [allPairCount_eq_sum]
    exact sum_fiber_counts V f d
  rw [hc, hu, hv]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun r _ => two_mul_le_add_sq (c r) (d (e r)))
  simp only [mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hp : (∑ r : α, d (e r) ^ 2) = ∑ r : α, d r ^ 2 :=
    e.sum_comp (fun r => d r ^ 2)
  rw [hp] at h
  simp only [sq] at h
  exact h

/-- A symmetric relation has two orientations off the diagonal. -/
lemma allPairCount_eq_twice_edge_add_diag (B : Finset ℕ)
    (R : ℕ → ℕ → Prop) [DecidableRel R] (hs : ∀ a b, R a b ↔ R b a) :
    allPairCount B R = 2 * edgePairCount B R + (B.filter fun a => R a a).card := by
  let U : Finset (ℕ × ℕ) := (B ×ˢ B).filter fun ab => ab.1 < ab.2 ∧ R ab.1 ab.2
  let V : Finset (ℕ × ℕ) := (B ×ˢ B).filter fun ab => ab.2 < ab.1 ∧ R ab.1 ab.2
  let D : Finset (ℕ × ℕ) := (B.filter fun a => R a a).image fun a => (a,a)
  have hUV : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [U, V, mem_filter, mem_product] at hx hy
    omega
  have hUVD : Disjoint (U ∪ V) D := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases x with ⟨a,b⟩
    simp only [D, mem_image, mem_filter, Prod.mk.injEq] at hy
    obtain ⟨y, _, ha, hb⟩ := hy
    subst a
    subst b
    simp [U, V] at hx
  have hpartition : (B ×ˢ B).filter (fun ab => R ab.1 ab.2) = U ∪ V ∪ D := by
    ext ⟨a,b⟩
    simp only [mem_filter, mem_product, mem_union, U, V, D, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha,hb⟩, hab⟩
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (Or.inl ⟨⟨ha,hb⟩, h, hab⟩)
      · subst b
        exact Or.inr ⟨a, ⟨ha, hab⟩, rfl, rfl⟩
      · exact Or.inl (Or.inr ⟨⟨ha,hb⟩, h, hab⟩)
    · rintro (⟨⟨⟨ha,hb⟩, _, hab⟩ | ⟨⟨ha,hb⟩, _, hab⟩⟩ | ⟨x, ⟨hx, hxx⟩, rfl, rfl⟩)
      · exact ⟨⟨ha,hb⟩, hab⟩
      · exact ⟨⟨ha,hb⟩, hab⟩
      · exact ⟨⟨hx,hx⟩, hxx⟩
  have hswap : U.card = V.card := by
    apply Finset.card_equiv (Equiv.prodComm ℕ ℕ)
    intro x
    rcases x with ⟨a,b⟩
    simp only [U, V, mem_filter, mem_product, Equiv.prodComm_apply, Prod.swap_prod_mk]
    have h := hs a b
    tauto
  have hdiag : D.card = (B.filter fun a => R a a).card := by
    exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have hu : U.card = edgePairCount B R := by
    simp only [U, edgePairCount, orderedPairs, filter_filter]
  unfold allPairCount
  rw [hpartition, Finset.card_union_of_disjoint hUVD, Finset.card_union_of_disjoint hUV,
    ← hswap, hu, hdiag]
  omega

lemma cross_perm_le_edges_add_card {α : Type*} [Fintype α] [DecidableEq α]
    (U V : Finset ℕ) (hcard : U.card = V.card) (f : ℕ → α) (e : α ≃ α) :
    crossPairCount U V (fun a b => f b = e (f a)) ≤
      edgePairCount U (fun a b => f b = f a) +
      edgePairCount V (fun a b => f b = f a) + U.card := by
  have h := twice_cross_le_all_equal U V f e
  rw [allPairCount_eq_twice_edge_add_diag U _ (fun _ _ => eq_comm),
      allPairCount_eq_twice_edge_add_diag V _ (fun _ _ => eq_comm)] at h
  simp only [filter_true] at h
  omega

/-- Number of cross-sums divisible by the modulus. -/
def crossDivCount (U V : Finset ℕ) (q : ℕ) : ℕ :=
  ((U ×ˢ V).filter fun ab => q ∣ ab.1 + ab.2).card

/-- Number of increasing differences divisible by the modulus. -/
def diffDivCount (B : Finset ℕ) (q : ℕ) : ℕ :=
  ((orderedPairs B).filter fun ab => q ∣ ab.2 - ab.1).card

/-- The residue-count comparison, valid for every positive modulus. -/
theorem crossDivCount_le_diffDivCount (U V : Finset ℕ) (hcard : U.card = V.card)
    {q : ℕ} (hq : 0 < q) :
    crossDivCount U V q ≤ diffDivCount U q + diffDivCount V q + U.card := by
  have : NeZero q := ⟨hq.ne'⟩
  let f : ℕ → ZMod q := fun a => a
  let e : ZMod q ≃ ZMod q := Equiv.neg _
  have h := cross_perm_le_edges_add_card U V hcard f e
  have hsum : crossPairCount U V (fun a b => f b = e (f a)) = crossDivCount U V q := by
    unfold crossPairCount crossDivCount
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro ab hab
    change ((ab.2 : ZMod q) = -(ab.1 : ZMod q)) ↔ q ∣ ab.1 + ab.2
    rw [← ZMod.natCast_eq_zero_iff (ab.1 + ab.2) q, Nat.cast_add,
      eq_neg_iff_add_eq_zero, add_comm]
  have hdiff (B : Finset ℕ) :
      edgePairCount B (fun a b => f b = f a) = diffDivCount B q := by
    unfold edgePairCount diffDivCount
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro ab hab
    have hablt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
    change ((ab.2 : ZMod q) = (ab.1 : ZMod q)) ↔ q ∣ ab.2 - ab.1
    rw [← ZMod.natCast_eq_zero_iff (ab.2 - ab.1) q, Nat.cast_sub hablt.le, sub_eq_zero]
  rw [hsum, hdiff U, hdiff V] at h
  exact h

/-- A truncated valuation is a count of divisible positive powers. -/
lemma sum_pow_dvd_eq_min (n p e : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    (∑ j ∈ Finset.range e, if p ^ (j + 1) ∣ n then 1 else 0) =
      min e (n.factorization p) := by
  rw [Finset.sum_boole]
  have hf : (Finset.range e).filter (fun j => p ^ (j + 1) ∣ n) =
      Finset.range (min e (n.factorization p)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, hp.pow_dvd_iff_le_factorization hn,
      lt_min_iff]
    omega
  simp [hf]

lemma crossProd_eq_prod_product (U V : Finset ℕ) :
    crossProd U V = ∏ uv ∈ U ×ˢ V, (uv.1 + uv.2) := by
  rw [Finset.prod_product]
  rfl

lemma cross_sums_ne_zero_of_lcm_ne_zero (U V : Finset ℕ) (hM : crossLcm U V ≠ 0) :
    ∀ uv ∈ U ×ˢ V, uv.1 + uv.2 ≠ 0 := by
  exact Finset.lcm_ne_zero_iff.mp hM

lemma crossProd_pos_of_lcm_ne_zero (U V : Finset ℕ) (hM : crossLcm U V ≠ 0) :
    0 < crossProd U V := by
  rw [crossProd_eq_prod_product]
  exact Finset.prod_pos fun uv huv => Nat.pos_of_ne_zero (cross_sums_ne_zero_of_lcm_ne_zero U V hM uv huv)

/-- Valuation of the grid product as a sum of prime-power counts. -/
lemma factorization_crossProd_eq_sum_counts (U V : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (hM : crossLcm U V ≠ 0) :
    (crossProd U V).factorization p =
      ∑ j ∈ Finset.range ((crossLcm U V).factorization p), crossDivCount U V (p ^ (j + 1)) := by
  let e := (crossLcm U V).factorization p
  have hn := cross_sums_ne_zero_of_lcm_ne_zero U V hM
  calc
    (crossProd U V).factorization p =
        ∑ uv ∈ U ×ˢ V, (uv.1 + uv.2).factorization p := by
      rw [crossProd_eq_prod_product]
      exact Nat.factorization_prod_apply hn
    _ = ∑ uv ∈ U ×ˢ V, ∑ j ∈ Finset.range e,
        if p ^ (j + 1) ∣ uv.1 + uv.2 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro uv huv
      have hle : (uv.1 + uv.2).factorization p ≤ e := by
        apply (Nat.factorization_le_iff_dvd (hn uv huv) hM).mpr _ p
        exact Finset.dvd_lcm huv
      rw [sum_pow_dvd_eq_min _ _ _ hp (hn uv huv), min_eq_right hle]
    _ = ∑ j ∈ Finset.range e, ∑ uv ∈ U ×ˢ V,
        if p ^ (j + 1) ∣ uv.1 + uv.2 then 1 else 0 := Finset.sum_comm
    _ = _ := by simp [crossDivCount, e]

/-- The truncated difference counts are at most the valuation of the Vandermonde. -/
lemma sum_diff_counts_le_factorization_delta (B : Finset ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (∑ j ∈ Finset.range e, diffDivCount B (p ^ (j + 1))) ≤ (delta B).factorization p := by
  calc
    (∑ j ∈ Finset.range e, diffDivCount B (p ^ (j + 1))) =
        ∑ ab ∈ orderedPairs B, ∑ j ∈ Finset.range e,
          if p ^ (j + 1) ∣ ab.2 - ab.1 then 1 else 0 := by
      simp only [diffDivCount, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = ∑ ab ∈ orderedPairs B, min e ((ab.2 - ab.1).factorization p) := by
      apply Finset.sum_congr rfl
      intro ab hab
      exact sum_pow_dvd_eq_min _ _ _ hp (pair_diff_pos hab).ne'
    _ ≤ ∑ ab ∈ orderedPairs B, (ab.2 - ab.1).factorization p := by
      apply Finset.sum_le_sum
      intro ab _
      exact min_le_right _ _
    _ = (delta B).factorization p := by
      unfold delta
      symm
      apply Nat.factorization_prod_apply
      intro ab hab
      exact (pair_diff_pos hab).ne'

/-- Prime-by-prime valuation comparison. -/
lemma factorization_crossProd_le (U V : Finset ℕ) (hcard : U.card = V.card)
    {p : ℕ} (hp : p.Prime) (hM : crossLcm U V ≠ 0) :
    (crossProd U V).factorization p ≤
      (delta U * delta V).factorization p + U.card * (crossLcm U V).factorization p := by
  let e := (crossLcm U V).factorization p
  have hc : (∑ j ∈ Finset.range e, crossDivCount U V (p ^ (j + 1))) ≤
      ∑ j ∈ Finset.range e,
        (diffDivCount U (p ^ (j + 1)) + diffDivCount V (p ^ (j + 1)) + U.card) := by
    apply Finset.sum_le_sum
    intro j _
    exact crossDivCount_le_diffDivCount U V hcard (pow_pos hp.pos _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hc
  have hu := sum_diff_counts_le_factorization_delta U hp e
  have hv := sum_diff_counts_le_factorization_delta V hp e
  rw [factorization_crossProd_eq_sum_counts U V hp hM,
    Nat.factorization_mul (delta_pos U).ne' (delta_pos V).ne', Finsupp.add_apply]
  simp only [e, Nat.cast_id, Nat.mul_comm] at hc hu hv
  omega

/-- The grid product divides the product of the two Vandermondes times the
cross-sum lcm to the common cardinality.  The sets need not be disjoint or
positive; the zero-lcm case is treated separately. -/
theorem crossProd_dvd_delta_mul_delta_mul_crossLcm_pow_impl
    (U V : Finset ℕ) (hcard : U.card = V.card) :
    crossProd U V ∣ delta U * delta V * crossLcm U V ^ U.card := by
  by_cases hM : crossLcm U V = 0
  · by_cases hU : U = ∅
    · simp [hU, crossProd]
    · have hr : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
      simp [hM, hr.ne']
  · apply (Nat.factorization_prime_le_iff_dvd (crossProd_pos_of_lcm_ne_zero U V hM).ne'
      (mul_pos (mul_pos (delta_pos U) (delta_pos V)) (pow_pos (Nat.pos_of_ne_zero hM) _)).ne').mp
    intro p hp
    rw [Nat.factorization_mul (mul_pos (delta_pos U) (delta_pos V)).ne' (pow_ne_zero _ hM),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    exact factorization_crossProd_le U V hcard hp hM


/-- Ordered pairs of indices. -/
def indexPairs (r : ℕ) : Finset (Fin r × Fin r) :=
  (Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 < ij.2

lemma delta_eq_indexed (B : Finset ℕ) (r : ℕ) (hB : B.card = r) :
    delta B = ∏ ij ∈ indexPairs r,
      (B.orderEmbOfFin hB ij.2 - B.orderEmbOfFin hB ij.1) := by
  let f := B.orderEmbOfFin hB
  unfold delta
  symm
  apply Finset.prod_bij (fun ij _ => (f ij.1, f ij.2))
  · intro ij hij
    simp only [indexPairs, mem_filter, mem_univ, true_and] at hij
    simp only [orderedPairs, mem_filter, mem_product]
    exact ⟨⟨Finset.orderEmbOfFin_mem B hB ij.1, Finset.orderEmbOfFin_mem B hB ij.2⟩,
      f.strictMono hij⟩
  · intro ij hij kl hkl heq
    have h1 : f ij.1 = f kl.1 := congrArg Prod.fst heq
    have h2 : f ij.2 = f kl.2 := congrArg Prod.snd heq
    exact Prod.ext (f.injective h1) (f.injective h2)
  · intro ab hab
    have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
    have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
    have h1 : ab.1 ∈ Finset.image f Finset.univ := by
      simpa [f] using hmem.1
    have h2 : ab.2 ∈ Finset.image f Finset.univ := by
      simpa [f] using hmem.2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
    have hij : i < j := f.lt_iff_lt.mp (by simpa [hi, hj] using hlt)
    refine ⟨(i,j), ?_, ?_⟩
    · simp [indexPairs, hij]
    · exact Prod.ext hi hj
  · intro ij hij
    rfl

lemma crossProd_eq_indexed (U V : Finset ℕ) (r : ℕ)
    (hU : U.card = r) (hV : V.card = r) :
    crossProd U V = ∏ ij : Fin r × Fin r,
      (U.orderEmbOfFin hU ij.1 + V.orderEmbOfFin hV ij.2) := by
  let f := U.orderEmbOfFin hU
  let g := V.orderEmbOfFin hV
  have hf : Finset.image f Finset.univ = U := Finset.image_orderEmbOfFin_univ U hU
  have hg : Finset.image g Finset.univ = V := Finset.image_orderEmbOfFin_univ V hV
  change (∏ u ∈ U, ∏ v ∈ V, (u + v)) = ∏ ij : Fin r × Fin r, (f ij.1 + g ij.2)
  conv_lhs => rw [← hf, ← hg]
  rw [Finset.prod_image f.injective.injOn]
  simp only [Finset.prod_image g.injective.injOn]
  exact (Fintype.prod_prod_type' (fun i j : Fin r => f i + g j)).symm

/-- The product of Vandermonde differences is dominated by the positive grid. -/
theorem delta_mul_delta_le_crossProd_of_cross_pos_impl
    (U V : Finset ℕ) (hcard : U.card = V.card)
    (hpos : ∀ u ∈ U, ∀ v ∈ V, 0 < u + v) :
    delta U * delta V ≤ crossProd U V := by
  let r := U.card
  have hU : U.card = r := rfl
  have hV : V.card = r := hcard.symm
  let f := U.orderEmbOfFin hU
  let g := V.orderEmbOfFin hV
  let I : Finset (Fin r × Fin r) := indexPairs r
  let J : Finset (Fin r × Fin r) :=
    (Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.2 < ij.1
  have hI : delta V ≤ ∏ ij ∈ I, (f ij.1 + g ij.2) := by
    rw [delta_eq_indexed V r hV]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro ij hij
    change g ij.2 - g ij.1 ≤ f ij.1 + g ij.2
    omega
  have hJ : delta U ≤ ∏ ij ∈ J, (f ij.1 + g ij.2) := by
    calc
      delta U = ∏ ij ∈ I, (f ij.2 - f ij.1) := delta_eq_indexed U r hU
      _ ≤ ∏ ij ∈ I, (f ij.2 + g ij.1) := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro ij hij
        omega
      _ = ∏ ij ∈ J, (f ij.1 + g ij.2) := by
        apply Finset.prod_equiv (Equiv.prodComm (Fin r) (Fin r))
        · intro ij
          simp [I, J, indexPairs]
        · intro ij hij
          rfl
  have hdisj : Disjoint J I := by
    apply Finset.disjoint_left.mpr
    intro ij hj hi
    simp only [J, I, indexPairs, mem_filter, mem_univ, true_and] at hj hi
    exact (lt_asymm hj hi).elim
  calc
    delta U * delta V ≤ (∏ ij ∈ J, (f ij.1 + g ij.2)) *
        ∏ ij ∈ I, (f ij.1 + g ij.2) := Nat.mul_le_mul hJ hI
    _ = ∏ ij ∈ J ∪ I, (f ij.1 + g ij.2) := (Finset.prod_union hdisj).symm
    _ ≤ ∏ ij : Fin r × Fin r, (f ij.1 + g ij.2) := by
      apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _)
      intro ij _ _
      exact hpos _ (Finset.orderEmbOfFin_mem U hU ij.1) _
        (Finset.orderEmbOfFin_mem V hV ij.2)
    _ = crossProd U V := (crossProd_eq_indexed U V r hU hV).symm


lemma supportPart_pos (S : Finset ℕ) (n : ℕ) : 0 < supportPart S n := by
  unfold supportPart
  apply Finset.prod_pos
  intro p hp
  by_cases h : p = 0
  · subst p
    simp
  · exact pow_pos (Nat.pos_of_ne_zero h) _

lemma supportPart_eq_inter_primeFactors (S : Finset ℕ) (n : ℕ) :
    supportPart S n = ∏ p ∈ S ∩ n.primeFactors, p ^ n.factorization p := by
  unfold supportPart
  symm
  apply Finset.prod_subset Finset.inter_subset_left
  intro p hp hn
  have hpn : p ∉ n.primeFactors := by
    intro h
    exact hn (Finset.mem_inter.mpr ⟨hp, h⟩)
  have hv : n.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa using hpn
  simp [hv]

lemma supportPart_dvd (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) : supportPart S n ∣ n := by
  calc
    supportPart S n = ∏ p ∈ S ∩ n.primeFactors, p ^ n.factorization p :=
      supportPart_eq_inter_primeFactors S n
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.prod_dvd_prod_of_subset (S ∩ n.primeFactors) n.primeFactors
        (fun p => p ^ n.factorization p) Finset.inter_subset_right
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

lemma supportPart_eq_self_of_mem_factoredNumbers {S : Finset ℕ} {n : ℕ}
    (hn : n ∈ Nat.factoredNumbers S) : supportPart S n = n := by
  have hsub : n.primeFactors ⊆ S := Nat.primeFactors_subset_of_mem_factoredNumbers hn
  rw [supportPart_eq_inter_primeFactors, Finset.inter_eq_right.mpr hsub,
    ← Nat.prod_primeFactors_pow_factorization (Nat.ne_zero_of_mem_factoredNumbers hn)]

lemma supportPart_mul (S : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    supportPart S (a * b) = supportPart S a * supportPart S b := by
  unfold supportPart
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add]

lemma supportPart_pow (S : Finset ℕ) (a k : ℕ) :
    supportPart S (a ^ k) = supportPart S a ^ k := by
  unfold supportPart
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.nsmul_eq_mul, Nat.mul_comm, pow_mul]

lemma supportPart_dvd_supportPart (S : Finset ℕ) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ∣ b) : supportPart S a ∣ supportPart S b := by
  unfold supportPart
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  exact pow_dvd_pow p ((Nat.factorization_le_iff_dvd ha hb).mpr hab p)

lemma supportPart_singleton_mul_erase (S : Finset ℕ) {p : ℕ} (hp : p ∈ S) (n : ℕ) :
    supportPart {p} n * supportPart (S.erase p) n = supportPart S n := by
  simpa [supportPart] using Finset.mul_prod_erase S (fun p => p ^ n.factorization p) hp

/-- Primary part comparison in a form independent of the particular products. -/
theorem primaryPart_div_le_of_dvd_of_le (S : Finset ℕ) {p D P M m : ℕ}
    (hp : p ∈ S) (hD : 0 < D) (hP : P ∈ Nat.factoredNumbers S) (hM : 0 < M)
    (hdiv : P ∣ D * M ^ m) (hle : D ≤ P) :
    (supportPart {p} D : ℝ) / (supportPart {p} P : ℝ) ≤
      (supportPart (S.erase p) M : ℝ) ^ m := by
  let T := S.erase p
  have hP0 : P ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hP
  have hDM0 : D * M ^ m ≠ 0 := (mul_pos hD (pow_pos hM m)).ne'
  have hPsplit : supportPart {p} P * supportPart T P = P := by
    rw [supportPart_singleton_mul_erase S hp, supportPart_eq_self_of_mem_factoredNumbers hP]
  have hDpart : supportPart {p} D * supportPart T D ∣ D := by
    rw [supportPart_singleton_mul_erase S hp]
    exact supportPart_dvd S hD.ne'
  have hAway : supportPart T P ∣ supportPart T D * supportPart T M ^ m := by
    have h := supportPart_dvd_supportPart T hP0 hDM0 hdiv
    rw [supportPart_mul T hD.ne' (pow_ne_zero _ hM.ne'), supportPart_pow] at h
    exact h
  have hposT : 0 < supportPart T D := supportPart_pos _ _
  have hpartP : 0 < supportPart {p} P := supportPart_pos _ _
  have hMpartpos : 0 < supportPart T D * supportPart T M ^ m :=
    mul_pos hposT (pow_pos (supportPart_pos _ _) _)
  have hcomp : supportPart {p} D ≤ supportPart {p} P * supportPart T M ^ m := by
    apply Nat.le_of_mul_le_mul_right (c := supportPart T D) _ hposT
    calc
      supportPart {p} D * supportPart T D ≤ D := Nat.le_of_dvd hD hDpart
      _ ≤ P := hle
      _ = supportPart {p} P * supportPart T P := hPsplit.symm
      _ ≤ supportPart {p} P * (supportPart T D * supportPart T M ^ m) :=
        Nat.mul_le_mul_left _ (Nat.le_of_dvd hMpartpos hAway)
      _ = (supportPart {p} P * supportPart T M ^ m) * supportPart T D := by ring
  have hcompR : (supportPart {p} D : ℝ) ≤
      (supportPart {p} P : ℝ) * (supportPart T M : ℝ) ^ m := by
    exact_mod_cast hcomp
  have hpartPR : (0 : ℝ) < supportPart {p} P := by exact_mod_cast hpartP
  apply (div_le_iff₀ hpartPR).2
  simpa [mul_comm, T] using hcompR


/-- All sums in a rectangular grid are supported on `S`. -/
def CrossSmooth (S U V : Finset ℕ) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, u + v ∈ Nat.factoredNumbers S

/-- Disjoint subsets of an `S`-smooth set have `S`-smooth cross-sums. -/
lemma crossSmooth_of_disjoint_subsets (S X U V : Finset ℕ)
    (hS : SmoothSums S X) (hUX : U ⊆ X) (hVX : V ⊆ X) (hUV : Disjoint U V) :
    CrossSmooth S U V := by
  intro u hu v hv
  have hne : u ≠ v := by
    intro huv
    subst v
    exact (Finset.disjoint_left.mp hUV) hu hv
  exact hS u (hUX hu) v (hVX hv) hne

lemma cross_pos_of_smooth (S U V : Finset ℕ) (hS : CrossSmooth S U V) :
    ∀ u ∈ U, ∀ v ∈ V, 0 < u + v := by
  intro u hu v hv
  exact Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers (hS u hu v hv))

lemma crossLcm_pos_of_cross_pos (U V : Finset ℕ)
    (hpos : ∀ u ∈ U, ∀ v ∈ V, 0 < u + v) : 0 < crossLcm U V := by
  apply Nat.pos_of_ne_zero
  unfold crossLcm
  apply Finset.lcm_ne_zero_iff.mpr
  intro uv huv
  have hmem := Finset.mem_product.mp huv
  exact (hpos uv.1 hmem.1 uv.2 hmem.2).ne'

/-- If the cross-sums are smooth then so is their product. -/
lemma crossProd_mem_factoredNumbers (S U V : Finset ℕ) (hS : CrossSmooth S U V) :
    crossProd U V ∈ Nat.factoredNumbers S := by
  rw [crossProd_eq_prod_product]
  have h1 : (1 : ℕ) ∈ Nat.factoredNumbers S := by
    rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
    simp
  refine Finset.prod_induction _ (fun n => n ∈ Nat.factoredNumbers S)
    (fun _ _ ha hb => Nat.mul_mem_factoredNumbers ha hb) h1 ?_
  intro uv huv
  have hmem := Finset.mem_product.mp huv
  exact hS uv.1 hmem.1 uv.2 hmem.2

/-- The cross-sum lcm is smooth if the cross-sums are. -/
lemma crossLcm_mem_factoredNumbers (S U V : Finset ℕ) (hS : CrossSmooth S U V) :
    crossLcm U V ∈ Nat.factoredNumbers S := by
  apply Nat.mem_factoredNumbers_of_dvd (crossProd_mem_factoredNumbers S U V hS)
  unfold crossLcm
  rw [crossProd_eq_prod_product]
  exact Finset.lcm_dvd_prod _ _

/-- The primary-part quotient for any equal-size grid with smooth cross-sums.
The assumptions imply positivity of all the cross-sums, even when the vertex
sets themselves contain zero. -/
theorem primaryPart_delta_mul_delta_div_crossProd_le_of_crossSmooth_impl
    (S U V : Finset ℕ) {p : ℕ} (hp : p ∈ S) (hcard : U.card = V.card)
    (hS : CrossSmooth S U V) :
    (supportPart {p} (delta U * delta V) : ℝ) / (supportPart {p} (crossProd U V) : ℝ) ≤
      (supportPart (S.erase p) (crossLcm U V) : ℝ) ^ U.card := by
  have hpos := cross_pos_of_smooth S U V hS
  exact primaryPart_div_le_of_dvd_of_le S hp (mul_pos (delta_pos U) (delta_pos V))
    (crossProd_mem_factoredNumbers S U V hS) (crossLcm_pos_of_cross_pos U V hpos)
    (crossProd_dvd_delta_mul_delta_mul_crossLcm_pow_impl U V hcard)
    (delta_mul_delta_le_crossProd_of_cross_pos_impl U V hcard hpos)

/-- The primary-part quotient for two disjoint subsets of a smooth set. -/
theorem primaryPart_delta_mul_delta_div_crossProd_le_impl
    (S X U V : Finset ℕ) {p : ℕ} (hp : p ∈ S) (hcard : U.card = V.card)
    (hS : SmoothSums S X) (hUX : U ⊆ X) (hVX : V ⊆ X) (hUV : Disjoint U V) :
    (supportPart {p} (delta U * delta V) : ℝ) / (supportPart {p} (crossProd U V) : ℝ) ≤
      (supportPart (S.erase p) (crossLcm U V) : ℝ) ^ U.card := by
  exact primaryPart_delta_mul_delta_div_crossProd_le_of_crossSmooth_impl S U V hp hcard
    (crossSmooth_of_disjoint_subsets S X U V hS hUX hVX hUV)

/-- Every prime-power component of the cross-sum lcm is at most twice a
positive common upper bound on the vertices. -/
lemma crossLcm_primePower_le_of_bounded (U V : Finset ℕ) (H : ℕ)
    (hH : 0 < H) (hU : ∀ u ∈ U, u ≤ H) (hV : ∀ v ∈ V, v ≤ H)
    (hpos : ∀ u ∈ U, ∀ v ∈ V, 0 < u + v) (p : ℕ) :
    p ^ (crossLcm U V).factorization p ≤ 2 * H := by
  by_cases hp : p.Prime
  · by_cases hpairs : (U ×ˢ V).Nonempty
    · have hf : ∀ uv ∈ U ×ˢ V, uv.1 + uv.2 ≠ 0 := by
        intro uv huv
        have hmem := Finset.mem_product.mp huv
        exact (hpos uv.1 hmem.1 uv.2 hmem.2).ne'
      have hv : (crossLcm U V).factorization p =
          (U ×ˢ V).sup (fun uv => (uv.1 + uv.2).factorization p) := by
        exact Finset.factorization_lcm hf p
      obtain ⟨uv, huv, hmax⟩ := Finset.exists_mem_eq_sup
        (U ×ˢ V) hpairs (fun uv => (uv.1 + uv.2).factorization p)
      rw [hv, hmax]
      have hmem := Finset.mem_product.mp huv
      have hpart : p ^ (uv.1 + uv.2).factorization p ∣ uv.1 + uv.2 :=
        (hp.pow_dvd_iff_le_factorization (hf uv huv)).mpr le_rfl
      calc
        _ ≤ uv.1 + uv.2 := Nat.le_of_dvd (hpos uv.1 hmem.1 uv.2 hmem.2) hpart
        _ ≤ 2 * H := by
          have h1 := hU uv.1 hmem.1
          have h2 := hV uv.2 hmem.2
          omega
    · have hempty : U ×ˢ V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpairs
      have hlcm : crossLcm U V = 1 := by simp [crossLcm, hempty]
      rw [hlcm]
      simp only [Nat.factorization_one, Finsupp.zero_apply, pow_zero]
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime (crossLcm U V) hp, pow_zero]
    omega

/-- The `T`-part of the grid lcm has one height factor for each member of `T`. -/
lemma supportPart_crossLcm_le_pow_of_bounded (U V T : Finset ℕ) (H : ℕ)
    (hH : 0 < H) (hU : ∀ u ∈ U, u ≤ H) (hV : ∀ v ∈ V, v ≤ H)
    (hpos : ∀ u ∈ U, ∀ v ∈ V, 0 < u + v) :
    supportPart T (crossLcm U V) ≤ (2 * H) ^ T.card := by
  unfold supportPart
  calc
    _ ≤ ∏ _p ∈ T, 2 * H :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun p _ => crossLcm_primePower_le_of_bounded U V H hH hU hV hpos p)
    _ = _ := Finset.prod_const _

/-- The `S \ {p}`-part has one fewer height factor. -/
lemma supportPart_erase_crossLcm_le_pow_of_bounded (S U V : Finset ℕ) {p : ℕ}
    (hp : p ∈ S) (H : ℕ) (hH : 0 < H)
    (hU : ∀ u ∈ U, u ≤ H) (hV : ∀ v ∈ V, v ≤ H)
    (hpos : ∀ u ∈ U, ∀ v ∈ V, 0 < u + v) :
    supportPart (S.erase p) (crossLcm U V) ≤ (2 * H) ^ (S.card - 1) := by
  simpa [Finset.card_erase_of_mem hp] using
    supportPart_crossLcm_le_pow_of_bounded U V (S.erase p) H hH hU hV hpos

/-- The primary quotient is at most `(2H) ^ ((|S|-1) * |U|)`. -/
theorem primaryPart_delta_mul_delta_div_crossProd_le_pow_of_bounded_impl
    (S U V : Finset ℕ) {p : ℕ} (hp : p ∈ S) (hcard : U.card = V.card)
    (hS : CrossSmooth S U V) (H : ℕ) (hH : 0 < H)
    (hU : ∀ u ∈ U, u ≤ H) (hV : ∀ v ∈ V, v ≤ H) :
    (supportPart {p} (delta U * delta V) : ℝ) / (supportPart {p} (crossProd U V) : ℝ) ≤
      ((2 * H : ℕ) : ℝ) ^ ((S.card - 1) * U.card) := by
  have hbound : (supportPart (S.erase p) (crossLcm U V) : ℝ) ≤
      ((2 * H : ℕ) : ℝ) ^ (S.card - 1) := by
    exact_mod_cast supportPart_erase_crossLcm_le_pow_of_bounded S U V hp H hH hU hV
      (cross_pos_of_smooth S U V hS)
  calc
    _ ≤ (supportPart (S.erase p) (crossLcm U V) : ℝ) ^ U.card :=
      primaryPart_delta_mul_delta_div_crossProd_le_of_crossSmooth_impl S U V hp hcard hS
    _ ≤ (((2 * H : ℕ) : ℝ) ^ (S.card - 1)) ^ U.card := by
      gcongr
    _ = _ := (pow_mul _ _ _).symm

/-- The full primary-part comparison with the ambient height substituted. -/
theorem primaryPart_delta_mul_delta_div_crossProd_le_height_impl
    (S X U V : Finset ℕ) {p : ℕ} (hp : p ∈ S) (hcard : U.card = V.card)
    (hS : SmoothSums S X) (hX : 0 < height X)
    (hUX : U ⊆ X) (hVX : V ⊆ X) (hUV : Disjoint U V) :
    (supportPart {p} (delta U * delta V) : ℝ) / (supportPart {p} (crossProd U V) : ℝ) ≤
      ((2 * height X : ℕ) : ℝ) ^ ((S.card - 1) * U.card) := by
  apply primaryPart_delta_mul_delta_div_crossProd_le_pow_of_bounded_impl S U V hp hcard
    (crossSmooth_of_disjoint_subsets S X U V hS hUX hVX hUV) (height X) hX
  · intro u hu
    change u ≤ X.sup id
    exact Finset.le_sup (f := id) (hUX hu)
  · intro v hv
    change v ≤ X.sup id
    exact Finset.le_sup (f := id) (hVX hv)

/-- A uniform positive vertex bound bounds the entire smooth grid lcm. -/
theorem crossLcm_le_pow_of_bounded_impl (S U V : Finset ℕ) (H : ℕ)
    (hH : 0 < H) (hU : ∀ u ∈ U, u ≤ H) (hV : ∀ v ∈ V, v ≤ H)
    (hS : CrossSmooth S U V) : crossLcm U V ≤ (2 * H) ^ S.card := by
  calc
    crossLcm U V = supportPart S (crossLcm U V) :=
      (supportPart_eq_self_of_mem_factoredNumbers (crossLcm_mem_factoredNumbers S U V hS)).symm
    _ ≤ (2 * H) ^ S.card := supportPart_crossLcm_le_pow_of_bounded U V S H hH hU hV
      (cross_pos_of_smooth S U V hS)

/-- The grid lcm bound for disjoint subsets of a smooth ambient set. -/
theorem crossLcm_le_height_pow_impl (S X U V : Finset ℕ)
    (hX : 0 < height X) (hS : SmoothSums S X) (hUX : U ⊆ X) (hVX : V ⊆ X)
    (hUV : Disjoint U V) : crossLcm U V ≤ (2 * height X) ^ S.card := by
  apply crossLcm_le_pow_of_bounded_impl S U V (height X) hX _ _
    (crossSmooth_of_disjoint_subsets S X U V hS hUX hVX hUV)
  · intro u hu
    change u ≤ X.sup id
    exact Finset.le_sup (f := id) (hUX hu)
  · intro v hv
    change v ≤ X.sup id
    exact Finset.le_sup (f := id) (hVX hv)

/-- The part of the grid lcm away from `p` saves one factor of `2H`. -/
theorem supportPart_erase_crossLcm_le_height_pow_impl (S X U V : Finset ℕ) {p : ℕ}
    (hp : p ∈ S) (hX : 0 < height X) (hS : SmoothSums S X)
    (hUX : U ⊆ X) (hVX : V ⊆ X) (hUV : Disjoint U V) :
    supportPart (S.erase p) (crossLcm U V) ≤ (2 * height X) ^ (S.card - 1) := by
  apply supportPart_erase_crossLcm_le_pow_of_bounded S U V hp (height X) hX _ _
    (cross_pos_of_smooth S U V (crossSmooth_of_disjoint_subsets S X U V hS hUX hVX hUV))
  · intro u hu
    change u ≤ X.sup id
    exact Finset.le_sup (f := id) (hUX hu)
  · intro v hv
    change v ≤ X.sup id
    exact Finset.le_sup (f := id) (hVX hv)

@[simp] lemma supportPart_singleton (p n : ℕ) :
    supportPart {p} n = p ^ n.factorization p := by
  simp [supportPart]

end Erdos126Support.ProductGrid

namespace Erdos126Support

/-- Equal-size grid divisibility.  Disjointness and positivity are unnecessary,
and zero cross-sums are included. -/
theorem crossProd_dvd_delta_mul_delta_mul_crossLcm_pow
    (U V : Finset ℕ) (hcard : U.card = V.card) :
    crossProd U V ∣ delta U * delta V * crossLcm U V ^ U.card :=
  ProductGrid.crossProd_dvd_delta_mul_delta_mul_crossLcm_pow_impl U V hcard

/-- The Vandermonde product is bounded by an equal-size grid product whenever
the cross-sums are positive. -/
theorem delta_mul_delta_le_crossProd_of_cross_pos
    (U V : Finset ℕ) (hcard : U.card = V.card)
    (hpos : ∀ u ∈ U, ∀ v ∈ V, 0 < u + v) :
    delta U * delta V ≤ crossProd U V :=
  ProductGrid.delta_mul_delta_le_crossProd_of_cross_pos_impl U V hcard hpos

/-- The Vandermonde product is bounded by the equal-size positive grid. -/
theorem delta_mul_delta_le_crossProd
    (U V : Finset ℕ) (hcard : U.card = V.card) (hU : Positive U) (hV : Positive V) :
    delta U * delta V ≤ crossProd U V := by
  apply delta_mul_delta_le_crossProd_of_cross_pos U V hcard
  intro u hu v hv
  exact add_pos (hU u hu) (hV v hv)

/-- The real primary-part comparison assuming only smoothness of cross-sums. -/
theorem primaryPart_delta_mul_delta_div_crossProd_le_of_crossSmooth
    (S U V : Finset ℕ) {p : ℕ} (hp : p ∈ S) (hcard : U.card = V.card)
    (hS : ∀ u ∈ U, ∀ v ∈ V, u + v ∈ Nat.factoredNumbers S) :
    (supportPart {p} (delta U * delta V) : ℝ) / (supportPart {p} (crossProd U V) : ℝ) ≤
      (supportPart (S.erase p) (crossLcm U V) : ℝ) ^ U.card :=
  ProductGrid.primaryPart_delta_mul_delta_div_crossProd_le_of_crossSmooth_impl S U V hp hcard hS

/-- The real primary-part comparison for disjoint subsets of a smooth set. -/
theorem primaryPart_delta_mul_delta_div_crossProd_le
    (S X U V : Finset ℕ) {p : ℕ} (hp : p ∈ S) (hcard : U.card = V.card)
    (hS : SmoothSums S X) (hUX : U ⊆ X) (hVX : V ⊆ X) (hUV : Disjoint U V) :
    (supportPart {p} (delta U * delta V) : ℝ) / (supportPart {p} (crossProd U V) : ℝ) ≤
      (supportPart (S.erase p) (crossLcm U V) : ℝ) ^ U.card :=
  ProductGrid.primaryPart_delta_mul_delta_div_crossProd_le_impl S X U V hp hcard hS hUX hVX hUV

/-- The primary quotient with singleton support written as prime powers. -/
theorem primePower_delta_mul_delta_div_crossProd_le
    (S X U V : Finset ℕ) {p : ℕ} (hp : p ∈ S) (hcard : U.card = V.card)
    (hS : SmoothSums S X) (hUX : U ⊆ X) (hVX : V ⊆ X) (hUV : Disjoint U V) :
    ((p ^ (delta U * delta V).factorization p : ℕ) : ℝ) /
        ((p ^ (crossProd U V).factorization p : ℕ) : ℝ) ≤
      (supportPart (S.erase p) (crossLcm U V) : ℝ) ^ U.card := by
  simpa only [ProductGrid.supportPart_singleton] using
    primaryPart_delta_mul_delta_div_crossProd_le S X U V hp hcard hS hUX hVX hUV

/-- Height bound for the grid lcm of disjoint subsets of a smooth set. -/
theorem crossLcm_le_height_pow (S X U V : Finset ℕ)
    (hX : 0 < height X) (hS : SmoothSums S X) (hUX : U ⊆ X) (hVX : V ⊆ X)
    (hUV : Disjoint U V) : crossLcm U V ≤ (2 * height X) ^ S.card :=
  ProductGrid.crossLcm_le_height_pow_impl S X U V hX hS hUX hVX hUV

/-- Height bound for the part of the grid lcm supported away from `p`. -/
theorem supportPart_erase_crossLcm_le_height_pow (S X U V : Finset ℕ) {p : ℕ}
    (hp : p ∈ S) (hX : 0 < height X) (hS : SmoothSums S X)
    (hUX : U ⊆ X) (hVX : V ⊆ X) (hUV : Disjoint U V) :
    supportPart (S.erase p) (crossLcm U V) ≤ (2 * height X) ^ (S.card - 1) :=
  ProductGrid.supportPart_erase_crossLcm_le_height_pow_impl S X U V hp hX hS hUX hVX hUV

/-- The full grid primary-part comparison with the ambient height substituted. -/
theorem primaryPart_delta_mul_delta_div_crossProd_le_height
    (S X U V : Finset ℕ) {p : ℕ} (hp : p ∈ S) (hcard : U.card = V.card)
    (hS : SmoothSums S X) (hX : 0 < height X)
    (hUX : U ⊆ X) (hVX : V ⊆ X) (hUV : Disjoint U V) :
    (supportPart {p} (delta U * delta V) : ℝ) / (supportPart {p} (crossProd U V) : ℝ) ≤
      ((2 * height X : ℕ) : ℝ) ^ ((S.card - 1) * U.card) :=
  ProductGrid.primaryPart_delta_mul_delta_div_crossProd_le_height_impl S X U V hp hcard hS hX hUX hVX hUV

end Erdos126Support
