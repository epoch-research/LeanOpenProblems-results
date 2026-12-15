import Submission.Basic

/-!
# Single-set product comparison

The comparison is proved prime by prime.  For a fixed prime-power modulus,
counting all ordered pairs (including the diagonal) and applying the
arithmetic-geometric mean inequality to the sizes of opposite residue fibers
bounds the excess of sum-divisible pairs by half the number of vertices.
-/

namespace Erdos126Support.ProductSingle

open Finset

lemma mem_orderedPairs_iff {B : Finset ℕ} {a b : ℕ} :
    (a, b) ∈ orderedPairs B ↔ a ∈ B ∧ b ∈ B ∧ a < b := by
  simp [orderedPairs, and_assoc]

lemma pair_sum_pos {B : Finset ℕ} {ab : ℕ × ℕ} (h : ab ∈ orderedPairs B) :
    0 < ab.1 + ab.2 := by
  have ht : ab.1 < ab.2 := (Finset.mem_filter.mp h).2
  omega

lemma pair_diff_pos {B : Finset ℕ} {ab : ℕ × ℕ} (h : ab ∈ orderedPairs B) :
    0 < ab.2 - ab.1 := by
  have ht : ab.1 < ab.2 := (Finset.mem_filter.mp h).2
  omega

lemma sumProd_pos (B : Finset ℕ) : 0 < sumProd B := by
  unfold sumProd
  exact Finset.prod_pos fun _ h => pair_sum_pos h

lemma delta_pos (B : Finset ℕ) : 0 < delta B := by
  unfold delta
  exact Finset.prod_pos fun _ h => pair_diff_pos h

lemma sumLcm_pos (B : Finset ℕ) : 0 < sumLcm B := by
  apply Nat.pos_of_ne_zero
  unfold sumLcm
  exact Finset.lcm_ne_zero_iff.mpr (fun _ h => (pair_sum_pos h).ne')

/-- The Vandermonde product is at most the pair-sum product, term by term. -/
theorem delta_le_sumProd_impl (B : Finset ℕ) : delta B ≤ sumProd B := by
  unfold delta sumProd
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun ab _ => by omega)

/-- Number of ordered pairs including diagonal, satisfying a binary relation. -/
def allPairCount (B : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] : ℕ :=
  ((B ×ˢ B).filter fun ab => R ab.1 ab.2).card

/-- Number of increasing pairs satisfying a binary relation. -/
def edgePairCount (B : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] : ℕ :=
  ((orderedPairs B).filter fun ab => R ab.1 ab.2).card

lemma allPairCount_eq_sum (B : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] :
    allPairCount B R = ∑ a ∈ B, (B.filter fun b => R a b).card := by
  unfold allPairCount
  rw [card_eq_sum_ones, sum_filter, sum_product]
  simp

def fiberCount {α : Type*} [DecidableEq α] (B : Finset ℕ) (f : ℕ → α) (r : α) : ℕ :=
  (B.filter fun a => f a = r).card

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

lemma allPairs_perm_le_equal {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset ℕ) (f : ℕ → α) (e : α ≃ α) :
    allPairCount B (fun a b => f b = e (f a)) ≤
      allPairCount B (fun a b => f b = f a) := by
  let c : α → ℕ := fiberCount B f
  have he : allPairCount B (fun a b => f b = e (f a)) =
      ∑ r : α, c r * c (e r) := by
    rw [allPairCount_eq_sum]
    exact sum_fiber_counts B f (fun x => c (e x))
  have h1 : allPairCount B (fun a b => f b = f a) =
      ∑ r : α, c r * c r := by
    rw [allPairCount_eq_sum]
    exact sum_fiber_counts B f c
  rw [he, h1]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun r _ => two_mul_le_add_sq (c r) (c (e r)))
  simp only [mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hp : (∑ r : α, c (e r) ^ 2) = ∑ r : α, c r ^ 2 :=
    e.sum_comp (fun r => c r ^ 2)
  rw [hp] at h
  simp only [sq] at h
  omega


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

lemma edge_perm_le_equal_add_half {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset ℕ) (f : ℕ → α) (e : α ≃ α)
    (hs : ∀ a b, f b = e (f a) ↔ f a = e (f b)) :
    edgePairCount B (fun a b => f b = e (f a)) ≤
      edgePairCount B (fun a b => f b = f a) + B.card / 2 := by
  have h := allPairs_perm_le_equal B f e
  rw [allPairCount_eq_twice_edge_add_diag B _ hs,
      allPairCount_eq_twice_edge_add_diag B _ (fun _ _ => eq_comm)] at h
  simp only [filter_true] at h
  omega


/-- The number of increasing pairs whose sum is divisible by `q`. -/
def sumDivCount (B : Finset ℕ) (q : ℕ) : ℕ :=
  ((orderedPairs B).filter fun ab => q ∣ ab.1 + ab.2).card

/-- The number of increasing pairs whose difference is divisible by `q`. -/
def diffDivCount (B : Finset ℕ) (q : ℕ) : ℕ :=
  ((orderedPairs B).filter fun ab => q ∣ ab.2 - ab.1).card

/-- At every positive modulus, the excess sum count is at most `card / 2`. -/
theorem sumDivCount_le_diffDivCount (B : Finset ℕ) {q : ℕ} (hq : 0 < q) :
    sumDivCount B q ≤ diffDivCount B q + B.card / 2 := by
  have : NeZero q := ⟨hq.ne'⟩
  let f : ℕ → ZMod q := fun a => a
  let e : ZMod q ≃ ZMod q := Equiv.neg _
  have hs : ∀ a b, f b = e (f a) ↔ f a = e (f b) := by
    intro a b
    change (b : ZMod q) = -(a : ZMod q) ↔ (a : ZMod q) = -(b : ZMod q)
    rw [eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, add_comm]
  have h := edge_perm_le_equal_add_half B f e hs
  have hsum : edgePairCount B (fun a b => f b = e (f a)) = sumDivCount B q := by
    unfold edgePairCount sumDivCount
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro ab hab
    change ((ab.2 : ZMod q) = -(ab.1 : ZMod q)) ↔ q ∣ ab.1 + ab.2
    rw [← ZMod.natCast_eq_zero_iff (ab.1 + ab.2) q, Nat.cast_add,
      eq_neg_iff_add_eq_zero, add_comm]
  have hdiff : edgePairCount B (fun a b => f b = f a) = diffDivCount B q := by
    unfold edgePairCount diffDivCount
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro ab hab
    have hablt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
    change ((ab.2 : ZMod q) = (ab.1 : ZMod q)) ↔ q ∣ ab.2 - ab.1
    rw [← ZMod.natCast_eq_zero_iff (ab.2 - ab.1) q, Nat.cast_sub hablt.le, sub_eq_zero]
  rw [hsum, hdiff] at h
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

/-- The valuation of the pair-sum product is the sum of the counts up to the
valuation of the pair-sum lcm. -/
lemma factorization_sumProd_eq_sum_counts (B : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    (sumProd B).factorization p =
      ∑ j ∈ Finset.range ((sumLcm B).factorization p), sumDivCount B (p ^ (j + 1)) := by
  let e := (sumLcm B).factorization p
  calc
    (sumProd B).factorization p =
        ∑ ab ∈ orderedPairs B, (ab.1 + ab.2).factorization p := by
      unfold sumProd
      apply Nat.factorization_prod_apply
      intro ab hab
      exact (pair_sum_pos hab).ne'
    _ = ∑ ab ∈ orderedPairs B, ∑ j ∈ Finset.range e,
        if p ^ (j + 1) ∣ ab.1 + ab.2 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro ab hab
      have hle : (ab.1 + ab.2).factorization p ≤ e := by
        apply (Nat.factorization_le_iff_dvd (pair_sum_pos hab).ne' (sumLcm_pos B).ne').mpr _ p
        exact Finset.dvd_lcm hab
      rw [sum_pow_dvd_eq_min _ _ _ hp (pair_sum_pos hab).ne', min_eq_right hle]
    _ = ∑ j ∈ Finset.range e, ∑ ab ∈ orderedPairs B,
        if p ^ (j + 1) ∣ ab.1 + ab.2 then 1 else 0 := Finset.sum_comm
    _ = _ := by simp [sumDivCount, e]

/-- Truncating the difference-valuation counts can only decrease their sum. -/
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

/-- Prime-by-prime comparison of valuations. -/
lemma factorization_sumProd_le (B : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    (sumProd B).factorization p ≤
      (delta B).factorization p + (B.card / 2) * (sumLcm B).factorization p := by
  let e := (sumLcm B).factorization p
  have hc : (∑ j ∈ Finset.range e, sumDivCount B (p ^ (j + 1))) ≤
      ∑ j ∈ Finset.range e, (diffDivCount B (p ^ (j + 1)) + B.card / 2) := by
    apply Finset.sum_le_sum
    intro j _
    exact sumDivCount_le_diffDivCount B (pow_pos hp.pos _)
  rw [Finset.sum_add_distrib] at hc
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hc
  have hd := sum_diff_counts_le_factorization_delta B hp e
  rw [factorization_sumProd_eq_sum_counts B hp]
  have hc' := hc.trans (Nat.add_le_add_right hd (e * (B.card / 2)))
  simpa [e, Nat.mul_comm] using hc'

/-- The pair-sum product divides the Vandermonde product times the least
common multiple of the pair sums to the power `floor(card / 2)`. -/
theorem sumProd_dvd_delta_mul_sumLcm_pow_impl (B : Finset ℕ) :
    sumProd B ∣ delta B * sumLcm B ^ (B.card / 2) := by
  apply (Nat.factorization_prime_le_iff_dvd (sumProd_pos B).ne'
    (mul_pos (delta_pos B) (pow_pos (sumLcm_pos B) _)).ne').mp
  intro p hp
  rw [Nat.factorization_mul (delta_pos B).ne' (pow_ne_zero _ (sumLcm_pos B).ne'),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
  exact factorization_sumProd_le B hp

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

/-- If every pair sum is `S`-smooth, then their product is `S`-smooth. -/
lemma sumProd_mem_factoredNumbers (S B : Finset ℕ) (hS : SmoothSums S B) :
    sumProd B ∈ Nat.factoredNumbers S := by
  unfold sumProd
  have h1 : (1 : ℕ) ∈ Nat.factoredNumbers S := by
    rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
    simp
  refine Finset.prod_induction _ (fun n => n ∈ Nat.factoredNumbers S)
    (fun _ _ ha hb => Nat.mul_mem_factoredNumbers ha hb) h1 ?_
  intro ab hab
  have h := Finset.mem_filter.mp hab
  have hmem := Finset.mem_product.mp h.1
  exact hS ab.1 hmem.1 ab.2 hmem.2 (ne_of_lt h.2)

/-- The crucial real primary-part bound, with no primality or positivity
assumptions beyond `SmoothSums`.  In particular it applies to every `p ∈ S`. -/
theorem primaryPart_delta_div_sumProd_le_impl (S B : Finset ℕ) {p : ℕ}
    (hp : p ∈ S) (hS : SmoothSums S B) :
    (supportPart {p} (delta B) : ℝ) / (supportPart {p} (sumProd B) : ℝ) ≤
      (supportPart (S.erase p) (sumLcm B) : ℝ) ^ (B.card / 2) := by
  exact primaryPart_div_le_of_dvd_of_le S hp (delta_pos B) (sumProd_mem_factoredNumbers S B hS)
    (sumLcm_pos B) (sumProd_dvd_delta_mul_sumLcm_pow_impl B) (delta_le_sumProd_impl B)

lemma supportPart_union_of_disjoint (S T : Finset ℕ) (hST : Disjoint S T) (n : ℕ) :
    supportPart S n * supportPart T n = supportPart (S ∪ T) n := by
  unfold supportPart
  exact (Finset.prod_union hST).symm

/-- A complementary-part estimate derived from the same two product comparisons. -/
theorem supportPart_disjoint_le_of_dvd_of_le (S T : Finset ℕ)
    {D P M m : ℕ} (hST : Disjoint S T) (hD : 0 < D)
    (hP : P ∈ Nat.factoredNumbers S) (hM : 0 < M)
    (hdiv : P ∣ D * M ^ m) (hle : D ≤ P) :
    supportPart T D ≤ supportPart S M ^ m := by
  have hP0 : P ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hP
  have hDM0 : D * M ^ m ≠ 0 := (mul_pos hD (pow_pos hM m)).ne'
  have hDpart : supportPart S D * supportPart T D ∣ D := by
    rw [supportPart_union_of_disjoint S T hST]
    exact supportPart_dvd _ hD.ne'
  have hAway : supportPart S P ∣ supportPart S D * supportPart S M ^ m := by
    have h := supportPart_dvd_supportPart S hP0 hDM0 hdiv
    rw [supportPart_mul S hD.ne' (pow_ne_zero _ hM.ne'), supportPart_pow] at h
    exact h
  have hposD : 0 < supportPart S D := supportPart_pos _ _
  have hposDM : 0 < supportPart S D * supportPart S M ^ m :=
    mul_pos hposD (pow_pos (supportPart_pos _ _) _)
  apply Nat.le_of_mul_le_mul_left (c := supportPart S D) _ hposD
  calc
    supportPart S D * supportPart T D ≤ D := Nat.le_of_dvd hD hDpart
    _ ≤ P := hle
    _ = supportPart S P := (supportPart_eq_self_of_mem_factoredNumbers hP).symm
    _ ≤ supportPart S D * supportPart S M ^ m := Nat.le_of_dvd hposDM hAway

/-- Every part supported outside `S` satisfies the complementary comparison. -/
theorem supportPart_delta_le_supportPart_sumLcm_pow_of_disjoint
    (S T B : Finset ℕ) (hST : Disjoint S T) (hS : SmoothSums S B) :
    supportPart T (delta B) ≤ supportPart S (sumLcm B) ^ (B.card / 2) := by
  exact supportPart_disjoint_le_of_dvd_of_le S T hST (delta_pos B)
    (sumProd_mem_factoredNumbers S B hS) (sumLcm_pos B)
    (sumProd_dvd_delta_mul_sumLcm_pow_impl B) (delta_le_sumProd_impl B)

/-- The part of `delta B` supported on the primes outside `S` is at most
`sumLcm B ^ floor(card B / 2)`.  The finite support is exactly the primes
actually occurring in `delta B` outside `S`. -/
theorem outsidePart_delta_le_sumLcm_pow_impl (S B : Finset ℕ) (hS : SmoothSums S B) :
    supportPart ((delta B).primeFactors \ S) (delta B) ≤ sumLcm B ^ (B.card / 2) := by
  have hST : Disjoint S ((delta B).primeFactors \ S) := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact (Finset.mem_sdiff.mp hp').2 hp
  calc
    supportPart ((delta B).primeFactors \ S) (delta B) ≤
        supportPart S (sumLcm B) ^ (B.card / 2) :=
      supportPart_delta_le_supportPart_sumLcm_pow_of_disjoint S _ B hST hS
    _ ≤ sumLcm B ^ (B.card / 2) := by
      gcongr
      exact Nat.le_of_dvd (sumLcm_pos B) (supportPart_dvd S (sumLcm_pos B).ne')

@[simp] lemma supportPart_singleton (p n : ℕ) :
    supportPart {p} n = p ^ n.factorization p := by
  simp [supportPart]

/-- The primary inequality with the singleton support expanded to prime powers. -/
theorem primePower_delta_div_sumProd_le_impl (S B : Finset ℕ) {p : ℕ}
    (hp : p ∈ S) (hS : SmoothSums S B) :
    ((p ^ (delta B).factorization p : ℕ) : ℝ) /
        ((p ^ (sumProd B).factorization p : ℕ) : ℝ) ≤
      (supportPart (S.erase p) (sumLcm B) : ℝ) ^ (B.card / 2) := by
  simpa only [supportPart_singleton] using primaryPart_delta_div_sumProd_le_impl S B hp hS

/-- Every prime-power component of the pair-sum lcm is at most `2 * H`
when all vertices are at most the positive bound `H`. -/
lemma sumLcm_primePower_le_of_bounded (B : Finset ℕ) (H : ℕ)
    (hH : 0 < H) (hB : ∀ b ∈ B, b ≤ H) (p : ℕ) :
    p ^ (sumLcm B).factorization p ≤ 2 * H := by
  by_cases hp : p.Prime
  · by_cases hpairs : (orderedPairs B).Nonempty
    · have hf : ∀ ab ∈ orderedPairs B, ab.1 + ab.2 ≠ 0 :=
        fun _ hab => (pair_sum_pos hab).ne'
      have hv : (sumLcm B).factorization p =
          (orderedPairs B).sup (fun ab => (ab.1 + ab.2).factorization p) := by
        exact Finset.factorization_lcm hf p
      obtain ⟨ab, hab, hmax⟩ := Finset.exists_mem_eq_sup
        (orderedPairs B) hpairs (fun ab => (ab.1 + ab.2).factorization p)
      rw [hv, hmax]
      have habs := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
      have hpart : p ^ (ab.1 + ab.2).factorization p ∣ ab.1 + ab.2 :=
        (hp.pow_dvd_iff_le_factorization (hf ab hab)).mpr le_rfl
      calc
        _ ≤ ab.1 + ab.2 := Nat.le_of_dvd (pair_sum_pos hab) hpart
        _ ≤ 2 * H := by have h1 := hB _ habs.1; have h2 := hB _ habs.2; omega
    · have hempty : orderedPairs B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpairs
      have hlcm : sumLcm B = 1 := by simp [sumLcm, hempty]
      rw [hlcm]
      simp only [Nat.factorization_one, Finsupp.zero_apply, pow_zero]
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime (sumLcm B) hp, pow_zero]
    omega

/-- The `T`-part of the pair-sum lcm is bounded by `(2H)^|T|`. -/
lemma supportPart_sumLcm_le_pow_of_bounded (B T : Finset ℕ) (H : ℕ)
    (hH : 0 < H) (hB : ∀ b ∈ B, b ≤ H) :
    supportPart T (sumLcm B) ≤ (2 * H) ^ T.card := by
  unfold supportPart
  calc
    _ ≤ ∏ _p ∈ T, 2 * H :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun p _ => sumLcm_primePower_le_of_bounded B H hH hB p)
    _ = _ := Finset.prod_const _

/-- The pair-sum lcm itself is smooth when all pair sums are smooth. -/
lemma sumLcm_mem_factoredNumbers (S B : Finset ℕ) (hS : SmoothSums S B) :
    sumLcm B ∈ Nat.factoredNumbers S := by
  apply Nat.mem_factoredNumbers_of_dvd (sumProd_mem_factoredNumbers S B hS)
  unfold sumLcm sumProd
  exact Finset.lcm_dvd_prod _ _

/-- A uniform positive vertex bound gives the full lcm height bound. -/
theorem sumLcm_le_pow_of_bounded (S B : Finset ℕ) (H : ℕ)
    (hH : 0 < H) (hB : ∀ b ∈ B, b ≤ H) (hS : SmoothSums S B) :
    sumLcm B ≤ (2 * H) ^ S.card := by
  calc
    sumLcm B = supportPart S (sumLcm B) :=
      (supportPart_eq_self_of_mem_factoredNumbers (sumLcm_mem_factoredNumbers S B hS)).symm
    _ ≤ (2 * H) ^ S.card := supportPart_sumLcm_le_pow_of_bounded B S H hH hB

/-- Removing one member of the support saves one factor `2H`. -/
theorem supportPart_erase_sumLcm_le_pow_of_bounded (S B : Finset ℕ) {p : ℕ}
    (hp : p ∈ S) (H : ℕ) (hH : 0 < H) (hB : ∀ b ∈ B, b ≤ H) :
    supportPart (S.erase p) (sumLcm B) ≤ (2 * H) ^ (S.card - 1) := by
  simpa [Finset.card_erase_of_mem hp] using
    supportPart_sumLcm_le_pow_of_bounded B (S.erase p) H hH hB

/-- The primary quotient is at most `(2H) ^ ((|S|-1) floor(|B|/2))`. -/
theorem primaryPart_delta_div_sumProd_le_pow_of_bounded (S B : Finset ℕ) {p : ℕ}
    (hp : p ∈ S) (hS : SmoothSums S B) (H : ℕ) (hH : 0 < H)
    (hB : ∀ b ∈ B, b ≤ H) :
    (supportPart {p} (delta B) : ℝ) / (supportPart {p} (sumProd B) : ℝ) ≤
      ((2 * H : ℕ) : ℝ) ^ ((S.card - 1) * (B.card / 2)) := by
  have hbound : (supportPart (S.erase p) (sumLcm B) : ℝ) ≤
      ((2 * H : ℕ) : ℝ) ^ (S.card - 1) := by
    exact_mod_cast supportPart_erase_sumLcm_le_pow_of_bounded S B hp H hH hB
  calc
    _ ≤ (supportPart (S.erase p) (sumLcm B) : ℝ) ^ (B.card / 2) :=
      primaryPart_delta_div_sumProd_le_impl S B hp hS
    _ ≤ (((2 * H : ℕ) : ℝ) ^ (S.card - 1)) ^ (B.card / 2) := by
      gcongr
    _ = _ := (pow_mul _ _ _).symm

/-- The lcm bound for a subset of a positive-height ambient finite set. -/
theorem sumLcm_le_height_pow_impl (S X B : Finset ℕ) (hX : 0 < height X)
    (hBX : B ⊆ X) (hS : SmoothSums S B) :
    sumLcm B ≤ (2 * height X) ^ S.card := by
  apply sumLcm_le_pow_of_bounded S B (height X) hX _ hS
  intro b hb
  change b ≤ X.sup id
  exact Finset.le_sup (f := id) (hBX hb)

/-- The primary-part inequality with the ambient height substituted. -/
theorem primaryPart_delta_div_sumProd_le_height_impl (S X B : Finset ℕ) {p : ℕ}
    (hp : p ∈ S) (hS : SmoothSums S B) (hX : 0 < height X) (hBX : B ⊆ X) :
    (supportPart {p} (delta B) : ℝ) / (supportPart {p} (sumProd B) : ℝ) ≤
      ((2 * height X : ℕ) : ℝ) ^ ((S.card - 1) * (B.card / 2)) := by
  apply primaryPart_delta_div_sumProd_le_pow_of_bounded S B hp hS (height X) hX
  intro b hb
  change b ≤ X.sup id
  exact Finset.le_sup (f := id) (hBX hb)

/-- The `S \ {p}`-part of the lcm has one fewer height factor. -/
theorem supportPart_erase_sumLcm_le_height_pow_impl (S X B : Finset ℕ) {p : ℕ}
    (hp : p ∈ S) (hX : 0 < height X) (hBX : B ⊆ X) :
    supportPart (S.erase p) (sumLcm B) ≤ (2 * height X) ^ (S.card - 1) := by
  apply supportPart_erase_sumLcm_le_pow_of_bounded S B hp (height X) hX
  intro b hb
  change b ≤ X.sup id
  exact Finset.le_sup (f := id) (hBX hb)

/-- The complementary part of the Vandermonde product, bounded by height. -/
theorem outsidePart_delta_le_height_pow_impl (S X B : Finset ℕ)
    (hX : 0 < height X) (hBX : B ⊆ X) (hS : SmoothSums S B) :
    supportPart ((delta B).primeFactors \ S) (delta B) ≤
      (2 * height X) ^ (S.card * (B.card / 2)) := by
  calc
    _ ≤ sumLcm B ^ (B.card / 2) := outsidePart_delta_le_sumLcm_pow_impl S B hS
    _ ≤ ((2 * height X) ^ S.card) ^ (B.card / 2) :=
      Nat.pow_le_pow_left (sumLcm_le_height_pow_impl S X B hX hBX hS) _
    _ = _ := (pow_mul _ _ _).symm

end Erdos126Support.ProductSingle

namespace Erdos126Support

/-- The Vandermonde product is bounded by the product of distinct pair sums. -/
theorem delta_le_sumProd (B : Finset ℕ) : delta B ≤ sumProd B :=
  ProductSingle.delta_le_sumProd_impl B

/-- The one-set product divisibility comparison. -/
theorem sumProd_dvd_delta_mul_sumLcm_pow (B : Finset ℕ) :
    sumProd B ∣ delta B * sumLcm B ^ (B.card / 2) :=
  ProductSingle.sumProd_dvd_delta_mul_sumLcm_pow_impl B

/-- The real primary-part comparison for a smooth set of pair sums. -/
theorem primaryPart_delta_div_sumProd_le (S B : Finset ℕ) {p : ℕ}
    (hp : p ∈ S) (hS : SmoothSums S B) :
    (supportPart {p} (delta B) : ℝ) / (supportPart {p} (sumProd B) : ℝ) ≤
      (supportPart (S.erase p) (sumLcm B) : ℝ) ^ (B.card / 2) :=
  ProductSingle.primaryPart_delta_div_sumProd_le_impl S B hp hS

/-- The same primary-part comparison with the singleton support expanded. -/
theorem primePower_delta_div_sumProd_le (S B : Finset ℕ) {p : ℕ}
    (hp : p ∈ S) (hS : SmoothSums S B) :
    ((p ^ (delta B).factorization p : ℕ) : ℝ) /
        ((p ^ (sumProd B).factorization p : ℕ) : ℝ) ≤
      (supportPart (S.erase p) (sumLcm B) : ℝ) ^ (B.card / 2) :=
  ProductSingle.primePower_delta_div_sumProd_le_impl S B hp hS

/-- The part of the Vandermonde product supported away from the smooth support. -/
theorem outsidePart_delta_le_sumLcm_pow (S B : Finset ℕ) (hS : SmoothSums S B) :
    supportPart ((delta B).primeFactors \ S) (delta B) ≤ sumLcm B ^ (B.card / 2) :=
  ProductSingle.outsidePart_delta_le_sumLcm_pow_impl S B hS

/-- The pair-sum lcm is at most `(2 * height X) ^ |S|` for `B ⊆ X`. -/
theorem sumLcm_le_height_pow (S X B : Finset ℕ) (hX : 0 < height X)
    (hBX : B ⊆ X) (hS : SmoothSums S B) :
    sumLcm B ≤ (2 * height X) ^ S.card :=
  ProductSingle.sumLcm_le_height_pow_impl S X B hX hBX hS

/-- Removing `p` from the support saves one height factor in the lcm bound. -/
theorem supportPart_erase_sumLcm_le_height_pow (S X B : Finset ℕ) {p : ℕ}
    (hp : p ∈ S) (hX : 0 < height X) (hBX : B ⊆ X) :
    supportPart (S.erase p) (sumLcm B) ≤ (2 * height X) ^ (S.card - 1) :=
  ProductSingle.supportPart_erase_sumLcm_le_height_pow_impl S X B hp hX hBX

/-- The primary-part quotient with the ambient height bound substituted. -/
theorem primaryPart_delta_div_sumProd_le_height (S X B : Finset ℕ) {p : ℕ}
    (hp : p ∈ S) (hS : SmoothSums S B) (hX : 0 < height X) (hBX : B ⊆ X) :
    (supportPart {p} (delta B) : ℝ) / (supportPart {p} (sumProd B) : ℝ) ≤
      ((2 * height X : ℕ) : ℝ) ^ ((S.card - 1) * (B.card / 2)) :=
  ProductSingle.primaryPart_delta_div_sumProd_le_height_impl S X B hp hS hX hBX

/-- The complementary part of the Vandermonde product is bounded by height. -/
theorem outsidePart_delta_le_height_pow (S X B : Finset ℕ)
    (hX : 0 < height X) (hBX : B ⊆ X) (hS : SmoothSums S B) :
    supportPart ((delta B).primeFactors \ S) (delta B) ≤
      (2 * height X) ^ (S.card * (B.card / 2)) :=
  ProductSingle.outsidePart_delta_le_height_pow_impl S X B hX hBX hS

end Erdos126Support
