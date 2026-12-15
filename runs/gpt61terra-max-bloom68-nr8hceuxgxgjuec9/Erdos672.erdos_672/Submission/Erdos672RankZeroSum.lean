import Submission.Erdos672ZeroSum
import Mathlib

/-!
# Rank-sensitive zero sums for a putative Erdős 672 witness

This strengthens the prime-count bound in `Erdos672ZeroSum`: the indices of a
hypothetical perfect-prime-power AP product partition into power subproducts
whose lengths are bounded by one plus `(p-1)` times the actual matrix rank.
The blocks are arbitrary finite sets, not asserted to be arithmetic progressions.
No admission from the specification is used.
-/

set_option maxHeartbeats 0
open scoped BigOperators
open Finset
namespace Erdos672RankZeroSum

/-- The rank of the vector values on the chosen finite set. -/
noncomputable def valueRank {ι τ : Type*} [Fintype τ]
    (p : ℕ) [Fact p.Prime] (s : Finset ι) (v : ι → τ → ZMod p) : ℕ :=
  Module.finrank (ZMod p) (Submodule.span (ZMod p) (v '' (s : Set ι)))

/-- Chevalley--Warning after compressing the vector values to a basis of
    their actual span. -/
theorem partition_vector_zero_sums_rank {ι τ : Type*} [DecidableEq ι] [Fintype τ]
    (p : ℕ) [Fact p.Prime] (v : ι → τ → ZMod p) (s : Finset ι)
    (hsum : ∀ j : τ, ∑ i ∈ s, v i j = 0) :
    ∃ blocks : Finset (Finset ι),
      blocks.biUnion id = s ∧
      (blocks : Set (Finset ι)).PairwiseDisjoint id ∧
      ∀ t ∈ blocks, t.Nonempty ∧ t.card ≤ valueRank p s v * (p-1)+1 ∧
        ∀ j : τ, ∑ i ∈ t, v i j = 0 := by
  classical
  let V := Submodule.span (ZMod p) (v '' (s : Set ι))
  let b := Module.finBasis (ZMod p) V
  let lift (i : ι) : V := if hi : i ∈ s then
    ⟨v i, Submodule.subset_span ⟨i, hi, rfl⟩⟩ else 0
  let w : ι → Fin (Module.finrank (ZMod p) V) → ZMod p :=
    fun i j => b.repr (lift i) j
  have hlift (i : ι) (hi : i ∈ s) : ((lift i : V) : τ → ZMod p) = v i := by
    simp [lift, hi]
  have hsumV : ∑ i ∈ s, lift i = 0 := by
    apply Subtype.ext
    ext j
    change ((∑ i ∈ s, lift i : V) : τ → ZMod p) j = (0 : τ → ZMod p) j
    rw [Submodule.coe_sum, Finset.sum_apply, Pi.zero_apply]
    calc
      (∑ i ∈ s, ((lift i : V) : τ → ZMod p) j) = ∑ i ∈ s, v i j := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hlift i hi]
      _ = 0 := hsum j
  have hsumw : ∀ j, ∑ i ∈ s, w i j = 0 := by
    intro j
    have hh := congrArg (fun z : Fin (Module.finrank (ZMod p) V) →₀ ZMod p => z j)
      (congrArg b.repr hsumV)
    simpa [w, map_sum] using hh
  obtain ⟨blocks,hunion,hpair,hblocks⟩ :=
    Erdos672ZeroSum.partition_vector_zero_sums p w s hsumw
  refine ⟨blocks,hunion,hpair,?_⟩
  intro t ht
  obtain ⟨htne,htcard,htsum⟩ := hblocks t ht
  have hts : t ⊆ s := by
    calc
      t ⊆ blocks.biUnion id := Finset.subset_biUnion_of_mem id ht
      _ = s := hunion
  have htV : ∑ i ∈ t, lift i = 0 := by
    apply b.repr.injective
    ext j
    simpa [w, map_sum] using htsum j
  refine ⟨htne,by simpa [valueRank, V] using htcard,?_⟩
  intro j
  have hh := congrArg (fun z : V => (z : τ → ZMod p) j) htV
  change ((∑ i ∈ t, lift i : V) : τ → ZMod p) j = (0 : τ → ZMod p) j at hh
  rw [Submodule.coe_sum, Finset.sum_apply, Pi.zero_apply] at hh
  calc
    (∑ i ∈ t, v i j) = ∑ i ∈ t, ((lift i : V) : τ → ZMod p) j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hlift i (hts hi)]
    _ = 0 := hh

/-- Rank of the matrix of small-prime valuation classes, computed as the
span of its columns. -/
noncomputable def apValueRank (k n d p : ℕ) [Fact p.Prime] : ℕ :=
  valueRank p (Finset.range k) (fun i (r : Nat.primesBelow k) =>
    (padicValNat r.val (n+i*d) : ZMod p))

/-- The rank never exceeds the number of available small-prime rows. -/
theorem apValueRank_le (k n d p : ℕ) [Fact p.Prime] :
    apValueRank k n d p ≤ (Nat.primesBelow k).card := by
  classical
  unfold apValueRank valueRank
  have h := Submodule.finrank_le
    (Submodule.span (ZMod p) ((fun i (r : Nat.primesBelow k) =>
      (padicValNat r.val (n+i*d) : ZMod p)) '' (Finset.range k : Set ℕ)))
  simpa [Module.finrank_fintype_fun_eq_card] using h

/-- Every hypothetical primitive prime-power AP product admits a partition
into power blocks bounded by the actual valuation-matrix rank. -/
theorem hypothetical_power_partition_rank {k n d p q : ℕ} [Fact p.Prime]
    (hn : 0 < n) (hk : 0 < k) (hcop : n.Coprime d)
    (hprod : (∏ i ∈ Finset.range k, (n+i*d)) = q^p) :
    ∃ blocks : Finset (Finset ℕ),
      blocks.biUnion id = Finset.range k ∧
      (blocks : Set (Finset ℕ)).PairwiseDisjoint id ∧
      k ≤ blocks.card * (apValueRank k n d p * (p-1)+1) ∧
      ∀ s ∈ blocks, s.Nonempty ∧
        s.card ≤ apValueRank k n d p * (p-1)+1 ∧
        ∃ r, (∏ i ∈ s, (n+i*d))=r^p := by
  classical
  let v : ℕ → Nat.primesBelow k → ZMod p :=
    fun i r => (padicValNat r.val (n+i*d) : ZMod p)
  have hsum : ∀ j : Nat.primesBelow k, ∑ i ∈ Finset.range k, v i j = 0 := by
    intro j
    have hj : j.val.Prime := (Nat.mem_primesBelow.mp j.property).2
    simpa [v, Erdos672PrimeRows.valuationRow] using
      Erdos672PrimeRows.sum_valuationRow_eq_zero_of_power hn hj hprod
  obtain ⟨blocks,hunion,hpair,hblocks⟩ :=
    partition_vector_zero_sums_rank p v (Finset.range k) hsum
  refine ⟨blocks,hunion,hpair,?_,?_⟩
  · have hc := Finset.card_biUnion_le_card_mul blocks id
      (apValueRank k n d p * (p-1)+1) (by
        intro s hs
        simpa [apValueRank, v] using (hblocks s hs).2.1)
    simpa [hunion] using hc
  · intro s hs
    obtain ⟨hsne,hscard,hssum⟩ := hblocks s hs
    have hsub : s ⊆ Finset.range k := by
      calc
        s ⊆ blocks.biUnion id := Finset.subset_biUnion_of_mem id hs
        _ = Finset.range k := hunion
    have hsmall : ∀ r ∈ Nat.primesBelow k,
        ∑ i ∈ s, (padicValNat r (n+i*d) : ZMod p) = 0 := by
      intro r hr
      simpa [v] using hssum ⟨r,hr⟩
    refine ⟨hsne,by simpa [apValueRank, v] using hscard,?_⟩
    exact Erdos672ZeroSum.subproduct_power_of_small_row_sums hn hk hcop hprod s hsub hsmall

#print axioms partition_vector_zero_sums_rank
#print axioms apValueRank_le
#print axioms hypothetical_power_partition_rank
end Erdos672RankZeroSum
