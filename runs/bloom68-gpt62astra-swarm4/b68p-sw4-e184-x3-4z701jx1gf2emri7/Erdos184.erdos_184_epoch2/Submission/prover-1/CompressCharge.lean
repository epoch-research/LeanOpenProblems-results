import Submission.CompressIndexed
import Submission.CompressChargePack

/-! Packing the old graph after a routed batch. Edges passed through the
scheduler are charged once, independently of the packings of the banks that
remain after routing. All edge ledgers retain multiplicities. -/

namespace Erdos184.Local
open Finset

namespace RoutedBatch
variable {V I : Type*} [Fintype I] {b : I → Bank V} {nc m L ℓ D : ℕ}

/-- No virtual arc remains after scheduling real input tokens. -/
theorem out_real {real : List (Arc V I)} (batch : RoutedBatch b real nc m L ℓ D)
    (hr : ∀ a ∈ real, a.mark = none) : ∀ a ∈ batch.out.flatten, a.mark = none :=
  fun a ha => (List.mem_append.mp (batch.perm.mem_iff.mp ha)).elim (batch.used_real a) (hr a)

variable [DecidableEq V] {E : Edges V} {U : Finset V} {W : I → Finset V} {f : V → V}
variable {q0 : Packing (E.image (Sym2.map f))} (q : PulledPacking E U W f q0)

/-- The output circuits and the pulled singletons give an exact multiset
partition of the residual weak edges together with all routed edges. -/
theorem passed_partition (batch : RoutedBatch b q.real nc m L ℓ D)
    (cores : Pairwise fun i j => Disjoint (b i).edges (b j).edges)
    (away : ∀ i, Disjoint (b i).edges E) :
    ((realTokens batch.out.flatten).map Arc.edge : Multiset _) + q.singles.val =
      (E ∪ univ.biUnion batch.J).val := by
  have disj : Pairwise fun i j => Disjoint (batch.J i) (batch.J j) :=
    fun i j hij => (cores hij).mono (batch.sub i) (batch.sub j)
  have sep : Disjoint E (univ.biUnion batch.J) := (disjoint_biUnion_right ..).mpr
    fun i _ => ((away i).mono_left (batch.sub i)).symm
  have real := batch.out_real (fun _ ha => q.real_mark ha)
  have unmark : realTokens batch.out.flatten = batch.out.flatten :=
    List.filter_eq_self.mpr fun a ha => by simp [real a ha]
  have perm : (batch.out.flatten.map Arc.edge : Multiset (Sym2 V)) =
      (batch.used.map Arc.edge : Multiset (Sym2 V)) + (q.real.map Arc.edge : Multiset (Sym2 V)) := by
    rw [Multiset.coe_add, ← List.map_append]
    exact Multiset.coe_eq_coe.mpr (batch.perm.map Arc.edge)
  rw [unmark, perm, add_assoc, q.eq_edges, batch.exact_used,
    Charge.val_union sep, Charge.val_biUnion _ _ disj, add_comm]

/-- Packing the passed edges costs only the compressed packing and the route overhead. -/
theorem passedPacking {T : ℕ}
    (batch : RoutedBatch b q.real q.circuits.length E.card (T^9800) (T^35) (T^8))
    (ht : 1024 ≤ T) (weak : E.card ≤ U.card*T^4) (loop : Loopless E)
    (coreLoop : ∀ i, Loopless (b i).edges)
    (cores : Pairwise fun i j => Disjoint (b i).edges (b j).edges)
    (away : ∀ i, Disjoint (b i).edges E) :
    ∃ z : Packing (E ∪ univ.biUnion batch.J), z.size ≤ q0.size + U.card/T := by
  have hl : Loopless (E ∪ univ.biUnion batch.J) := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact loop v h
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      exact coreLoop i v (batch.sub i hi)
  refine ⟨packingOfCircuits batch.out q.singles hl batch.circuits
    (batch.out_real fun _ h => q.real_mark h) (batch.passed_partition q cores away), ?_⟩
  change (batch.out.map (List.map Arc.src)).length + q.singles.card ≤ _
  rw [List.length_map, q.count_singles]
  have count := batch.count
  have cycles := q.count_circuits
  have overhead := route_overhead_le ht weak
  unfold Packing.size
  omega

end RoutedBatch

variable {V I : Type*} [Fintype V] [Fintype I] {C T₀ T : ℕ}
variable {b : I → Bank V} {U : Finset V} {R : Edges V}

set_option exponentiation.threshold 10020 in
open Classical in
/-- Pack a single enlarged bank after deleting its actual routed edges. New
vertices are paid for by at most one more copy of the original vertex count. -/
theorem PairCompression.routedBankPacking (p : PairCompression R U b (T^8) (T^9900) (T^128))
    (hD : DenseLocal V C T₀) (h₀ : T₀ ≤ T) (ht : 1024 ≤ T)
    (supp : ∀ i, Supported (b i).edges (b i).verts) (coreLoop : ∀ i, Loopless (b i).edges)
    (loop : Loopless R) (i : I) {J : Edges V}
    (exp : Expands (b i).edges (b i).verts (T^9990)) (size : (b i).verts.card ≤ T^10020)
    (away : Disjoint (b i).edges R) (sub : J ⊆ (b i).edges)
    (degree : ∀ v ∈ (b i).verts, (neighbors J (b i).verts v).card ≤ T^9800+2+T^8) :
    ∃ z : Packing ((p.augmented i).edges \ J), z.size ≤ C*2*(b i).verts.card := by
  classical
  have extra := (p.extra_count i).trans
    (Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 128 ≤ 130))
  obtain ⟨mass, cap, _, expand⟩ := routeEnlargedStars (B := b i) ht (le_refl (T^8)) size exp
    degree (show (b i).verts ⊆ (p.augmented i).verts from subset_union_left) extra
    (away.mono sub (p.added_sub i)) (fun _ hz => p.extra_star i hz)
  obtain ⟨z, cost⟩ := hD T h₀ (p.augmented i).verts ((p.augmented i).edges \ J)
    (fun v hv => p.augmented_loopless loop coreLoop i v (mem_sdiff.mp hv).1)
    (fun x y he => p.augmented_supported supp i x y (mem_sdiff.mp he).1) cap expand
  exact ⟨z, cost.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left C mass)⟩

open Classical in
/-- Charge a given routed batch back to the old graph. The passed edges use at
most `q0.size + U.card/T` pieces, and the disjoint bank remainders use at most
`C * 2` times the old bank mass, hence at most `16 * C` times the peak size. -/
theorem routedPackingCharge (hD : DenseLocal V C T₀) (h₀ : T₀ ≤ T) (ht : 1024 ≤ T)
    (supp : ∀ i, Supported (b i).edges (b i).verts) (coreLoop : ∀ i, Loopless (b i).edges)
    (loop : Loopless R) (exp : ∀ i, Expands (b i).edges (b i).verts (T^9990))
    (size : ∀ i, (b i).verts.card ≤ T^10020)
    (cores : Pairwise fun i j => Disjoint (b i).edges (b j).edges)
    (away : ∀ i, Disjoint (b i).edges R) (mass : ∑ i, (b i).verts.card ≤ 8*(peakUnion b).card)
    (weak : R.card ≤ U.card*T^4) (p : PairCompression R U b (T^8) (T^9900) (T^128))
    (q0 : Packing p.newEdges) (q : PulledPacking p.stars.R2 U p.owners.W p.f q0)
    (batch : RoutedBatch b q.real q.circuits.length p.stars.R2.card (T^9800) (T^35) (T^8)) :
    ∃ z : Packing ((univ.biUnion (fun i => (b i).edges)) ∪ R),
      z.size ≤ q0.size + (16*C)*(peakUnion b).card + U.card/T := by
  classical
  obtain ⟨passed, hp⟩ := batch.passedPacking q ht ((card_le_card p.stars.sub).trans weak)
    (fun v hv => loop v (p.stars.sub hv)) coreLoop cores (fun i => (away i).mono_right p.stars.sub)
  choose bank hb using fun i => p.routedBankPacking hD h₀ ht supp coreLoop loop i
    (exp i) (size i) (away i) (batch.sub i) (batch.degree i)
  have bankCost : ∑ i, (bank i).size ≤ (16*C)*(peakUnion b).card := calc
    _ ≤ ∑ i, C*2*(b i).verts.card := sum_le_sum fun i _ => hb i
    _ = (C*2) * ∑ i, (b i).verts.card := (mul_sum ..).symm
    _ ≤ (C*2) * (8*(peakUnion b).card) := Nat.mul_le_mul_left _ mass
    _ = _ := by ring
  have sub (i : I) : batch.J i ⊆ (p.augmented i).edges := (batch.sub i).trans subset_union_left
  obtain ⟨z, hz⟩ := Packing.glueRouted sub (p.augmented_disjoint cores away)
    (p.residue_disjoint away) passed bank
  rw [← p.augmented_partition]
  exact ⟨z, by omega⟩

end Erdos184.Local
