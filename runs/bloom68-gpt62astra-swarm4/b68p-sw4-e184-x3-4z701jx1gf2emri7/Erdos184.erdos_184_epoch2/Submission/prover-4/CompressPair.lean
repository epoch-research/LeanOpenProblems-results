import Submission.CompressDefs
import Submission.CompressPairStars
import Submission.CompressPairGreedy

/-!
# §5: absorption and simple pair contraction

`compressPair` is the concrete integer-scale construction (degree cutoff `T^2`).
`compressPairOracle` is the variant with weak budget `n*T^4`, overlap `8u`, and cutoff `T^8`.
The original bank edges are never changed: `augmented i` only adjoins absorbed weak edges.
The result records `f : V → V` on the original type, not a quotient with unlabeled edges.
-/

namespace Erdos184.Local
open Finset
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I]

noncomputable abbrev peakUnion (b : I → Bank V) := univ.biUnion (fun i => (b i).verts)

/-- Complete contraction certificate. `B` bounds even the centers already in the old core. -/
structure PairCompression (R : Edges V) (U : Finset V) (b : I → Bank V) (D H B : ℕ) where
  owners : OwnerData R (fun i => (b i).verts) D
  stars : StarData R U (fun i => (b i).verts) owners.W D H
  f : V → V
  safe : PairInvariant stars.R2 U owners.W f
  few_single : ∀ i, ((owners.W i).filter (PairSingle f)).card ≤ 1 + D*(2*H)
  retained : 3*(peakUnion b).card ≤ 4*(univ.biUnion owners.W).card
  shrink : (peakUnion b).card ≤ 4*(U.card - (U.image f).card)
  center_count : ∀ i, (stars.centers i).card ≤ B

/-- Scale-independent version. The three numerical inputs bound lost high-degree owners,
unpaired owners, and new star centers, respectively. -/
noncomputable def compressPairOfBounds {R : Edges V} {U : Finset V} {b : I → Bank V} {D H B : ℕ}
    (hl : Loopless R) (hs : Supported R U) (dom : ∀ i, (b i).verts ⊆ U) (hd : 0 < D) (hdh : D < H)
    (heavy : 8*R.card ≤ (peakUnion b).card*D)
    (scatter : 4*(Fintype.card I*(1+D*(2*H))) ≤ (peakUnion b).card)
    (center : ∀ i, D*(b i).verts.card ≤ H*B) : PairCompression R U b D H B := by
  classical
  let o := chooseOwners R (fun i => (b i).verts) D hl
  let a := absorbStars (H := H) o hs hdh
  have dom' (i : I) : o.W i ⊆ U := (o.sub i).trans (dom i)
  have g := greedy_pair (fun x hx => hl x (a.sub hx)) dom' a.degree (fun i z => (a.thin i z).le) a.no_internal
  let f := g.choose
  have P : PairInvariant a.R2 U o.W f := g.choose_spec.1
  have lost : 4*((peakUnion b).card - (univ.biUnion o.W).card) ≤ (peakUnion b).card := by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ = 4*(((peakUnion b).card - (univ.biUnion o.W).card)*D) := Nat.mul_assoc ..
      _ ≤ 4*(2*R.card) := Nat.mul_le_mul_left _ o.lost
      _ ≤ _ := by omega
  have retained : 3*(peakUnion b).card ≤ 4*(univ.biUnion o.W).card := by omega
  refine ⟨o, a, f, P, g.choose_spec.2, retained, ?_, ?_⟩
  · have cnt := P.count dom' g.choose_spec.2
    omega
  · intro i
    exact Nat.le_of_mul_le_mul_left ((a.centers_bound i).trans
      ((Nat.mul_le_mul_left D (card_le_card (o.sub i))).trans (center i))) (by omega)

set_option exponentiation.threshold 10030

omit [Fintype V] in
private theorem pair_scatter {b : I → Bank V} {T p : ℕ} (ht : 1024 ≤ T) (hp : p ≤ 8)
    (mass : ∑ i, (b i).verts.card ≤ 8*(peakUnion b).card)
    (lo : ∀ i, T^9990 ≤ (b i).verts.card) :
    4*(Fintype.card I*(1+T^p*(2*T^9900))) ≤ (peakUnion b).card := by
  have pos : 0 < T := by omega
  have q : 0 < T^(p+9900) := Nat.pow_pos pos
  have eq : T^p*(2*T^9900) = 2*T^(p+9900) := by rw [pow_add]; ac_rfl
  have unit : 32*(1+T^p*(2*T^9900)) ≤ T^9990 := calc
    _ ≤ 96*T^(p+9900) := by rw [eq]; omega
    _ ≤ T*T^(p+9900) := Nat.mul_le_mul_right _ (by omega)
    _ = T^(p+9900+1) := (pow_succ' T _).symm
    _ ≤ _ := Nat.pow_le_pow_right (i := p+9900+1) (j := 9990) pos (by omega)
  have low : Fintype.card I * T^9990 ≤ ∑ i, (b i).verts.card := by
    simpa using (card_nsmul_le_sum univ (fun i => (b i).verts.card) (T^9990) fun i _ => lo i)
  have num : 32*(Fintype.card I*(1+T^p*(2*T^9900))) ≤ 8*(peakUnion b).card := calc
    _ = Fintype.card I*(32*(1+T^p*(2*T^9900))) := by ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_left _ unit).trans (low.trans mass)
  omega

private theorem pair_center {s T p : ℕ} (hs : s ≤ T^10020) : T^p*s ≤ T^9900*T^(120+p) := calc
  _ ≤ T^p*T^10020 := Nat.mul_le_mul_left _ hs
  _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega

/-- The requested scale: at least three quarters of `u` remain owned, at most `T^122`
centers per bank, and at least `u/4` in vertex savings (expressed without division). -/
noncomputable def compressPair {R : Edges V} {U : Finset V} {b : I → Bank V} {T : ℕ}
    (ht : 1024 ≤ T) (hl : Loopless R) (hs : Supported R U) (dom : ∀ i, (b i).verts ⊆ U)
    (sizes : ∀ i, T^9990 ≤ (b i).verts.card ∧ (b i).verts.card ≤ T^10020)
    (mass : ∑ i, (b i).verts.card ≤ 4*(peakUnion b).card)
    (weak : R.card ≤ U.card*T) (peak : 16*U.card ≤ T*(peakUnion b).card) :
    PairCompression R U b (T^2) (T^9900) (T^122) := by
  have pos : 0 < T := by omega
  apply compressPairOfBounds hl hs dom (Nat.pow_pos pos) (Nat.pow_lt_pow_right (by omega) (by decide))
  · calc
      _ ≤ (8*U.card)*T := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 8 weak
      _ ≤ (T*(peakUnion b).card)*T := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [pow_two]; ac_rfl
  · exact pair_scatter (T := T) (p := 2) (b := b) ht (by decide) (by omega) (fun i => (sizes i).1)
  · exact fun i => pair_center (p := 2) (sizes i).2

/-- Pinned extraction-oracle parameters: mass up to `8u`, weak budget `n*T^4`, and
`n < u*T` suffice with owner degree `T^8`. In this variant the center bound is `T^128`. -/
noncomputable def compressPairOracle {R : Edges V} {U : Finset V} {b : I → Bank V} {T : ℕ}
    (ht : 1024 ≤ T) (hl : Loopless R) (hs : Supported R U) (dom : ∀ i, (b i).verts ⊆ U)
    (sizes : ∀ i, T^9990 ≤ (b i).verts.card ∧ (b i).verts.card ≤ T^10020)
    (mass : ∑ i, (b i).verts.card ≤ 8*(peakUnion b).card)
    (weak : R.card ≤ U.card*T^4) (peak : U.card < (peakUnion b).card*T) :
    PairCompression R U b (T^8) (T^9900) (T^128) := by
  have pos : 0 < T := by omega
  apply compressPairOfBounds hl hs dom (Nat.pow_pos pos) (Nat.pow_lt_pow_right (by omega) (by decide))
  · have scale : 8*T^5 ≤ T^8 := calc
      _ ≤ T*T^5 := Nat.mul_le_mul_right _ (by omega)
      _ = T^6 := (pow_succ' T 5).symm
      _ ≤ _ := Nat.pow_le_pow_right pos (by decide)
    calc
      _ ≤ 8*(U.card*T^4) := Nat.mul_le_mul_left 8 weak
      _ ≤ 8*(((peakUnion b).card*T)*T^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ peak.le)
      _ = (peakUnion b).card*(8*T^5) := by rw [pow_succ T 4]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ scale
  · exact pair_scatter (T := T) (p := 8) (b := b) ht (by decide) mass (fun i => (sizes i).1)
  · exact fun i => pair_center (p := 8) (sizes i).2

namespace PairCompression
variable {R : Edges V} {U : Finset V} {b : I → Bank V} {D H B : ℕ}
variable (p : PairCompression R U b D H B)

noncomputable def augmented (i : I) : Bank V :=
  ⟨(b i).verts ∪ p.stars.centers i, (b i).edges ∪ p.stars.added i⟩

noncomputable abbrev newVerts : Finset V := U.image p.f
noncomputable abbrev newEdges : Edges V := p.stars.R2.image (Sym2.map p.f)

theorem quotient_bounds : p.newVerts ⊆ U ∧ p.newVerts.card ≤ U.card ∧
    U.card ≤ 2*p.newVerts.card ∧ (peakUnion b).card ≤ 4*(U.card - p.newVerts.card) :=
  ⟨image_subset_iff.mpr p.safe.maps, card_image_le, p.safe.half, p.shrink⟩

theorem quotient_edges (hs : Supported R U) : Supported p.newEdges p.newVerts ∧ Loopless p.newEdges ∧
    p.newEdges.card = p.stars.R2.card ∧ p.newEdges.card ≤ R.card := by
  have h := card_image_of_injOn p.safe.edge_inj
  exact ⟨pair_supported_image _ (fun x y he => hs x y (p.stars.sub he)),
    p.safe.image_loopless, h, h.le.trans (card_le_card p.stars.sub)⟩

theorem unique_owner {x y : V} (eq : p.f x = p.f y) (ne : x ≠ y) :
    ∃! i, x ∈ p.owners.W i ∧ y ∈ p.owners.W i := p.safe.unique_owner p.owners.disj eq ne

theorem augmented_dom (dom : ∀ i, (b i).verts ⊆ U) (i : I) : (p.augmented i).verts ⊆ U :=
  union_subset (dom i) (p.stars.centers_sub i)

theorem augmented_supported (supp : ∀ i, Supported (b i).edges (b i).verts) (i : I) :
    Supported (p.augmented i).edges (p.augmented i).verts := by
  intro x y he
  rcases mem_union.mp he with h | h
  · exact ⟨mem_union_left _ (supp i x y h).1, mem_union_left _ (supp i x y h).2⟩
  · exact p.stars.added_supported i x y h

theorem added_sub (i : I) : p.stars.added i ⊆ R := fun e he => ((p.stars.added_iff i e).mp he).1

theorem augmented_loopless (hl : Loopless R) (hb : ∀ i, Loopless (b i).edges) (i : I) :
    Loopless (p.augmented i).edges := fun x he =>
  (mem_union.mp he).elim (hb i x) (fun h => hl x (p.added_sub i h))

theorem extra_count (i : I) : ((p.augmented i).verts \ (b i).verts).card ≤ B := by
  change (((b i).verts ∪ p.stars.centers i) \ (b i).verts).card ≤ B
  rw [union_sdiff_left]
  exact (card_le_card sdiff_subset).trans (p.center_count i)

theorem extra_star (i : I) {z : V} (hz : z ∈ (p.augmented i).verts \ (b i).verts) :
    H ≤ (neighbors (p.stars.added i) (b i).verts z).card := by
  have ⟨h,h'⟩ := mem_sdiff.mp hz
  have hc := (mem_union.mp h).resolve_left h'
  exact (p.stars.star_degree i z hc).trans (card_le_card (pair_neighbors_mono Subset.rfl (p.owners.sub i) z))

theorem augmented_disjoint (cores : Pairwise fun i j => Disjoint (b i).edges (b j).edges)
    (weak : ∀ i, Disjoint (b i).edges R) : Pairwise (fun i j => Disjoint (p.augmented i).edges (p.augmented j).edges) := by
  intro i j ne
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨cores ne,(weak i).mono_right (p.added_sub j)⟩,
    disjoint_union_right.mpr ⟨((weak j).mono_right (p.added_sub i)).symm,p.stars.added_disj ne⟩⟩

theorem residue_disjoint (weak : ∀ i, Disjoint (b i).edges R) (i : I) :
    Disjoint (p.augmented i).edges p.stars.R2 :=
  disjoint_union_left.mpr ⟨(weak i).mono_right p.stars.sub,
    p.stars.residue_disj.symm.mono_left (subset_biUnion_of_mem _ (mem_univ i))⟩

theorem augmented_partition : (univ.biUnion fun i => (p.augmented i).edges) ∪ p.stars.R2 =
    (univ.biUnion fun i => (b i).edges) ∪ R := by
  simp only [augmented, biUnion_union, Finset.union_assoc]
  rw [Finset.union_comm (univ.biUnion p.stars.added), p.stars.partition]

end PairCompression
end Erdos184.Local
