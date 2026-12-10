import Submission.CompressPair
import Submission.EGCost
import Submission.EGOracles

/-!
# From extraction banks to indexed compression banks

The two interfaces use the same finite edge sets. `indexed B` uses positions in
`B`, not distinct bank values: unions forget repetitions, but mass counts them
and edge-disjointness is required even at two positions holding equal banks.
-/

namespace Erdos184.BankTransfer

open Finset

variable {V : Type*}

/-- Change the bank type without changing either finite set. -/
def toLocal (b : EG.Bank V) : Local.Bank V := ⟨b.verts, b.edges⟩

/-- The family of banks indexed by positions in the oracle's list. -/
abbrev indexed (B : List (EG.Bank V)) (i : Fin B.length) : Local.Bank V := toLocal (B.get i)

@[simp] theorem toLocal_verts (b : EG.Bank V) : (toLocal b).verts = b.verts := rfl
@[simp] theorem toLocal_edges (b : EG.Bank V) : (toLocal b).edges = b.edges := rfl

theorem loopless_iff {E : EG.Edges V} : Local.Loopless E ↔ EG.Loopless E := Iff.rfl

theorem supported_iff {E : EG.Edges V} {S : Finset V} : Local.Supported E S ↔ EG.Supported E S := by
  constructor
  · intro h e he x hx
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
    exact (h x y he).1
  · exact fun h x y he ↦ ⟨h _ he _ (Sym2.mem_mk_left x y), h _ he _ (Sym2.mem_mk_right x y)⟩

/-- Counts ordered pairs, also when `X` and `Y` overlap or when `E` has loops. -/
theorem cut_eq_card (E : EG.Edges V) (X Y : Finset V) : Local.cut E X Y = (EG.cut E X Y).card := by
  simp only [Local.cut, Local.neighbors, EG.cut, card_filter, sum_product]

theorem expands_iff {E : EG.Edges V} {S : Finset V} {a : ℕ} : Local.Expands E S a ↔ EG.Strong E S a := by
  simp only [Local.Expands, EG.Strong, cut_eq_card]

theorem biUnion_verts [DecidableEq V] (B : List (EG.Bank V)) :
    (univ.biUnion fun i ↦ (indexed B i).verts) = EG.bankUnion B := by
  ext v
  simp only [mem_biUnion, mem_univ, true_and, EG.mem_bankUnion, List.exists_mem_iff_get, indexed, toLocal_verts]

theorem peakUnion_indexed (B : List (EG.Bank V)) : Local.peakUnion (indexed B) = EG.bankUnion B := by
  classical
  exact biUnion_verts B

theorem biUnion_edges [DecidableEq (Sym2 V)] (B : List (EG.Bank V)) :
    (univ.biUnion fun i ↦ (indexed B i).edges) = EG.bankEdges B := by
  ext e
  simp only [mem_biUnion, mem_univ, true_and, EG.mem_bankEdges, List.exists_mem_iff_get, indexed, toLocal_edges]

theorem sum_card_verts (B : List (EG.Bank V)) : (∑ i, (indexed B i).verts.card) = EG.bankMass B := by
  rw [← List.sum_ofFn, EG.bankMass]
  exact congrArg List.sum (List.ofFn_getElem_eq_map B fun b ↦ b.verts.card)

theorem banksDisjoint_iff {B : List (EG.Bank V)} : EG.BanksDisjoint B ↔
    Pairwise (fun i j ↦ Disjoint (indexed B i).edges (indexed B j).edges) := by
  rw [EG.BanksDisjoint, List.pairwise_iff_get]
  constructor
  · intro h i j hij
    exact (lt_or_gt_of_ne hij).elim (h i j) (fun hji ↦ (h j i hji).symm)
  · exact fun h i j hij ↦ h hij.ne

theorem disjoint_residue_iff {B : List (EG.Bank V)} {R : EG.Edges V} :
    Disjoint (EG.bankEdges B) R ↔ ∀ i, Disjoint (indexed B i).edges R :=
  EG.disjoint_bankEdges_left.trans List.forall_mem_iff_get

theorem indexed_loopless [DecidableEq (Sym2 V)] {B : List (EG.Bank V)} {R : EG.Edges V}
    (hl : EG.Loopless (EG.bankEdges B ∪ R)) (i : Fin B.length) : Local.Loopless (indexed B i).edges :=
  hl.mono ((EG.edges_subset_bankEdges (B.get_mem i)).trans subset_union_left)

theorem indexed_supported_iff {B : List (EG.Bank V)} :
    (∀ i, Local.Supported (indexed B i).edges (indexed B i).verts) ↔
      ∀ b ∈ B, EG.Supported b.edges b.verts := by
  simp only [supported_iff, List.forall_mem_iff_get, indexed, toLocal_edges, toLocal_verts]

theorem indexed_expands_iff {B : List (EG.Bank V)} {a : ℕ} :
    (∀ i, Local.Expands (indexed B i).edges (indexed B i).verts a) ↔
      ∀ b ∈ B, EG.Strong b.edges b.verts a := by
  simp only [expands_iff, List.forall_mem_iff_get, indexed, toLocal_edges, toLocal_verts]

/-- Apply the dense oracle directly to a locally specified edge set. -/
theorem cost_le_of_denseBound {C T₀ T : ℕ} {S : Finset V} {E : EG.Edges V}
    (dense : EG.DenseBound V C T₀) (ht : T₀ ≤ T) (hl : Local.Loopless E) (hs : Local.Supported E S)
    (size : S.card ≤ 2*T^10020) (ex : Local.Expands E S (T^9595)) : EG.cost E ≤ C*S.card :=
  dense T ht S E hl (supported_iff.mp hs) size (expands_iff.mp ex)

/-- Use the `EG.Compresses` input hypotheses needed for the pair-contraction step. -/
noncomputable def compressPairOfEG [Fintype V] [DecidableEq (Sym2 V)]
    {S : Finset V} {B : List (EG.Bank V)} {R : EG.Edges V} {T : ℕ}
    (ht : 1024 ≤ T) (hl : EG.Loopless (EG.bankEdges B ∪ R)) (hs : EG.Supported R S)
    (dom : ∀ b ∈ B, b.verts ⊆ S) (sizes : ∀ b ∈ B, T^9990 ≤ b.verts.card ∧ b.verts.card ≤ T^10020)
    (mass : EG.bankMass B ≤ 8*(EG.bankUnion B).card) (weak : R.card ≤ S.card*T^4)
    (peak : S.card < (EG.bankUnion B).card*T) :
    Local.PairCompression R S (indexed B) (T^8) (T^9900) (T^128) :=
  Local.compressPairOracle ht (hl.mono subset_union_right) (supported_iff.mpr hs)
    (fun i ↦ dom _ (B.get_mem i)) (fun i ↦ sizes _ (B.get_mem i))
    (by rwa [sum_card_verts, peakUnion_indexed]) weak (by rwa [peakUnion_indexed])

/-- The non-cost output fields of `EG.Compresses` for the concrete representatives. -/
theorem quotient_spec [Fintype V] {S : Finset V} {B : List (EG.Bank V)} {R : EG.Edges V} {D H K : ℕ}
    (p : Local.PairCompression R S (indexed B) D H K) (hs : EG.Supported R S) :
    p.newVerts.card ≤ S.card ∧ S.card ≤ 2*p.newVerts.card ∧
      (EG.bankUnion B).card ≤ 4*(S.card - p.newVerts.card) ∧
      EG.Supported p.newEdges p.newVerts ∧ EG.Loopless p.newEdges ∧ p.newEdges.card ≤ R.card := by
  obtain ⟨_, hu, hl, shrink⟩ := p.quotient_bounds
  obtain ⟨he, hn, _, hc⟩ := p.quotient_edges (supported_iff.mpr hs)
  exact ⟨hu, hl, by simpa only [peakUnion_indexed] using shrink, supported_iff.mp he, hn, hc⟩

/-- Cost is subadditive along a finite family of pairwise edge-disjoint parts. -/
theorem cost_biUnion_le_sum [DecidableEq (Sym2 V)] {I : Type*} (s : Finset I) {F : I → EG.Edges V}
    (hd : Pairwise fun i j ↦ Disjoint (F i) (F j)) : EG.cost (s.biUnion F) ≤ ∑ i ∈ s, EG.cost (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have disj : Disjoint (F i) (s.biUnion F) := (disjoint_biUnion_right ..).mpr fun j hj ↦
      hd (fun heq ↦ hi (heq ▸ hj))
    rw [biUnion_insert, sum_insert hi]
    exact (EG.cost_union_le disj).trans (Nat.add_le_add_left ih _)

/-- Charge used edges `J i` with the uncontracted residue and the rest of each
augmented bank separately. In particular, `J := fun _ ↦ ∅` charges whole banks. -/
theorem cost_augmented_sdiff_le [Fintype V] [DecidableEq (Sym2 V)]
    {S : Finset V} {B : List (EG.Bank V)} {R : EG.Edges V} {D H K : ℕ}
    (p : Local.PairCompression R S (indexed B) D H K) (hB : EG.BanksDisjoint B) (hR : Disjoint (EG.bankEdges B) R)
    (J : Fin B.length → EG.Edges V) (sub : ∀ i, J i ⊆ (p.augmented i).edges) :
    EG.cost (EG.bankEdges B ∪ R) ≤ EG.cost (p.stars.R2 ∪ univ.biUnion J) +
      ∑ i, EG.cost ((p.augmented i).edges \ J i) := by
  classical
  let A := fun i ↦ (p.augmented i).edges
  let F := fun i ↦ A i \ J i
  have hd := p.augmented_disjoint (banksDisjoint_iff.mp hB) (disjoint_residue_iff.mp hR)
  have hr := p.residue_disjoint (disjoint_residue_iff.mp hR)
  have cover (i) : F i ∪ J i = A i := sdiff_union_of_subset (sub i)
  have part : (p.stars.R2 ∪ univ.biUnion J) ∪ univ.biUnion F = EG.bankEdges B ∪ R := calc
    _ = (univ.biUnion fun i ↦ F i ∪ J i) ∪ p.stars.R2 := by rw [biUnion_union]; ac_rfl
    _ = (univ.biUnion A) ∪ p.stars.R2 := by simp only [cover]
    _ = _ := by
      rw [← biUnion_edges B]
      simpa only [Finset.ext_iff, mem_union, mem_biUnion, A] using p.augmented_partition
  have disj : Disjoint (p.stars.R2 ∪ univ.biUnion J) (univ.biUnion F) := by
    apply (disjoint_biUnion_right ..).mpr
    intro i _
    apply disjoint_union_left.mpr
    refine ⟨(hr i).symm.mono_right sdiff_subset, (disjoint_biUnion_left ..).mpr fun j _ ↦ ?_⟩
    by_cases h : j = i
    · subst j; exact disjoint_sdiff
    · exact (hd h).mono (sub j) sdiff_subset
  rw [← part]
  exact (EG.cost_union_le disj).trans (Nat.add_le_add_left
    (cost_biUnion_le_sum (F := F) univ (fun {_ _} h ↦ (hd h).mono sdiff_subset sdiff_subset)) _)

end Erdos184.BankTransfer
