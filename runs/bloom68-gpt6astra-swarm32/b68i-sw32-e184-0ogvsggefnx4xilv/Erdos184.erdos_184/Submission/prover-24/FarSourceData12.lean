import Submission.FarStarRemainder12
import Submission.FarFresh18

/-!
# Actual far-star sources in the graph-facing insertion format

The source indices, centers, and paired heads are constructed from the actual
remainder graph. Only the genuine independent bank/prior hypotheses are supplied
by the caller. All original-edge, chronological-label, and head-use certificates
are inherited from the exact whole-star pairing, not assumed anew.
-/

noncomputable section

namespace FarSourceData12

open SimpleGraph FinitePairing12 FarStarPairing FarStarPairingGraph
open FarInsertion18
open OwnedBankScales (D R t)

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G B : SimpleGraph V) (ρ : V → ℕ)

local notation "N₀" => FarStarRemainder12.N G B ρ
local notation "P₀" => FarStarRemainder12.P G B ρ
local notation "F₀" => FarStarRemainder12.F G B ρ

/-- The fixed source index type, including one index for every whole-star pair. -/
abbrev Id := Token N₀

/-- Actual lower center of a source. -/
def center (i : Id G B ρ) : V := i.1

/-- First paired higher head, in its own original pool's rank. -/
def left (i : Id G B ρ) : V := (P₀ i.1).ends i.2 0

/-- Second paired higher head; its rank need not equal that of the first. -/
def right (i : Id G B ρ) : V := (P₀ i.1).ends i.2 1

omit [DecidableEq V] in
lemma left_mem (i : Id G B ρ) : left G B ρ i ∈ N₀ (center G B ρ i) :=
  (P₀ i.1).ends_mem i.2 0

omit [DecidableEq V] in
lemma right_mem (i : Id G B ρ) : right G B ρ i ∈ N₀ (center G B ρ i) :=
  (P₀ i.1).ends_mem i.2 1

omit [DecidableEq V] in
lemma left_ne_right (i : Id G B ρ) : left G B ρ i ≠ right G B ρ i :=
  (P₀ i.1).ends_ne i.2

omit [DecidableEq V] in
lemma left_far (i : Id G B ρ) : ρ (center G B ρ i) + 6 ≤ ρ (left G B ρ i) :=
  FarStarRemainder12.far_of_mem_N G B ρ _ _ (left_mem G B ρ i)

omit [DecidableEq V] in
lemma right_far (i : Id G B ρ) : ρ (center G B ρ i) + 6 ≤ ρ (right G B ρ i) :=
  FarStarRemainder12.far_of_mem_N G B ρ _ _ (right_mem G B ρ i)

lemma middle_pair_eq (i : Id G B ρ) :
    ({s(left G B ρ i, center G B ρ i), s(center G B ρ i, right G B ρ i)} :
      Finset (Sym2 V)) = pairEdges N₀ P₀ i := by
  unfold pairEdges heads Pairing.pair2 Pairing.left Pairing.right
  simp only [Finset.image_insert, Finset.image_singleton]
  change {s(left G B ρ i, center G B ρ i), s(center G B ρ i, right G B ρ i)} =
    {s(center G B ρ i, left G B ρ i), s(center G B ρ i, right G B ρ i)}
  rw [Sym2.eq_swap (a := left G B ρ i) (b := center G B ρ i)]

lemma labels_triple_eq (i : Id G B ρ) :
    ({left G B ρ i, center G B ρ i, right G B ρ i} : Finset V) = labels N₀ P₀ i := by
  unfold labels heads Pairing.pair2 Pairing.left Pairing.right
  ext v
  simp only [Finset.mem_insert, Finset.mem_singleton, left, right, center]
  tauto

lemma heads_mem_iff (i : Id G B ρ) (v : V) :
    v ∈ heads N₀ P₀ i ↔ v = left G B ρ i ∨ v = right G B ρ i := by
  exact mem_heads N₀ P₀

/-- Canonical insertion data. The supplied banks are actual adjacent neighbors,
physically disjoint by owner, disjoint from all far-source edges, and contain the
prior spent-spoke mask. No frequency or pairing premise is accepted. -/
def data (hBG : B ≤ G) (bankN : V → Finset V) (prior : Finset (Sym2 V))
    (hbankAdj : ∀ u a, a ∈ bankN u → G.Adj u a)
    (hbankSep : Pairwise (fun u v => Disjoint (spokes u (bankN u)) (spokes v (bankN v))))
    (hmiddleBank : Disjoint (Finset.univ.biUnion (pairEdges N₀ P₀))
      (Finset.univ.biUnion fun u => spokes u (bankN u)))
    (hprior : prior ⊆ Finset.univ.biUnion fun u => spokes u (bankN u)) :
    SourceData G (Id G B ρ) where
  sourceIds := Finset.univ
  center := center G B ρ
  left := left G B ρ
  right := right G B ρ
  N := bankN
  prior := prior
  left_adj := fun i _ => G.adj_symm
    (FarStarRemainder12.original_adj_of_mem_N G B ρ hBG _ _ (left_mem G B ρ i))
  right_adj := fun i _ =>
    FarStarRemainder12.original_adj_of_mem_N G B ρ hBG _ _ (right_mem G B ρ i)
  left_ne_right := fun i _ => left_ne_right G B ρ i
  middles_pairwise := by
    intro i _ j _ hij
    simpa only [Function.onFun, middle_pair_eq] using
      FarStarPairingGraph.pairEdges_disjoint N₀ P₀ (FarStarRemainder12.N_asymm G B ρ) hij
  bank_adj := hbankAdj
  banks_pairwise := hbankSep
  middles_banks_disjoint := by
    simpa only [middle_pair_eq] using hmiddleBank
  prior_subset_banks := hprior

variable (hBG : B ≤ G) (bankN : V → Finset V) (prior : Finset (Sym2 V))
    (hbankAdj : ∀ u a, a ∈ bankN u → G.Adj u a)
    (hbankSep : Pairwise (fun u v => Disjoint (spokes u (bankN u)) (spokes v (bankN v))))
    (hmiddleBank : Disjoint (Finset.univ.biUnion (pairEdges (FarStarRemainder12.N G B ρ) (FarStarRemainder12.P G B ρ)))
      (Finset.univ.biUnion fun u => spokes u (bankN u)))
    (hprior : prior ⊆ Finset.univ.biUnion fun u => spokes u (bankN u))

local notation "D₀" => data G B ρ hBG bankN prior hbankAdj hbankSep hmiddleBank hprior

@[simp] lemma sourceIds_eq : (D₀).sourceIds = Finset.univ := rfl
@[simp] lemma center_eq (i : Id G B ρ) : (D₀).center i = i.1 := rfl
@[simp] lemma left_eq (i : Id G B ρ) : (D₀).left i = (P₀ i.1).ends i.2 0 := rfl
@[simp] lemma right_eq (i : Id G B ρ) : (D₀).right i = (P₀ i.1).ends i.2 1 := rfl
@[simp] lemma N_eq : (D₀).N = bankN := rfl
@[simp] lemma prior_eq : (D₀).prior = prior := rfl
@[simp] lemma bank_eq (v : V) : (D₀).bank v = spokes v (bankN v) := rfl
@[simp] lemma allBanks_eq : (D₀).allBanks = Finset.univ.biUnion fun u => spokes u (bankN u) := rfl

@[simp] lemma sourceMiddles_eq (i : Id G B ρ) : (D₀).sourceMiddles i = pairEdges N₀ P₀ i :=
  middle_pair_eq G B ρ i

@[simp] lemma sourceLabels_eq (i : Id G B ρ) : (D₀).sourceLabels i = labels N₀ P₀ i :=
  labels_triple_eq G B ρ i

@[simp] lemma allMiddles_eq : (D₀).allMiddles = Finset.univ.biUnion (pairEdges N₀ P₀) := by
  change (Finset.univ.biUnion fun i : Id G B ρ =>
    ({s(left G B ρ i, center G B ρ i), s(center G B ρ i, right G B ρ i)} :
      Finset (Sym2 V))) = _
  simp_rw [middle_pair_eq]

lemma sourceIds_rank_eq (j : ℕ) :
    (D₀).sourceIds.filter (fun i => ρ ((D₀).center i) = j) = tokensOn N₀ (atRank ρ j) := by
  change (Finset.univ.filter fun i : Id G B ρ => ρ i.1 = j) = _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_tokensOn, mem_atRank]

lemma sourceIds_before_eq (j : ℕ) :
    (D₀).sourceIds.filter (fun i => ρ ((D₀).center i) ≤ j) = tokensOn N₀ (before ρ j) := by
  change (Finset.univ.filter fun i : Id G B ρ => ρ i.1 ≤ j) = _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_tokensOn, mem_before]

lemma source_label_count_eq (j : ℕ) (v : V) :
    ((D₀).sourceIds.filter (fun i => ρ ((D₀).center i) ≤ j ∧ v ∈ (D₀).sourceLabels i)).card =
      labelCount N₀ P₀ (before ρ j) v := by
  unfold labelCount
  congr 1
  ext i
  simp only [sourceIds_eq, center_eq, sourceLabels_eq, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_tokensOn, mem_before]

lemma source_head_count_eq (v : V) :
    ((D₀).sourceIds.filter (fun i => v = (D₀).left i ∨ v = (D₀).right i)).card =
      headCount N₀ P₀ Finset.univ v := by
  change (Finset.univ.filter fun i : Id G B ρ =>
    v = (P₀ i.1).ends i.2 0 ∨ v = (P₀ i.1).ends i.2 1).card = _
  unfold headCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_tokensOn, mem_heads]

lemma edgeFinset_eq_parity_union_middles :
    (F₀).edgeFinset = Finset.univ.biUnion (parityEdges N₀ P₀) ∪ (D₀).allMiddles := by
  rw [allMiddles_eq]
  exact FarStarPairingGraph.edgeFinset_eq_parity_union_pairs N₀ P₀ F₀
    (FarStarRemainder12.F_adj_iff G B ρ)

lemma parity_disjoint_middles :
    Disjoint (Finset.univ.biUnion (parityEdges N₀ P₀)) (D₀).allMiddles := by
  rw [allMiddles_eq]
  exact FarStarPairingGraph.all_parityEdges_disjoint_pairEdges N₀ P₀
    (FarStarRemainder12.N_asymm G B ρ)

lemma twice_source_bin_card_le (hdegree : ∀ v, G.degree v ≤ D (ρ v)) (j : ℕ) :
    2 * ((D₀).sourceIds.filter fun i => ρ ((D₀).center i) = j).card ≤
      (FarExceptionPartition9.bin ρ j).card * D j := by
  rw [sourceIds_rank_eq]
  exact FarStarRemainder12.twice_card_bin_tokens_le G B ρ hBG hdegree j

lemma source_bin_label_count_le (hdegree : ∀ v, G.degree v ≤ D (ρ v)) (j : ℕ) (v : V) :
    ((D₀).sourceIds.filter (fun i => ρ ((D₀).center i) = j ∧ v ∈ (D₀).sourceLabels i)).card ≤ D j ^ 2 := by
  have he : (D₀).sourceIds.filter (fun i => ρ ((D₀).center i) = j ∧ v ∈ (D₀).sourceLabels i) =
      (tokensOn N₀ (FarExceptionPartition9.bin ρ j)).filter fun i => v ∈ labels N₀ P₀ i := by
    ext i
    simp only [sourceIds_eq, center_eq, sourceLabels_eq, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_tokensOn, FarExceptionPartition9.mem_bin]
  rw [he]
  change labelCount N₀ P₀ (FarExceptionPartition9.bin ρ j) v ≤ _
  cases Subsingleton.elim (inferInstance : DecidableEq V) (fun a b => Classical.propDecidable (a = b))
  exact FarStarRemainder12.bin_labelCount_le G B ρ hBG hdegree j v

/-- All caller-facing numerical certificates are discharged from original
source degree bounds and only the actual prior/initial-head bank budgets. -/
theorem bounds (hdegree : ∀ v, G.degree v ≤ D (ρ v))
    (hpriorCap : ∀ v, (prior ∩ spokes v (bankN v)).card ≤ 12 * t (ρ v) ^ 2)
    (hheadSize : ∀ i : Id G B ρ, ∀ v, v ∈ heads N₀ P₀ i → 8 * R (ρ v) ≤ (bankN v).card) :
    Bounds D₀ ρ where
  left_far := fun i _ => left_far G B ρ i
  right_far := fun i _ => right_far G B ρ i
  source_label_count := by
    intro j v
    rw [source_label_count_eq]
    cases Subsingleton.elim (inferInstance : DecidableEq V) (fun a b => Classical.propDecidable (a = b))
    exact FarStarRemainder12.lifetime_labelCount_le G B ρ hBG hdegree j v
  source_head_count := by
    intro v
    rw [source_head_count_eq]
    cases Subsingleton.elim (inferInstance : DecidableEq V) (fun a b => Classical.propDecidable (a = b))
    exact FarStarRemainder12.owner_use_le G B ρ hBG v
  prior_bank := hpriorCap
  head_bank_size := by
    intro i _ v hv
    apply hheadSize i v
    exact (mem_heads N₀ P₀).mpr hv

end FarSourceData12
