import Submission.FarStarPairingGraph
import Submission.FarExceptionPartition9

/-!
# Canonical pairing of the actual far remainder

The original graph is `G`, eligible edges are `B ≤ G`, and ranks are frozen.
`F` and `N` are exactly peer9's remainder graph and outgoing stars at the natural
scale `OwnedBankScales.D` and gap six. `P` pairs each whole star once. All
orientation and packet hypotheses of the parent modules are proved here; only
original degree bounds are needed for label and bin-token budgets. No ordering,
bank selection, or terminal-cost assertion is made.
-/

noncomputable section

namespace FarStarRemainder12

open FinitePairing12 FarStarPairing FarStarPairingGraph
open OwnedBankScales (D R t)
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] (G B : SimpleGraph V) (ρ : V → ℕ)

/-- The actual eligible far graph after removal of original large packets. -/
abbrev F : SimpleGraph V := FarExceptionPartition9.remainderGraph G B ρ D 6

/-- The actual complete low-to-high remainder stars, without rank subdivision. -/
abbrev N : V → Finset V := FarExceptionPartition9.remainderOutNeighbors G B ρ D 6

/-- A supplied canonical pairing, not a pairing-existence assumption. -/
def P (v : V) : Pairing (N G B ρ v) := choosePairing (N G B ρ v)

local notation "N₀" => N G B ρ
local notation "P₀" => P G B ρ
local notation "F₀" => F G B ρ

@[simp] theorem mem_N (v u : V) : u ∈ N₀ v ↔ (F₀).Adj v u ∧ ρ v + 6 ≤ ρ u :=
  FarExceptionPartition9.mem_remainderOutNeighbors G B ρ D 6 v u

theorem adj_of_mem_N (v u : V) (hu : u ∈ N₀ v) : (F₀).Adj v u :=
  ((mem_N G B ρ v u).mp hu).1

theorem far_of_mem_N (v u : V) (hu : u ∈ N₀ v) : ρ v + 6 ≤ ρ u :=
  ((mem_N G B ρ v u).mp hu).2

theorem F_le_eligible : F₀ ≤ B :=
  FarExceptionPartition9.remainderGraph_le G B ρ D 6

theorem original_adj_of_mem_N (hBG : B ≤ G) (v u : V) (hu : u ∈ N₀ v) : G.Adj v u :=
  hBG (F_le_eligible G B ρ (adj_of_mem_N G B ρ v u hu))

theorem N_asymm : ∀ v u, u ∈ N₀ v → v ∉ N₀ u :=
  FarStarPairing.asymm_of_far N₀ ρ (far_of_mem_N G B ρ)

theorem strict_of_mem_N : ∀ v u, u ∈ N₀ v → ρ v < ρ u :=
  FarStarPairing.strict_of_far N₀ ρ (far_of_mem_N G B ρ)

theorem F_adj_iff (v u : V) : (F₀).Adj v u ↔ u ∈ N₀ v ∨ v ∈ N₀ u := by
  simpa only [N, FarExceptionPartition9.mem_remainderOutNeighbors] using
    FarExceptionPartition9.remainder_adj_iff_direction G B ρ D 6 v u

/-- The parent's creation bins are definitionally the peer's actual rank bins. -/
theorem atRank_eq_bin (j : ℕ) : atRank ρ j = FarExceptionPartition9.bin ρ j := rfl

theorem incoming_bin_card_lt (hBG : B ≤ G) (j : ℕ) (v : V) (hr : j + 6 ≤ ρ v) :
    ((atRank ρ j).filter fun c => v ∈ N₀ c).card < D j ^ 2 := by
  simpa only [atRank, Finset.filter_filter, N,
    FarExceptionPartition9.mem_remainderOutNeighbors, and_comm] using
    FarExceptionPartition9.remainder_incoming_bin_card_lt hBG ρ D 6 j v hr (OwnedBankScales.D_pos j)

theorem incoming_bin_empty (j : ℕ) (v : V) (hr : ¬ j + 6 ≤ ρ v) :
    ((atRank ρ j).filter fun c => v ∈ N₀ c) = ∅ :=
  FarStarPairing.incoming_atRank_empty_of_not_far N₀ ρ (far_of_mem_N G B ρ) hr

/-- High packets satisfy the strict peer bound; all other incoming packets are empty. -/
theorem incoming_bin_card_le (hBG : B ≤ G) (j : ℕ) (v : V) :
    ((atRank ρ j).filter fun c => v ∈ N₀ c).card ≤ D j ^ 2 :=
  FarStarPairing.caps_of_far_caps N₀ ρ (far_of_mem_N G B ρ)
    (fun i w hr => (incoming_bin_card_lt G B ρ hBG i w hr).le) j v

theorem outgoing_card_le_degree (hBG : B ≤ G) (v : V) : (N₀ v).card ≤ G.degree v :=
  FarExceptionPartition9.remainder_outdegree_le hBG ρ D 6 v

theorem incident_card_eq_degree (v : V) :
    (N₀ v).card + (incoming N₀ v).card = (F₀).degree v :=
  FarStarPairingGraph.incident_card_eq_degree N₀ F₀ (N_asymm G B ρ) (F_adj_iff G B ρ) v

theorem incident_card_le_degree (hBG : B ≤ G) (v : V) :
    (N₀ v).card + (incoming N₀ v).card ≤ G.degree v :=
  FarStarPairingGraph.incident_card_le_degree N₀ G
    (original_adj_of_mem_N G B ρ hBG) (N_asymm G B ρ) v

/-- Exact ledger of unordered physical edges, with no extra orientation hypotheses. -/
theorem edgeFinset_eq_parity_union_pairs :
    (F₀).edgeFinset = Finset.univ.biUnion (parityEdges N₀ P₀) ∪
      Finset.univ.biUnion (pairEdges N₀ P₀) :=
  FarStarPairingGraph.edgeFinset_eq_parity_union_pairs N₀ P₀ F₀ (F_adj_iff G B ρ)

theorem starEdges_disjoint {c d : V} (hcd : c ≠ d) :
    Disjoint (starEdges N₀ c) (starEdges N₀ d) :=
  FarStarPairingGraph.starEdges_disjoint N₀ (N_asymm G B ρ) hcd

theorem pairEdges_disjoint {e f : Token N₀} (hef : e ≠ f) :
    Disjoint (pairEdges N₀ P₀ e) (pairEdges N₀ P₀ f) :=
  FarStarPairingGraph.pairEdges_disjoint N₀ P₀ (N_asymm G B ρ) hef

theorem parityEdges_disjoint {c d : V} (hcd : c ≠ d) :
    Disjoint (parityEdges N₀ P₀ c) (parityEdges N₀ P₀ d) :=
  FarStarPairingGraph.parityEdges_disjoint N₀ P₀ (N_asymm G B ρ) hcd

theorem pairEdges_disjoint_parityEdges (e : Token N₀) (c : V) :
    Disjoint (pairEdges N₀ P₀ e) (parityEdges N₀ P₀ c) :=
  FarStarPairingGraph.pairEdges_disjoint_parityEdges N₀ P₀ (N_asymm G B ρ) e c

theorem all_parityEdges_disjoint_pairEdges :
    Disjoint (Finset.univ.biUnion (parityEdges N₀ P₀))
      (Finset.univ.biUnion (pairEdges N₀ P₀)) :=
  FarStarPairingGraph.all_parityEdges_disjoint_pairEdges N₀ P₀ (N_asymm G B ρ)

theorem pairEdges_subset_edgeFinset (e : Token N₀) : pairEdges N₀ P₀ e ⊆ (F₀).edgeFinset :=
  FarStarPairingGraph.pairEdges_subset_edgeFinset N₀ P₀ F₀ (adj_of_mem_N G B ρ) e

theorem parityEdges_subset_edgeFinset (c : V) : parityEdges N₀ P₀ c ⊆ (F₀).edgeFinset :=
  FarStarPairingGraph.parityEdges_subset_edgeFinset N₀ P₀ F₀ (adj_of_mem_N G B ρ) c

theorem pairEdges_subset_original_edgeFinset (hBG : B ≤ G) (e : Token N₀) :
    pairEdges N₀ P₀ e ⊆ G.edgeFinset :=
  FarStarPairingGraph.pairEdges_subset_edgeFinset N₀ P₀ G (original_adj_of_mem_N G B ρ hBG) e

theorem parityEdges_subset_original_edgeFinset (hBG : B ≤ G) (c : V) :
    parityEdges N₀ P₀ c ⊆ G.edgeFinset :=
  FarStarPairingGraph.parityEdges_subset_edgeFinset N₀ P₀ G (original_adj_of_mem_N G B ρ hBG) c

theorem card_pairEdges (e : Token N₀) : (pairEdges N₀ P₀ e).card = 2 :=
  FarStarPairingGraph.card_pairEdges N₀ P₀ e

theorem card_heads (e : Token N₀) : (heads N₀ P₀ e).card = 2 :=
  FarStarPairing.card_heads N₀ P₀ e

theorem card_labels (e : Token N₀) : (labels N₀ P₀ e).card = 3 :=
  FarStarPairingGraph.card_labels N₀ P₀ F₀ (adj_of_mem_N G B ρ) e

theorem heads_far (e : Token N₀) {v : V} (hv : v ∈ heads N₀ P₀ e) : ρ e.1 + 6 ≤ ρ v :=
  FarStarPairing.heads_far N₀ P₀ ρ (far_of_mem_N G B ρ) e hv

theorem card_parityEdges_eq_mod (c : V) : (parityEdges N₀ P₀ c).card = (N₀ c).card % 2 :=
  FarStarPairingGraph.card_parityEdges_eq_mod N₀ P₀ c

theorem all_parityEdges_card_le :
    (Finset.univ.biUnion (parityEdges N₀ P₀)).card ≤ Fintype.card V :=
  FarStarPairingGraph.all_parityEdges_card_le N₀ P₀

theorem total_parity_le : (∑ v : V, (P₀ v).rest.card) ≤ Fintype.card V :=
  FarStarPairing.total_parity_le N₀ P₀

theorem pairEdges_biUnion_card (E : Finset (Token N₀)) :
    (E.biUnion (pairEdges N₀ P₀)).card = 2 * E.card :=
  FarStarPairingGraph.pairEdges_biUnion_card N₀ P₀ (N_asymm G B ρ) E

theorem edgeFinset_card_eq :
    (F₀).edgeFinset.card = (Finset.univ.biUnion (parityEdges N₀ P₀)).card +
      2 * Fintype.card (Token N₀) :=
  FarStarPairingGraph.edgeFinset_card_eq N₀ P₀ F₀ (N_asymm G B ρ) (F_adj_iff G B ρ)

theorem edgeFinset_card_eq_sum :
    (F₀).edgeFinset.card = (∑ v : V, (P₀ v).rest.card) + 2 * Fintype.card (Token N₀) :=
  FarStarPairingGraph.edgeFinset_card_eq_sum N₀ P₀ F₀ (N_asymm G B ρ) (F_adj_iff G B ρ)

theorem edgeFinset_card_le : (F₀).edgeFinset.card ≤ Fintype.card V + 2 * Fintype.card (Token N₀) :=
  FarStarPairingGraph.edgeFinset_card_le N₀ P₀ F₀ (N_asymm G B ρ) (F_adj_iff G B ρ)

theorem labelCount_le_degree (hBG : B ≤ G) (C : Finset V) (v : V) :
    labelCount N₀ P₀ C v ≤ G.degree v :=
  FarStarPairingGraph.labelCount_le_degree N₀ P₀ G
    (original_adj_of_mem_N G B ρ hBG) (N_asymm G B ρ) C v

theorem incoming_before_le (hBG : B ≤ G) (j : ℕ) (v : V) :
    ((before ρ j).filter fun c => v ∈ N₀ c).card ≤ 2 * D j ^ 2 :=
  FarStarPairing.incoming_before_le N₀ ρ (incoming_bin_card_le G B ρ hBG) j v

/-- All tokens ever created through bin `j`, not merely a current subfamily. -/
theorem lifetime_labelCount_le (hBG : B ≤ G)
    (hdegree : ∀ v, G.degree v ≤ D (ρ v)) (j : ℕ) (v : V) :
    labelCount N₀ P₀ (before ρ j) v ≤ 2 * D j ^ 2 :=
  FarStarPairingGraph.lifetime_labelCount_le_of_degree N₀ P₀ G
    (original_adj_of_mem_N G B ρ hBG) (N_asymm G B ρ) ρ hdegree
    (incoming_bin_card_le G B ρ hBG) j v

theorem lifetime_subset_labelCount_le (hBG : B ≤ G)
    (hdegree : ∀ v, G.degree v ≤ D (ρ v)) (j : ℕ) {E : Finset (Token N₀)}
    (hE : E ⊆ tokensOn N₀ (before ρ j)) (v : V) :
    (E.filter fun e => v ∈ labels N₀ P₀ e).card ≤ 2 * D j ^ 2 :=
  (FarStarPairing.labelCount_le_of_subset N₀ P₀ hE v).trans
    (lifetime_labelCount_le G B ρ hBG hdegree j v)

theorem bin_labelCount_le (hBG : B ≤ G)
    (hdegree : ∀ v, G.degree v ≤ D (ρ v)) (j : ℕ) (v : V) :
    labelCount N₀ P₀ (FarExceptionPartition9.bin ρ j) v ≤ D j ^ 2 :=
  FarStarPairingGraph.bin_labelCount_le_of_degree N₀ P₀ G
    (original_adj_of_mem_N G B ρ hBG) ρ (strict_of_mem_N G B ρ) hdegree
    (incoming_bin_card_le G B ρ hBG) j v

/-- All upper-head uses over the whole lifetime, including the low-rank zero case. -/
theorem owner_use_le (hBG : B ≤ G) (v : V) :
    headCount N₀ P₀ Finset.univ v ≤ if 6 ≤ ρ v then 2 * D (ρ v - 6) ^ 2 else 0 :=
  FarStarPairing.owner_use_le N₀ P₀ ρ (far_of_mem_N G B ρ)
    (incoming_bin_card_le G B ρ hBG) v

theorem twice_card_bin_tokens_le (hBG : B ≤ G)
    (hdegree : ∀ v, G.degree v ≤ D (ρ v)) (j : ℕ) :
    2 * (tokensOn N₀ (FarExceptionPartition9.bin ρ j)).card ≤
      (FarExceptionPartition9.bin ρ j).card * D j :=
  FarStarPairing.twice_card_bin_tokens_le N₀ ρ
    (fun v => (outgoing_card_le_degree G B ρ hBG v).trans (hdegree v)) j

theorem combined_owner_use_le_reserve (hBG : B ≤ G) (v : V) {comp : ℕ}
    (hc : comp ≤ 12 * t (ρ v) ^ 2) : comp + headCount N₀ P₀ Finset.univ v ≤ R (ρ v) :=
  FarStarPairing.combined_owner_use_le_reserve N₀ P₀ ρ (far_of_mem_N G B ρ)
    (incoming_bin_card_le G B ρ hBG) v hc

end FarStarRemainder12
