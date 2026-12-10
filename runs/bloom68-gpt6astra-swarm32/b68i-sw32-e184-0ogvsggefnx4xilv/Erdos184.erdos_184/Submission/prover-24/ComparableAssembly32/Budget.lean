import Submission.OwnedReservoir
import Submission.OwnedBankOrientationBridge
import Submission.OwnedBankScales
import Submission.SlidingWindowBudget

/-!
# Actual owned-reservoir budgets for comparable phases

The same sampled reservoir is used in every phase. The declarations below connect
actual original-edge banks and arbitrary comparable-source graphs to the phase
scheduler's cumulative masks. They require no disjointness of terminal pools or
of terminal/internal vertex roles.
-/

set_option linter.style.openClassical false
set_option autoImplicit false
open scoped BigOperators Classical
noncomputable section

namespace ComparableAssembly32

open OwnedSpokeScales OwnedDegreeBins

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {q : ℕ} {O : OwnedOrientation23.Ownership G}

/-- The actual owned reservoir neighbors of a vertex, with its original degree bin frozen. -/
def neighbors (R : OwnedReservoir.Reservoir q O) (v : V) : Finset V :=
  O.outNeighbors v ∩ R.pool (rank (G.degree v))

/-- The actual physical original edges in an owner's fixed spoke bank. -/
def bank (R : OwnedReservoir.Reservoir q O) (v : V) : Finset (Sym2 V) :=
  O.spokeBank v (R.pool (rank (G.degree v)))

/-- The one permanently reserved edge set shared by every comparable phase. -/
def banks (R : OwnedReservoir.Reservoir q O) : Finset (Sym2 V) :=
  Finset.univ.biUnion (bank R)

/-- Terminal pool for the six-bin window beginning at `j`. -/
def terminals (R : OwnedReservoir.Reservoir q O) (j : ℕ) : Finset V :=
  (SlidingWindowBudget.window 6 j).biUnion R.pool

/-- The comparable part of the reservoir's single combined cost. -/
def comparableMass (R : OwnedReservoir.Reservoir q O) : ℝ :=
  ∑ j ∈ positiveIndices (fun v => G.degree v), (R.pool j).card * (threshold j : ℝ) ^ 2

theorem neighbors_adj (R : OwnedReservoir.Reservoir q O) {u v : V}
    (hv : v ∈ neighbors R u) : G.Adj u v :=
  O.owns_adj (O.mem_outNeighbors.mp (Finset.mem_inter.mp hv).1)

theorem bank_eq_image_neighbors (R : OwnedReservoir.Reservoir q O) (v : V) :
    bank R v = (neighbors R v).image (fun u => s(v, u)) := rfl

theorem bank_card (R : OwnedReservoir.Reservoir q O) (v : V) :
    (bank R v).card = (neighbors R v).card := O.card_spokeBank _ _

theorem bank_disjoint (R : OwnedReservoir.Reservoir q O) {u v : V} (huv : u ≠ v) :
    Disjoint (bank R u) (bank R v) := O.spokeBank_disjoint huv _ _

theorem bank_subset_banks (R : OwnedReservoir.Reservoir q O) (v : V) :
    bank R v ⊆ banks R := Finset.subset_biUnion_of_mem _ (Finset.mem_univ v)

theorem bank_subset_edges (R : OwnedReservoir.Reservoir q O) (v : V) :
    bank R v ⊆ G.edgeFinset := O.spokeBank_subset_edgeFinset _ _

theorem banks_subset_edges (R : OwnedReservoir.Reservoir q O) : banks R ⊆ G.edgeFinset :=
  Finset.biUnion_subset.mpr (fun v _ => bank_subset_edges R v)

/-- Exact bridge to the canonical permanent physical-bank implementation. -/
theorem bank_eq_canonical (R : OwnedReservoir.Reservoir q O) (v : V) :
    bank R v = OwnedBankGraph.bank G (OwnedBankOrientationBridge.owner O)
      (fun u => R.pool (rank (G.degree u))) v := by
  convert! (OwnedBankOrientationBridge.bank_eq_spokeBank O
    (fun u => R.pool (rank (G.degree u))) v).symm using 1

theorem banks_eq_canonical (R : OwnedReservoir.Reservoir q O) :
    banks R = OwnedBankGraph.reservedEdges G (OwnedBankOrientationBridge.owner O)
      (fun u => R.pool (rank (G.degree u))) :=
  (OwnedBankOrientationBridge.reservedEdges_eq O _).symm

theorem neighbors_subset_terminals (R : OwnedReservoir.Reservoir q O) {j : ℕ} {v : V}
    (hv : v ∈ OwnedDegreeBins.window (fun v => G.degree v) j) :
    neighbors R v ⊆ terminals R j := by
  intro u hu
  apply Finset.mem_biUnion.mpr
  exact ⟨rank (G.degree v), SlidingWindowBudget.mem_window.mpr
    ((OwnedDegreeBins.mem_window (fun w : V => G.degree w) j v).mp hv), (Finset.mem_inter.mp hu).2⟩

theorem comparableMass_nonneg (R : OwnedReservoir.Reservoir q O) :
    0 ≤ comparableMass R :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem comparableMass_le_four_card (R : OwnedReservoir.Reservoir q O) :
    comparableMass R ≤ 4 * (Fintype.card V : ℝ) := by
  have hb := R.expanded_budget
  have hfar : 0 ≤ ∑ j ∈ positiveIndices (fun v => G.degree v),
      (R.pool j).card * farPoolWeight j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (farPoolWeight_nonneg j))
  have hprof : 0 ≤ ∑ j ∈ positiveIndices (fun v => G.degree v),
      (R.pool j).card * profileFactor j ^ q :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (profileFactor_nonneg j) q))
  have hbad : 0 ≤ ∑ v ∈ OwnedReservoir.badVertices O R.pool, (G.degree v : ℝ) := by
    positivity
  change comparableMass R + _ + _ + _ ≤ _ at hb
  linarith

theorem threshold_mono : Monotone threshold := OwnedBankScales.t_mono

theorem sum_terminal_cost_le (R : OwnedReservoir.Reservoir q O) (J : Finset ℕ) :
    (∑ j ∈ J, ((terminals R j).card : ℝ) * (threshold j : ℝ) ^ 2) ≤
      6 * comparableMass R := by
  exact SlidingWindowBudget.sum_terminal_support_real_le J
    (positiveIndices (fun v => G.degree v)) 6 (terminals R) R.pool threshold threshold_mono
    (by
      intro j _ v hv
      simpa only [terminals, Finset.mem_biUnion] using hv) R.empty_off

omit [DecidableEq V] in
/-- Lifetime owner use is measured by actual degrees of the source graphs, not original degree. -/
theorem sum_source_degrees_le (J : Finset ℕ) (F : ℕ → SimpleGraph V)
    (hdeg : ∀ j ∈ J, ∀ v, (F j).degree v ≤ 2 * threshold j ^ 2)
    (hsupp : ∀ j ∈ J, (F j).support ⊆ (OwnedDegreeBins.window (fun v => G.degree v) j : Set V))
    (v : V) :
    ∑ j ∈ J, (F j).degree v ≤ 12 * threshold (rank (G.degree v)) ^ 2 := by
  have hb := SlidingWindowBudget.sum_degrees_windows_le J 6 2 F
    (fun v => rank (G.degree v)) threshold threshold_mono hdeg (by
      intro j hj v hv
      exact SlidingWindowBudget.mem_window.mpr
        ((OwnedDegreeBins.mem_window (fun w : V => G.degree w) j v).mp (hsupp j hj hv))) v
  omega

omit [DecidableEq V] in
/-- In particular every prefix of any distinct-phase ordering fits inside one reserve scale. -/
theorem source_degree_budget_le_reserve (J : Finset ℕ) (F : ℕ → SimpleGraph V)
    (hdeg : ∀ j ∈ J, ∀ v, (F j).degree v ≤ 2 * threshold j ^ 2)
    (hsupp : ∀ j ∈ J, (F j).support ⊆ (OwnedDegreeBins.window (fun v => G.degree v) j : Set V))
    (v : V) : ∑ j ∈ J, (F j).degree v ≤ reserve (rank (G.degree v)) := by
  have hb := sum_source_degrees_le J F hdeg hsupp v
  have hr := OwnedBankScales.comparable_twice_use_le_R (rank (G.degree v))
  change 24 * threshold (rank (G.degree v)) ^ 2 ≤ reserve (rank (G.degree v)) at hr
  omega

/-- The local absorber's exact additive supply condition follows from the sampled bank
and the *actual* prior-used mask. Only active owners need to be nonbad. -/
theorem local_supply (R : OwnedReservoir.Reservoir q O) (F : SimpleGraph V)
    (prior : Finset (Sym2 V)) {j : ℕ} {v : V}
    (hj : 0 < j) (hv : v ∈ OwnedDegreeBins.window (fun v => G.degree v) j)
    (hgood : v ∉ OwnedReservoir.badVertices O R.pool)
    (hdeg : F.degree v ≤ 2 * threshold j ^ 2)
    (hused : (prior ∩ bank R v).card ≤ 12 * threshold (rank (G.degree v)) ^ 2) :
    64 * (2 * threshold j ^ 2) + (prior ∩ bank R v).card + F.degree v + 2 ≤
      (neighbors R v).card := by
  have hrank := (OwnedDegreeBins.mem_window (fun w : V => G.degree w) j v).mp hv
  have hpos : 0 < rank (G.degree v) := lt_of_lt_of_le hj hrank.1
  have hb := R.bank_large_of_positive v hpos hgood
  change 8 * reserve (rank (G.degree v)) ≤ (bank R v).card at hb
  have hr := OwnedBankScales.comparable_twice_use_le_R (rank (G.degree v))
  change 24 * threshold (rank (G.degree v)) ^ 2 ≤ reserve (rank (G.degree v)) at hr
  have hused' : (prior ∩ bank R v).card ≤ reserve (rank (G.degree v)) := by omega
  have hf := OwnedBankScales.fresh_comparable_candidates hb hused' hrank.1
  change 8192 * threshold j ^ 2 + 3 ≤ (bank R v).card - (prior ∩ bank R v).card at hf
  rw [bank_card] at hf
  omega

/-- Sum of all local length-three costs, with one baseline for each source window.
The coefficient 12 is the exact two-internal-label terminal-cleanup coefficient. -/
theorem total_absorption_cost_le (R : OwnedReservoir.Reservoir q O) (J : Finset ℕ)
    (F : ℕ → SimpleGraph V)
    (hedge : ∀ j ∈ J, (F j).edgeFinset.card ≤
      (OwnedDegreeBins.window (fun v => G.degree v) j).card * threshold j) :
    (∑ j ∈ J, (((F j).edgeFinset.card : ℝ) / (2 * (threshold j : ℝ) ^ 2) +
      12 * ((terminals R j).card : ℝ) * (2 * (threshold j : ℝ) ^ 2))) ≤
      582 * (Fintype.card V : ℝ) := by
  have hsum := SlidingWindowBudget.sum_absorption_cost_le J
    (positiveIndices (fun v => G.degree v)) 6 (terminals R) R.pool threshold
    (fun j => (F j).edgeFinset.card)
    (fun j => (OwnedDegreeBins.window (fun v => G.degree v) j).card) 12
    (by norm_num) threshold_mono (fun j _ => OwnedBankScales.t_pos j) hedge
    (by
      intro j _ v hv
      simpa only [terminals, Finset.mem_biUnion] using hv) R.empty_off
  have hn : (∑ j ∈ J, ((OwnedDegreeBins.window (fun v => G.degree v) j).card : ℝ)) ≤
      6 * (Fintype.card V : ℝ) := by
    exact_mod_cast OwnedDegreeBins.sum_card_windows_le (fun v => G.degree v) J
  have hp := comparableMass_le_four_card R
  have hhalf :
      (∑ j ∈ J, (((F j).edgeFinset.card : ℝ) / (2 * (threshold j : ℝ) ^ 2) +
        12 * ((terminals R j).card : ℝ) * (2 * (threshold j : ℝ) ^ 2))) ≤
      ∑ j ∈ J, ((2 * ((F j).edgeFinset.card : ℝ)) / (2 * (threshold j : ℝ) ^ 2) +
        12 * ((terminals R j).card : ℝ) * (2 * (threshold j : ℝ) ^ 2)) := by
    apply Finset.sum_le_sum
    intro j _
    gcongr
    nlinarith [show (0 : ℝ) ≤ (F j).edgeFinset.card by positivity]
  norm_num only [Nat.cast_ofNat] at hsum
  dsimp only [comparableMass] at hp
  linarith

end ComparableAssembly32
