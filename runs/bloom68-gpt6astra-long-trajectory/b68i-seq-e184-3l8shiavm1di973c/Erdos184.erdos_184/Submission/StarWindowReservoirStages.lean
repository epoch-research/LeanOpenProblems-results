import Submission.StarWindowReservoirFinite
import Submission.StarWindowReservoirNumbers
import Submission.StarWindowInducedRows

/-!
# Actual-current bulk composition of all 256 punctures

The current graph is rebuilt on its surviving subtype at every stage. The
proved small-puncture API is used at that graph's current scale. The full
unconditional product law is retained even on failed prefixes.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReservoir
open FiniteLaw StarWindowFiniteKernel StarWindowHalf StarWindowInduced
  StarWindow StarWindowPuncture StarWindowMask
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Physical bulk properties on exactly the stated current labels. -/
structure BulkGood (c : ℝ) (U : Finset V) : Prop where
  nonempty : Nonempty (Vertex U)
  degree : ∀ v : Vertex U, c ≤ ((graph G U).degree v : ℝ)
  gap : HasGap (graph G U) c

lemma BulkGood.mono {c d : ℝ} {U : Finset V} (h : BulkGood G c U) (hd : d ≤ c) :
    BulkGood G d U where
  nonempty := h.nonempty
  degree v := hd.trans (h.degree v)
  gap f := (mul_le_mul_of_nonneg_right hd (variance_nonneg _ _)).trans (h.gap f)

lemma bulkGood_univ [Nonempty V] {g : ℝ}
    (hdegree : ∀ v, g ≤ (G.degree v : ℝ)) (hgap : HasGap G g) :
    BulkGood G g Finset.univ := by
  refine ⟨⟨(univIso G) (Classical.arbitrary V)⟩, ?_, gap_iso (univIso G) hgap⟩
  intro v
  have hd := (univIso G).degree_eq (v : V)
  change (graph G Finset.univ).degree v = G.degree v at hd
  rw [hd]
  exact hdegree v

/-- Flattening a good puncture preserves the accumulated current scale. -/
lemma bulkGood_remaining {c : ℝ} {U : Finset V} (h : BulkGood G c U)
    (x : Vertex U → Bool)
    (hp : Good (graph G U) (selected x) (retention * c) retention) :
    BulkGood G (retention * c) (remaining U x) := by
  refine ⟨?_, ?_, gap_iso (remainingIso G U x) hp.gap⟩
  · obtain ⟨v⟩ := hp.nonempty
    exact ⟨remainingEquiv U x v⟩
  · intro v
    let w := (remainingEquiv U x).symm v
    have he : remainingEquiv U x w = v := (remainingEquiv U x).apply_symm_apply v
    have hd := (mul_le_mul_of_nonneg_left (h.degree w.1) retention_pos.le).trans (hp.degree w)
    rw [← remaining_degree G U x w, he] at hd
    exact hd

/-- M6 at a fixed CURRENT graph, retaining its own c-scale, with the uniform
N,g allowance. No fixed-space matrix process is asserted across different stages. -/
lemma current_puncture_failure [Nonempty V] {N g c : ℝ} (hn : Gates N g)
    (horder : (Fintype.card V : ℝ) ≤ N) (hc : g / (2 ^ 14 : ℝ) ≤ c)
    (hdegree : ∀ v, c ≤ (G.degree v : ℝ)) (hgap : HasGap G c) :
    (coin V reservoirXi reservoirXi_pos.le reservoirXi_le_one).prob
      (fun x => ¬Good G (selected x) (retention * c) retention) ≤ stageBudget N g := by
  have hg := hn.g_pos
  have hK : 0 < g / (2 ^ 14 : ℝ) := by positivity
  have hc0 : 0 < c := hK.trans_le hc
  have hscalar : scalarScale N / c ≤ reservoirXi / 256 :=
    (div_le_div_of_nonneg_left hn.scale_pos.le hK hc).trans hn.scalar_gate
  have ht := fixed_reservoir_puncture_failure G (hgap.connected G hc0) hc0 hc0 hdegree hgap
    hn.scale_pos.le hscalar
  have hR : 2 / c + 4 / c ≤ 6 * (2 ^ 14 : ℝ) / g := by
    calc
      _ = 6 / c := by ring
      _ ≤ 6 / (g / (2 ^ 14 : ℝ)) := div_le_div_of_nonneg_left (by norm_num) hK hc
      _ = _ := by ring
  have hPsi : Psi (Fintype.card V) (2 / c + 4 / c) (reservoirXi / 4) ≤
      Psi N (6 * (2 ^ 14 : ℝ) / g) (reservoirXi / 4) :=
    (Psi_mono_A (Nat.cast_nonneg _) horder).trans
      (Psi_mono_R hn.N_pos.le (by positivity) hR)
  apply (prob_mono _ (fun x hb hp => hb hp.2)).trans (ht.trans ?_)
  unfold stageBudget
  exact add_le_add
    (mul_le_mul horder hPsi (Psi_nonneg (Nat.cast_nonneg _)) hn.N_pos.le)
    (mul_le_mul_of_nonneg_right horder (Real.exp_pos _).le)

/-- The invariant is in the actual flattened survivor graph, at its accumulated scale. -/
def StageGood (g : ℝ) (n : ℕ) (x : V → Bool) : Prop :=
  BulkGood G (retention ^ n * g) (selected x)

lemma stage_good_zero [Nonempty V] {g : ℝ}
    (hdegree : ∀ v, g ≤ (G.degree v : ℝ)) (hgap : HasGap G g) : StageGood G g 0 full := by
  simpa only [StageGood, pow_zero, one_mul, selected_full] using bulkGood_univ G hdegree hgap

lemma scale_floor {g : ℝ} (hg : 0 ≤ g) (n : ℕ) (hn : n ≤ 256) :
    g / (2 ^ 14 : ℝ) ≤ retention ^ n * g := by
  have h := mul_le_mul_of_nonneg_right (retention_pow_lower n hn) hg
  simpa only [one_div_mul_eq_div] using h

/-- Restriction to the current subtype is a product marginal, not a conditioning.
Consequently the fixed-current puncture bound applies at EVERY passing prefix. -/
theorem stage_failure {N g : ℝ} (hn : Gates N g)
    (horder : (Fintype.card V : ℝ) ≤ N) (n : ℕ) (hn256 : n < 256)
    (x : V → Bool) (hx : StageGood G g n x) :
    (coin V reservoirXi reservoirXi_pos.le reservoirXi_le_one).prob
      (fun y => ¬StageGood G g (n + 1) (thin x y)) ≤ stageBudget N g := by
  let U := selected x
  let c := retention ^ n * g
  letI : Nonempty (Vertex U) := hx.nonempty
  have hcard : (Fintype.card (Vertex U) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Fintype.card_subtype_le (fun v : V => v ∈ U)
  have hord : (Fintype.card (Vertex U) : ℝ) ≤ N := hcard.trans horder
  have ht := current_puncture_failure (graph G U) hn hord
    (scale_floor hn.g_pos.le n hn256.le) hx.degree hx.gap
  calc
    _ ≤ (coin V reservoirXi reservoirXi_pos.le reservoirXi_le_one).prob
        (fun y => ¬Good (graph G U) (selected (fun v : Vertex U => y v))
          (retention * c) retention) := by
      apply prob_mono
      intro y hb hp
      apply hb
      have hh := bulkGood_remaining G hx (fun v : Vertex U => y v) hp
      change BulkGood G (retention ^ (n + 1) * g) (selected (thin x y))
      rw [selected_thin]
      convert hh using 1
      rw [pow_succ]
      ring
    _ = (coin (Vertex U) reservoirXi reservoirXi_pos.le reservoirXi_le_one).prob
        (fun z => ¬Good (graph G U) (selected z) (retention * c) retention) := by
      rw [← coin_restrict reservoirXi_pos.le reservoirXi_le_one U, prob_map]
    _ ≤ stageBudget N g := ht

/-- Exact equality with the half-label product law after ALL 256 unconditioned rounds. -/
theorem stages_256_half :
    stages (V := V) reservoirXi reservoirXi_pos.le reservoirXi_le_one 256 = half V := by
  rw [stages_eq_coin]
  exact coin_congr reservoir_survival_pow

/-- Explicit independent-rounds presentation of the same final half law. -/
theorem independent_256_half :
    (piLaw (fun _ : Fin 256 => coin V reservoirXi reservoirXi_pos.le reservoirXi_le_one)).map
      (run 256) = half V := by
  rw [← independent_history, history_map_run, stages_256_half]

/-- Actual original-label vertex independence, expressed as equality of ALL joint masses. -/
theorem half_joint_mass (x : V → Bool) :
    (stages reservoirXi reservoirXi_pos.le reservoirXi_le_one 256).weight x =
      ∏ v, (StarWindowBernoulli.bernoulli (1 / 2) (by norm_num) (by norm_num)).weight (x v) := by
  rw [stages_256_half]
  rfl

/-- One half's physical bulk failure bound under the ordinary half-label law.
The proof charges first failures in the unconditioned 256-stage experiment. -/
theorem half_bulk_failure [Nonempty V] {N g : ℝ} (hn : Gates N g)
    (horder : (Fintype.card V : ℝ) ≤ N)
    (hdegree : ∀ v, g ≤ (G.degree v : ℝ)) (hgap : HasGap G g) :
    (half V).prob (fun x => ¬BulkGood G (g / (2 ^ 14 : ℝ)) (selected x)) ≤
      256 * stageBudget N g := by
  have ht := stages_failure_le reservoirXi_pos.le reservoirXi_le_one (StageGood G g)
    (stage_good_zero G hdegree hgap) hn.stageBudget_nonneg 256 (stage_failure G hn horder)
  rw [stages_256_half] at ht
  refine (prob_mono (half V) (Q := fun x => ¬StageGood G g 256 x) ?_).trans
    (by simpa only [Nat.cast_ofNat] using ht)
  intro x hb hp
  exact hb (BulkGood.mono G hp (scale_floor hn.g_pos.le 256 le_rfl))

end StarWindowReservoir
