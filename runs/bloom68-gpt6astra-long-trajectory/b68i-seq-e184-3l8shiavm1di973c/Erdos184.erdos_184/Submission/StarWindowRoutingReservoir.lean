import Submission.StarWindowBridgeScheduleTariffs

/-! # Construct the two actual reservoirs and the single supported HP law -/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
open scoped BigOperators Classical
noncomputable section
namespace StarWindowRouting
open SimpleGraph StarWindow StarWindowInduced StarWindowReservoir StarWindowLocal
open PhysicalPathCover PhysicalPathCover.Mixed FiniteLaw StarWindowBridgeSchedule
variable {V E : Type*} [Fintype V] [DecidableEq V]
variable {R J : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel J.Adj]
variable {T D : Finset V} {N d gamma g : ℝ} {k : ℕ}

/-- Chosen original-label reservoirs, constructed afresh at this local history. -/
structure Reservoirs (R J : SimpleGraph V) [DecidableRel R.Adj] [DecidableRel J.Adj]
    (T D : Finset V) (d g : ℝ) where
  left : Finset V
  right : Finset V
  valid : ReferencePartition R J T D d g left right

def reservoirs (h : LocalData R J T D N d gamma g k) : Reservoirs R J T D d g :=
  let u := Classical.choose h.exists_reservoirs
  let v := Classical.choose (Classical.choose_spec h.exists_reservoirs)
  ⟨u, v, Classical.choose_spec (Classical.choose_spec h.exists_reservoirs)⟩

namespace Reservoirs
variable (Q : Reservoirs R J T D d g)
include Q
lemma left_out {v : V} (hv : v ∈ Q.left) : v ∉ T ∧ v ∉ D := by
  have hh := (Finset.mem_sdiff.mp (Q.valid.partition.subset₁ hv)).2
  exact ⟨fun h => hh (Finset.mem_union_left D h), fun h => hh (Finset.mem_union_right T h)⟩
lemma right_out {v : V} (hv : v ∈ Q.right) : v ∉ T ∧ v ∉ D := by
  have hh := (Finset.mem_sdiff.mp (Q.valid.partition.subset₂ hv)).2
  exact ⟨fun h => hh (Finset.mem_union_left D h), fun h => hh (Finset.mem_union_right T h)⟩
lemma left_right {v : V} (hv : v ∈ Q.left) : v ∉ Q.right :=
  fun h => Finset.disjoint_left.mp Q.valid.partition.disjoint hv h

/-- The adaptive bridge margins are all derived from the actual partition. -/
def bulkData (h : LocalData R J T D N d gamma g k) :
    BulkData (R \ J) Q.right T (fun t => (R.degree t : ℝ)) N d g k where
  N_pos := h.numbers.N_pos
  d_pos := h.numbers.d_pos
  g_pos := h.numbers.g_pos
  order := h.order
  nonempty := Q.valid.partition.nonempty₂
  disjoint := Finset.disjoint_left.mpr fun _ hv ht => (Q.right_out hv).1 ht
  minimum := Q.valid.minimum₂
  gap := by simpa only [show (2 ^ 14 : ℝ) = 16384 by norm_num] using Q.valid.partition.gap₂
  terminal_minimum := fun t _ => h.minimum t
  access := Q.valid.access₂
  taboo_gap := h.numbers.taboo
  taboo_degree := h.numbers.taboo_degree

variable [Fintype E] [DecidableEq E] (e : E ≃ Vertex T)

/-- Terminal/helper incidence is exactly CURRENT reference adjacency. -/
def incidence (t : E) (u : Vertex Q.left) : Prop := (R \ J).Adj (e t) u

lemma terminal_degree (t : E) : terminalDegree (Q.incidence e) t = degreeWithin (R \ J) Q.left (e t) := by
  rw [← access_card (R \ J) Q.left (e t)]
  unfold terminalDegree
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, StarWindowInduced.mem_access]
  rfl

lemma reference_row (t : E) : (R.degree (e t) : ℝ) / 8 ≤ (terminalDegree (Q.incidence e) t : ℝ) := by
  rw [Q.terminal_degree e]
  exact Q.valid.access₁ (e t) (e t).property

lemma uniform_row (h : LocalData R J T D N d gamma g k) (t : E) :
    d / 8 ≤ (terminalDegree (Q.incidence e) t : ℝ) := by
  linarith [Q.reference_row e t, h.minimum (e t)]

/-- The original weighted terminal column implies the actual HP column.
The factor eight comes from ACTUAL current access, not reference adjacency. -/
lemma column_bound (h : LocalData R J T D N d gamma g k) (u : Vertex Q.left) :
    (∑ t, rowProbability (Q.incidence e) t u) ≤ (1 / 32 : ℝ) := by
  have hp (t : E) : rowProbability (Q.incidence e) t u ≤
      8 * (if R.Adj (e t) u then 1 / (R.degree (e t) : ℝ) else 0) := by
    by_cases ht : Q.incidence e t u
    · rw [rowProbability_of_incident ht, if_pos ht.1]
      have hd := h.degree_pos (e t)
      have hr := Q.reference_row e t
      have ha : 0 < (terminalDegree (Q.incidence e) t : ℝ) := by linarith
      rw [show 8 * (1 / (R.degree (e t) : ℝ)) = 8 / (R.degree (e t) : ℝ) by ring]
      exact (div_le_div_iff₀ ha hd).mpr (by linarith)
    · rw [rowProbability_of_not_incident ht]
      positivity
  calc
    (∑ t, rowProbability (Q.incidence e) t u) ≤
        ∑ t, 8 * (if R.Adj (e t) u then 1 / (R.degree (e t) : ℝ) else 0) :=
      Finset.sum_le_sum fun t _ => hp t
    _ = 8 * terminalColumn R T u := by
      rw [← Finset.mul_sum]
      congr 1
      calc
        _ = ∑ t : Vertex T, if R.Adj t u then 1 / (R.degree t : ℝ) else 0 :=
          e.sum_comp (fun t : Vertex T => if R.Adj t u then 1 / (R.degree t : ℝ) else 0)
        _ = terminalColumn R T u :=
          Finset.sum_coe_sort T (fun t : V => if R.Adj t u then 1 / (R.degree t : ℝ) else 0)
    _ ≤ 1 / 32 := by linarith [h.column u]

/-- Reference branch labels are genuinely distinct and outside the frozen D. -/
def branch : Sum E (Vertex Q.left) ↪ V where
  toFun := Sum.elim (fun t => (e t).val) Subtype.val
  inj' := by
    intro a b hab
    cases a with
    | inl t =>
      cases b with
      | inl t' => exact congrArg Sum.inl (e.injective (Subtype.ext hab))
      | inr u =>
        change (e t : V) = (u : V) at hab
        exact ((Q.left_out u.property).1 (hab ▸ (e t).property)).elim
    | inr u =>
      cases b with
      | inl t =>
        change (u : V) = (e t : V) at hab
        exact ((Q.left_out u.property).1 (hab.symm ▸ (e t).property)).elim
      | inr v => exact congrArg Sum.inr (Subtype.ext hab)

lemma branch_avoids (h : LocalData R J T D N d gamma g k) (x : Sum E (Vertex Q.left)) :
    Q.branch e x ∉ D := by
  cases x with
  | inl t => exact fun hv => Finset.disjoint_left.mp h.disjoint (e t).property hv
  | inr u => exact (Q.left_out u.property).2

lemma branch_avoids_bulk (x : Sum E (Vertex Q.left)) : Q.branch e x ∉ Q.right := by
  cases x with
  | inl t => exact fun hv => (Q.right_out hv).1 (e t).property
  | inr u => exact Q.left_right u.property

lemma branch_spoke (t : E) (u : Vertex Q.left) (ht : Q.incidence e t u) :
    (R \ J).Adj (Q.branch e (.inl t)) (Q.branch e (.inr u)) := ht

/-- One HP law carries both its supported cap and ALL spoke marginals. -/
theorem exists_hp_law (h : LocalData R J T D N d gamma g k) (M : Matching E) :
    ∃ μ : Distribution (Outcome M (Q.incidence e)),
      (∀ q, 0 < μ.weight q → q.1.pathCount ≤ k) ∧
      (∀ t u, μ.prob (fun q => t ∈ q.1.val u) ≤ 16 / (R.degree (e t) : ℝ)) := by
  obtain ⟨μ, hc, hm⟩ := exists_lsmw_physical_law M (Q.incidence e) h.numbers.d_pos
    (Q.uniform_row e h) (Q.column_bound e h)
  refine ⟨μ, ?_, ?_⟩
  · intro q hq
    have hU : (Fintype.card (Vertex Q.left) : ℝ) ≤ N := by
      exact (show (Fintype.card (Vertex Q.left) : ℝ) ≤ (Fintype.card V : ℝ) by
        exact_mod_cast Fintype.card_le_of_injective (Subtype.val : Vertex Q.left → V)
          Subtype.val_injective).trans h.order
    have hcoef : (256 / 15 : ℝ) * (Fintype.card (Vertex Q.left) : ℝ) ≤ 32 * N := by
      have hu0 : (0 : ℝ) ≤ Fintype.card (Vertex Q.left) := Nat.cast_nonneg _
      linarith
    have he : (q.1.pathCount : ℝ) ≤ (k : ℝ) :=
      (hc q hq).trans ((div_le_div_of_nonneg_right hcoef h.numbers.d_pos.le).trans h.numbers.cap)
    exact_mod_cast he
  · exact hp_reference_spoke_tariff M (Q.incidence e) μ hm
      (fun t => (R.degree (e t) : ℝ)) (fun t => h.degree_pos (e t)) (Q.reference_row e)
end Reservoirs
end StarWindowRouting
