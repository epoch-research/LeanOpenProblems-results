import Submission.StarWindowSweepMean

/-!
# Both-palette frozen endpoint bill and the inclusive host consumer

Frozen endpoints are charged to the ORIGINAL whole atoms before omissions
and before the sweep. Realized terminals may only be a subset of this list.
Interior shadows are never counted as endpoints. The resulting conditional
local edge envelopes are converted to the actual matrix compensator, and
the already-proved whole-color M6 theorem supplies a complete host history.
Local geometric laws and their marginals remain explicit premises here.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph Matrix FiniteLaw StarWindow StarWindowMatrix StarWindowGraphMatrix
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSweep
variable {V I C Ω : Type*} [Fintype V] [DecidableEq V]
variable [DecidableEq I] [DecidableEq C] [Fintype Ω]
variable (R : SimpleGraph V) [DecidableRel R.Adj]

/-- Exactly the local pre-HP edge tariff at a realized terminal set. -/
def endpointTariff (T : Finset V) (bulk : ℝ) (v w : V) : ℝ :=
  32 * ((if v ∈ T then 1 / (R.degree v : ℝ) else 0) +
    (if w ∈ T then 1 / (R.degree w : ℝ) else 0)) + bulk

lemma endpointTariff_nonneg (T : Finset V) {bulk : ℝ} (hb : 0 ≤ bulk) (v w : V) :
    0 ≤ endpointTariff R T bulk v w := by
  unfold endpointTariff
  positivity

lemma endpointTariff_mono {T E : Finset V} (hTE : T ⊆ E) (bulk : ℝ) (v w : V) :
    endpointTariff R T bulk v w ≤ endpointTariff R E bulk v w := by
  have hpoint (x : V) : (if x ∈ T then 1 / (R.degree x : ℝ) else 0) ≤
      (if x ∈ E then 1 / (R.degree x : ℝ) else 0) := by
    by_cases hx : x ∈ T
    · simp only [if_pos hx, if_pos (hTE hx), le_refl]
    · simp only [if_neg hx]
      split_ifs <;> positivity
  unfold endpointTariff
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hpoint v) (hpoint w))
    (by norm_num : (0 : ℝ) ≤ 32)) le_rfl

/-- The complete fixed source across all slots, without a private/shared reset. -/
def frozenEndpointCount (slots : Finset C) (E : C → Finset V) (v : V) : ℕ :=
  (slots.filter fun c => v ∈ E c).card

lemma sum_endpoint_reciprocal (slots : Finset C) (E : C → Finset V) (v : V) :
    (∑ c ∈ slots, if v ∈ E c then 1 / (R.degree v : ℝ) else 0) =
      (frozenEndpointCount slots E v : ℝ) / R.degree v := by
  rw [← Finset.sum_filter]
  simp [frozenEndpointCount, div_eq_mul_inv]

lemma sum_endpointTariff (slots : Finset C) (E : C → Finset V) (bulk : ℝ) (v w : V) :
    (∑ c ∈ slots, endpointTariff R (E c) bulk v w) =
      32 * ((frozenEndpointCount slots E v : ℝ) / R.degree v +
        (frozenEndpointCount slots E w : ℝ) / R.degree w) + slots.card * bulk := by
  simp only [endpointTariff, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_endpoint_reciprocal, Finset.sum_const, nsmul_eq_mul]

/-- Each slot occurrence has a genuine original endpoint source of that
color. A slot can be charged only to an atom of its OWN fixed color. This
applies before any parity omission or host replacement. -/
theorem frozenEndpointCount_le_atoms (slots : Finset C) (E : C → Finset V)
    (atoms : Finset I) (ends : I → Finset V) (color : I → C)
    (hsource : ∀ c ∈ slots, ∀ v ∈ E c, ∃ i ∈ atoms, v ∈ ends i ∧ color i = c)
    (v : V) : frozenEndpointCount slots E v ≤ (atoms.filter fun i => v ∈ ends i).card := by
  have hs : slots.filter (fun c => v ∈ E c) ⊆ (atoms.filter fun i => v ∈ ends i).image color := by
    intro c hc
    obtain ⟨i, hi, hv, hcolor⟩ := hsource c (Finset.mem_filter.mp hc).1 v (Finset.mem_filter.mp hc).2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hv⟩, hcolor⟩
  exact (Finset.card_le_card hs).trans Finset.card_image_le

/-- Adapter from the physical complete-endpoint theorem of the Atoms owner:
use its original endpoint count divided by the actual helper degree, not a
new count of shadows or a small degree bound at returned anchors. -/
theorem frozen_source_tariff (slots : Finset C) (E : C → Finset V)
    (atoms : Finset I) (ends : I → Finset V) (color : I → C)
    (hsource : ∀ c ∈ slots, ∀ v ∈ E c, ∃ i ∈ atoms, v ∈ ends i ∧ color i = c)
    {p : ℝ} (hcomplete : ∀ v,
      ((atoms.filter fun i => v ∈ ends i).card : ℝ) / R.degree v ≤ 5 * p) (v : V) :
    (frozenEndpointCount slots E v : ℝ) / R.degree v ≤ 5 * p := by
  apply le_trans _ (hcomplete v)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast frozenEndpointCount_le_atoms slots E atoms ends color hsource v

/-- Two endpoints per actual reference edge give 320p, not one fresh source
budget for each palette. -/
theorem complete_edge_bill (slots : Finset C) (E : C → Finset V) (bulk : ℝ)
    {p : ℝ} (hsource : ∀ v, (frozenEndpointCount slots E v : ℝ) / R.degree v ≤ 5 * p)
    (v w : V) :
    (∑ c ∈ slots, endpointTariff R (E c) bulk v w) ≤ 320 * p + slots.card * bulk := by
  rw [sum_endpointTariff]
  linarith [hsource v, hsource w]

/-- Complete conditional consumer in the original reference gauge. It
constructs a positive-support whole host history from local geometric laws
and their pre-HP envelopes. It neither assumes nor returns a conditioned
local law, and it does NOT assert existence of those local laws. -/
theorem exists_complete_host_of_frozen_source
    {gamma g p bulk : ℝ} (hg : 0 < gamma) (hgap : HasGap R gamma)
    (hg0 : 0 < g) (hgg : 2 * g ≤ gamma) (hp : 0 ≤ p) (hb : 0 ≤ bulk)
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (J : (n : ℕ) → History Ω n → Ω → SimpleGraph V)
    (T : (n : ℕ) → History Ω n → Finset V) (E : ℕ → Finset V) (n : ℕ)
    (hterminal : ∀ j < n, ∀ h, T j h ⊆ E j)
    (hsource : ∀ v, (frozenEndpointCount (Finset.range n) E v : ℝ) / R.degree v ≤ 5 * p)
    (hdegree : ∀ j < n, ∀ h,
      Loewner (stoppedSum (fun k q ω => whitenedLaplacian R hg hgap (J k q ω))
        ((1 / 8 : ℝ) • 1) j h) ((1 / 8 : ℝ) • 1) →
      ∀ ω v, (J j h ω).degree v ≤ 2)
    (hsub : ∀ j < n, ∀ h,
      Loewner (stoppedSum (fun k q ω => whitenedLaplacian R hg hgap (J k q ω))
        ((1 / 8 : ℝ) • 1) j h) ((1 / 8 : ℝ) • 1) →
      ∀ ω, 0 < (K j h).weight ω → J j h ω ≤ R)
    (hlocal : ∀ j < n, ∀ h,
      Loewner (stoppedSum (fun k q ω => whitenedLaplacian R hg hgap (J k q ω))
        ((1 / 8 : ℝ) • 1) j h) ((1 / 8 : ℝ) • 1) →
      ∀ v w, R.Adj v w → (K j h).prob (fun ω => (J j h ω).Adj v w) ≤
        endpointTariff R (T j h) bulk v w)
    (hsmall : 320 * p + n * bulk < (1 / (2 ^ 14) : ℝ))
    (hbudget : (Fintype.card V : ℝ) * StarWindowMask.Psi n (2 / g) (1 / 16) < 1 / 16) :
    ∃ h : History Ω n, 0 < (StarWindowMatrix.historyLaw K n).weight h ∧
      CompleteVisit (fun j q ω => whitenedLaplacian R hg hgap (J j q ω)) ((1 / 8 : ℝ) • 1) n h ∧
      Loewner (partialSum (fun j q ω => whitenedLaplacian R hg hgap (J j q ω)) n h)
        ((320 * p + n * bulk + 1 / 16) • 1) := by
  apply exists_complete_host K _ hg0 n
  · intro j hj h _ ω
    exact connector_psd (J j h ω) R hg hgap
  · intro j hj h hh ω
    exact connector_window_risk (J j h ω) R hg hgap (hdegree j hj h hh ω) hg0 hgg
  · intro h
    apply graph_stopped_compensator_le R hg hgap K J ((1 / 8 : ℝ) • 1)
      (fun j => endpointTariff R (E j) bulk) n
      (fun j _ v w _ => endpointTariff_nonneg R (E j) hb v w) hsub
    · intro j hj q hq v w hvw
      exact (hlocal j hj q hq v w hvw).trans (endpointTariff_mono R (hterminal j hj q) bulk v w)
    · positivity
    · intro v w _
      simpa only [Finset.card_range] using complete_edge_bill R (Finset.range n) E bulk hsource v w
  · exact hsmall
  · exact hbudget
end StarWindowSweep
