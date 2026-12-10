import Submission.StarWindowColorPhysical

/-!
# Constructed LSMW whole-path color law and deterministic coloring

The inputs are literal scalar sample tests, actual returned endpoint counts,
and the numerical degree tests supplied by the independently punctured
references. No whole-vertex occurrence bound, coloring existence, complete
endpoint-source inequality, or routing conclusion is an input. Those physical
counts are discharged before the uniform finite-history color kernel is used.

Each source-private block has EXACTLY `16*m_i` labels, the shared block `q`.
The probabilities concern the actual conditional kernel at EVERY color
history, including histories with zero probability. The final deterministic
proper coloring is extracted from positive support of that SAME law.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowColor
open StarWindowAtom StarWindowReturn StarWindowFiniteKernel StarWindowSource
variable {V H : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
variable {G : SimpleGraph V} {A S X : Finset V} {home : V → Option H}
variable {B : Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home)}
variable {n : ℕ} (F : Frozen B.partition home (Fin n))

/-- Only the primitive, checkable scalar/reference tests. `dH,dR` are the
actual degree interface to the puncture owner; returned receivers must use
`h/4`, not the low helper minimum. This structure assumes NO physical count
conclusion or coloring. -/
structure Tests (p t s load d0 h : ℝ) (q : ℕ) (dH dR : V → ℝ) : Prop where
  selected_anchors : S ⊆ A
  selected_hosted : ∀ v ∈ S, ∃ j, home v = some j
  p_nonneg : 0 ≤ p
  p_small : p ≤ (2 : ℝ) ^ (-40 : ℤ)
  s_nonneg : 0 ≤ s
  t_nonneg : 0 ≤ t
  load_nonneg : 0 ≤ load
  d0_pos : 0 < d0
  h_pos : 0 < h
  q_pos : 0 < q
  t_order : ∀ j, t ≤ hostOrder home j
  external_exposure : ∀ v ∈ S, ((externalRow G home v).card : ℝ) ≤ t
  internal_scalar : ∀ v, (selectedCount S (internalRow G home v) : ℝ) ≤ 2 * p * dH v + s
  external_scalar : ∀ v ∉ X, (selectedCount S (externalAnchors G A home v) : ℝ) ≤ 2 * p * q + s
  normal_load : ∀ v ∈ A, (F.returnedCount F.sharedList v : ℝ) ≤ load
  exceptional_load : ∀ v ∈ A, (F.returnedCount F.exceptionalList v : ℝ) ≤ load
  reference_degrees : ∀ j v, home v = some j → v ∉ S →
    0 < dR v ∧ dH v ≤ 2 * dR v ∧ d0 / 2 ≤ dR v ∧
      (v ∈ A → h / 4 ≤ dR v) ∧ dR v ≤ hostOrder home j
  source_gate : 2 * s / d0 + 8 * load / h ≤ p
  shared_gate : (t + load + s) / q ≤ (2 : ℝ) ^ (-18 : ℤ)

def lengthBudget : Option H → ℕ
  | none => 6
  | some _ => 5

def occurrenceBudget (p t s load : ℝ) (q : ℕ) : Option H → ℝ
  | none => t + 2 * p * q + s + load
  | some j => hostOrder home j

variable {F} {p t s load d0 h : ℝ} {q : ℕ} {dH dR : V → ℝ}
variable (Q : Geometry G A S X home B F) (T : Tests (A := A) F p t s load d0 h q dH dR)

namespace Tests
include Q T
lemma endpoint_bound (j : H) (v : V) (hv : home v = some j) :
    F.endpointCount Finset.univ v ≤ hostOrder home j := by
  by_cases hs : v ∈ S
  · have hz : F.endpointCount Finset.univ v = 0 := by
      unfold Frozen.endpointCount
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact Finset.disjoint_left.mp (F.endpoints_unselected i) (Finset.mem_filter.mp hi).2 hs
    rw [hz]
    exact Nat.zero_le _
  · obtain ⟨hpos, hhalf, hmin, hanchor, horder⟩ := T.reference_degrees j v hv hs
    have hb := F.complete_endpoint_tariff Q T.p_nonneg T.s_nonneg T.load_nonneg T.d0_pos T.h_pos
      dH dR T.internal_scalar T.normal_load T.exceptional_load T.source_gate v hpos hhalf hmin hanchor
    have hbr : (F.endpointCount Finset.univ v : ℝ) ≤ 5 * p * dR v := (div_le_iff₀ hpos).mp hb
    have hp : 5 * p ≤ 1 := by have hp := T.p_small; norm_num at hp; linarith
    have hfinal : (F.endpointCount Finset.univ v : ℝ) ≤ hostOrder home j :=
      hbr.trans ((mul_le_of_le_one_left hpos.le hp).trans horder)
    exact_mod_cast hfinal

lemma private_occurrence (j : H) (v : V) :
    F.vertexCount (F.privateList j) v ≤ hostOrder home j :=
  F.private_vertex_count Q T.selected_anchors j T.external_exposure (T.t_order j) (T.endpoint_bound Q j) v

lemma shared_occurrence (v : V) :
    (F.vertexCount F.sharedList v : ℝ) ≤ t + 2 * p * q + s + load :=
  F.shared_vertex_count Q T.selected_anchors T.t_nonneg T.load_nonneg
    (by have hp := T.p_nonneg; have hs := T.s_nonneg; positivity) T.external_exposure T.external_scalar T.normal_load v

omit Q in
lemma occurrence_nonneg (b : Option H) : 0 ≤ occurrenceBudget (home := home) p t s load q b := by
  cases b <;> simp only [occurrenceBudget]
  · have hp := T.p_nonneg; have ht := T.t_nonneg; have hs := T.s_nonneg; have hB := T.load_nonneg
    positivity
  · exact Nat.cast_nonneg _

lemma path_length (i : Fin n) : (F.paths i).support.card ≤ lengthBudget (F.block i) := by
  cases hb : F.block i with
  | none => simpa [lengthBudget] using F.support_card_le_six i
  | some j =>
    exact F.private_path_length Q (j := j) (by simp [Frozen.privateList, hb])

lemma block_occurrence (b : Option H) (v : V) :
    (blockOccurrence F.paths F.block b v : ℝ) ≤ occurrenceBudget (home := home) p t s load q b := by
  cases b with
  | none =>
    have he : blockOccurrence F.paths F.block none v = F.vertexCount F.sharedList v := by
      unfold blockOccurrence Frozen.vertexCount Frozen.sharedList
      congr 1
      ext i
      simp [F.block_none_iff T.selected_hosted]
    rw [he]
    exact T.shared_occurrence Q v
  | some j =>
    have he : blockOccurrence F.paths F.block (some j) v = F.vertexCount (F.privateList j) v := by
      unfold blockOccurrence Frozen.vertexCount Frozen.privateList
      congr 1
      ext i
      simp
    rw [he]
    change _ ≤ (hostOrder home j : ℝ)
    exact_mod_cast T.private_occurrence Q j v

lemma half_palette (i : Fin n) :
    (lengthBudget (F.block i) : ℝ) * occurrenceBudget (home := home) p t s load q (F.block i) <
      ((palette (hostOrder home) q (F.block i)).card : ℝ) / 2 := by
  cases hb : F.block i with
  | none =>
    simp only [lengthBudget, occurrenceBudget, palette, sharedPalette_card, Nat.cast_ofNat]
    exact shared_half_gate (by exact_mod_cast T.q_pos) T.p_small T.shared_gate
  | some j =>
    have hi : i ∈ F.privateList j := by simp [Frozen.privateList, hb]
    have hh := (F.private_kind Q hi).2
    have hm : 0 < hostOrder home j := Finset.card_pos.mpr
      ⟨(F.atom i).val.source false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩⟩
    simp only [lengthBudget, occurrenceBudget, palette, privatePalette_card, Nat.cast_mul, Nat.cast_ofNat]
    exact private_half_gate hm
end Tests

variable (F)
/-- Concrete fallback is a real shared label. It is never used on the intended
run, since the actual available set has strictly more than half its palette. -/
def lsmwKernel (q : ℕ) (hq : 0 < q) : (t : ℕ) → History (Label (hostOrder home) q) t →
    FiniteLaw.Distribution (Label (hostOrder home) q) :=
  kernel F.paths F.block (palette (hostOrder home) q) (Sum.inr ⟨0, hq⟩)

variable {F}
include Q T
/-- Uniform conditional bound at EVERY actual earlier-color history. -/
theorem lsmw_specified_color (i : Fin n) (past : History (Label (hostOrder home) q) i.val)
    (c : Label (hostOrder home) q) :
    (lsmwKernel F q T.q_pos i.val past).weight c ≤ 2 / (palette (hostOrder home) q (F.block i)).card :=
  kernel_color_bound F.paths F.block (palette (hostOrder home) q) (Sum.inr ⟨0, T.q_pos⟩)
    lengthBudget (occurrenceBudget (home := home) p t s load q) (T.occurrence_nonneg)
    (T.path_length Q) (T.block_occurrence Q) (T.half_palette Q) i past c

/-- Exact audited private tariff, attached to this atom's OWN source host. -/
theorem lsmw_private_color (j : H) (i : Fin n) (hi : i ∈ F.privateList j)
    (past : History (Label (hostOrder home) q) i.val) (c : Label (hostOrder home) q) :
    (lsmwKernel F q T.q_pos i.val past).weight c ≤ 1 / (8 * (hostOrder home j : ℝ)) := by
  have hb := lsmw_specified_color Q T i past c
  rw [(Finset.mem_filter.mp hi).2] at hb
  simp only [palette, privatePalette_card, Nat.cast_mul, Nat.cast_ofNat] at hb
  calc
    _ ≤ 2 / (16 * (hostOrder home j : ℝ)) := hb
    _ = 1 / (8 * (hostOrder home j : ℝ)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- Exact shared tariff; OLD ports are still included in every conflict test. -/
theorem lsmw_shared_color (i : Fin n) (hi : i ∈ F.sharedList)
    (past : History (Label (hostOrder home) q) i.val) (c : Label (hostOrder home) q) :
    (lsmwKernel F q T.q_pos i.val past).weight c ≤ 2 / (q : ℝ) := by
  have hb := lsmw_specified_color Q T i past c
  have hh : F.block i = none := (F.block_none_iff T.selected_hosted i).mpr (Finset.mem_filter.mp hi).2
  simpa [hh, palette] using hb

/-- The constructed law is proper on complete physical paths, not merely on
endpoints. This is also the single law exported for the mask owner. -/
theorem lsmw_history_proper (c : History (Label (hostOrder home) q) n)
    (hc : 0 < (historyLaw (lsmwKernel F q T.q_pos) n).weight c) : Proper F.paths c :=
  history_proper F.paths F.block (palette (hostOrder home) q) (Sum.inr ⟨0, T.q_pos⟩)
    lengthBudget (occurrenceBudget (home := home) p t s load q) T.occurrence_nonneg
    (T.path_length Q) (T.block_occurrence Q) (T.half_palette Q) (palettes_disjoint _ _) c hc

/-- Deterministic physical coloring is constructed from the actual normalized
law; it is not an input field. Private palette accounting is `private_bill`. -/
theorem exists_lsmw_coloring : ∃ c : Fin n → Label (hostOrder home) q,
    Proper F.paths c ∧ ∀ i, c i ∈ palette (hostOrder home) q (F.block i) :=
  exists_proper_coloring F.paths F.block (palette (hostOrder home) q) (Sum.inr ⟨0, T.q_pos⟩)
    lengthBudget (occurrenceBudget (home := home) p t s load q) T.occurrence_nonneg
    (T.path_length Q) (T.block_occurrence Q) (T.half_palette Q) (palettes_disjoint _ _)
end StarWindowColor
