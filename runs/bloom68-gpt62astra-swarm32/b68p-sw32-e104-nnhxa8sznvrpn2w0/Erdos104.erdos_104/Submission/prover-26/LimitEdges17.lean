import Submission.LimitWindow17

/-! # Successor tails, absence of cycles, and preservation of finite jump intensity

A bound on the mean (not the maximum) Manhattan length rules out escape of the edges
under weak convergence. For backward edges, use exact translation invariance. -/

open MeasureTheory Filter Set Topology TopologicalSpace Finset
open scoped ENNReal

namespace Erdos104.Stationary

abbrev Jump := Palm.Rank.Jump
abbrev jlen (e : Jump) : ℕ := Palm.taxiLength e.2.1.val

/-- A finite box of candidate adjacent slots in the root frame. -/
def nearSlots (k : ℕ) : Finset Slot :=
  (Finset.Icc (-(k:ℤ)) k ×ˢ Finset.Icc (-(k:ℤ)) k) ×ˢ (univ : Finset Role)

lemma mem_nearSlots_of_le {k : ℕ} {a : Slot} (h : Palm.taxiLength a.1 ≤ k) : a ∈ nearSlots k := by
  simp only [nearSlots, mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  unfold Palm.taxiLength at h
  omega

def directed (rev : Bool) (x : Code) (i : Role) (a : Slot) : Prop :=
  if rev then Next x a (0,i) else Next x (0,i) a

lemma clopen_directed (rev : Bool) (i : Role) (a : Slot) : IsClopen {x | directed rev x i a} := by
  cases rev <;> exact clopen_next ..

/-- Source-frame event of an edge tile, or its target-frame translate. -/
def edgeFrame (rev : Bool) (e : Jump) : Set Code :=
  if rev then {x | Next x (-e.2.1.val,e.1) (0,e.2.2)} else Palm.Rank.jumps.event e

lemma clopen_edgeFrame (rev : Bool) (e : Jump) : IsClopen (edgeFrame rev e) := by
  cases rev <;> exact clopen_next ..

lemma measure_edgeFrame {μ : Measure Code} (hμ : ∀ u, MeasurePreserving (shift u) μ μ)
    (rev : Bool) (e : Jump) : μ (edgeFrame rev e) = μ (Palm.Rank.jumps.event e) := by
  cases rev with
  | false => rfl
  | true =>
    have he : edgeFrame true e = shift (-(Palm.Rank.jumps.disp e)) ⁻¹' Palm.Rank.jumps.event e :=
      Set.ext fun x => (Palm.Rank.backward_event x e).symm
    rw [he]; exact (hμ _).measure_preimage (Palm.Rank.measurable_jumps _).nullMeasurableSet

/-- Marked but no edge visible in the given finite box. -/
def noNear (rev : Bool) (i : Role) (k : ℕ) : Set Code :=
  {x | Marked x 0 ∧ ∀ a ∈ nearSlots k, ¬directed rev x i a}

lemma clopen_noNear (rev : Bool) (i : Role) (k : ℕ) : IsClopen (noNear rev i k) := by
  refine (clopen_marked 0).inter ?_
  have he : {x | ∀ a ∈ nearSlots k, ¬directed rev x i a} = ⋂ a ∈ nearSlots k, {x | directed rev x i a}ᶜ := by
    ext x; simp
  change IsClopen {x | ∀ a ∈ nearSlots k, ¬directed rev x i a}
  rw [he]; exact isClopen_biInter_finset (fun _ _ => (clopen_directed ..).compl)

private theorem taxi_neg (d : Grid) : Palm.taxiLength (-d) = Palm.taxiLength d := by simp [Palm.taxiLength]

/-- A missed finite successor/predecessor must have large true length, not just large
residue in the torus. -/
lemma finite_noNear {m : ℕ} [NeZero m] (A : FiniteArray m) (r : Torus m) (rev : Bool)
    (i : Role) (k : ℕ) (h : A.code r ∈ noNear rev i k) :
    ∃ e : Jump, k ≤ jlen e ∧ A.code r ∈ edgeFrame rev e := by
  obtain ⟨hm,ha⟩ := h
  cases rev with
  | false =>
    obtain ⟨a,hn⟩ := ((A.existsUnique_succ (a := (0,i)) hm).exists)
    have hnot : ¬Palm.taxiLength a.1 ≤ k := fun he => ha _ (mem_nearSlots_of_le he) hn
    have h0 : a.1 ≠ 0 := by intro h0; simp [h0, Palm.taxiLength] at hnot
    exact ⟨(i,⟨_,h0⟩,a.2),(Nat.lt_of_not_ge hnot).le,hn⟩
  | true =>
    obtain ⟨a,hn⟩ := ((A.existsUnique_pred (b := (0,i)) hm).exists)
    have hnot : ¬Palm.taxiLength a.1 ≤ k := fun he => ha _ (mem_nearSlots_of_le he) hn
    have h0 : a.1 ≠ 0 := by intro h0; simp [h0, Palm.taxiLength] at hnot
    refine ⟨(a.2,⟨-a.1, neg_ne_zero.2 h0⟩,i),?_,?_⟩
    · change k ≤ Palm.taxiLength (-a.1); simpa only [taxi_neg] using (Nat.lt_of_not_ge hnot).le
    · change Next _ (- -a.1,a.2) _; simpa only [neg_neg] using hn

lemma empirical_mono_of_forall {ι X : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (f : ι → X) {S T : Set X} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : ∀ i, f i ∈ S → f i ∈ T) : (empirical f : Measure X) S ≤ (empirical f : Measure X) T := by
  simp only [empirical_apply f hS, empirical_apply f hT]
  gcongr
  exact Nat.card_le_card_of_injective (fun a : {j // f j ∈ S} => (⟨a.val,h _ a.property⟩ : {j // f j ∈ T}))
    (fun _ _ he => Subtype.ext (congrArg (fun a : {j // f j ∈ T} => a.val) he))

/-- Markov's bound for either orientation at finite stages. -/
theorem noNear_mul_le {m : ℕ} [NeZero m] (A : FiniteArray m) (rev : Bool) (i : Role) (k : ℕ) :
    (k : ℝ≥0∞) * (A.law : Measure Code) (noNear rev i k) ≤ Palm.Rank.jumpCost (A.law : Measure Code) := by
  let L := {e : Jump // k ≤ jlen e}
  let S (e : L) := edgeFrame rev e.val
  have hm : (A.law : Measure Code) (noNear rev i k) ≤ (A.law : Measure Code) (⋃ e : L, S e) := by
    refine empirical_mono_of_forall (S := noNear rev i k) (T := ⋃ e : L, S e) A.code
      (clopen_noNear rev i k).isOpen.measurableSet
      (MeasurableSet.iUnion (fun e : L => (clopen_edgeFrame rev e.val).isOpen.measurableSet)) ?_
    intro r hr
    obtain ⟨e,hk,he⟩ := finite_noNear A r rev i k hr
    exact mem_iUnion.2 ⟨⟨e,hk⟩, he⟩
  calc
    _ ≤ (k : ℝ≥0∞) * ∑' e : L, (A.law : Measure Code) (S e) := by
      exact mul_le_mul_right (hm.trans (measure_iUnion_le S)) _
    _ = ∑' e : L, (k : ℝ≥0∞) * (A.law : Measure Code) (S e) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' e : L, (jlen e.val : ℝ≥0∞) * (A.law : Measure Code) (Palm.Rank.jumps.event e.val) := by
      apply ENNReal.tsum_le_tsum
      intro e; dsimp only [S]; rw [measure_edgeFrame A.law_invariant]; gcongr; exact e.property
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun e : Jump => (jlen e : ℝ≥0∞) * (A.law : Measure Code) (Palm.Rank.jumps.event e))

/-- Lower semicontinuity of the first moment via all finite weighted cylinders. -/
theorem jumpCost_le_of_tendsto {μs : ℕ → ProbabilityMeasure Code} {μ : ProbabilityMeasure Code}
    (hμ : Tendsto μs atTop (𝓝 μ)) {D : ℝ≥0∞} (hD : ∀ᶠ n in atTop, Palm.Rank.jumpCost (μs n : Measure Code) ≤ D) :
    Palm.Rank.jumpCost (μ : Measure Code) ≤ D := by
  rw [Palm.Rank.jumpCost, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le; intro S
  refine le_of_tendsto (tendsto_finsetSum S (fun e _ =>
    ENNReal.Tendsto.const_mul (a := (jlen e : ℝ≥0∞)) (tendsto_clopen_emeasure hμ (clopen_edgeFrame false e)) (Or.inr (ENNReal.natCast_ne_top _)))) ?_
  filter_upwards [hD] with n hn
  exact (ENNReal.sum_le_tsum S).trans hn

/-- A.e. at the origin all three slots have a finite signed edge of each orientation.
No uniform integrability at infinity is assumed beyond the uniform bound on the means. -/
theorem ae_has_adjacent_zero {m : ℕ → ℕ} [∀ n, NeZero (m n)] (A : ∀ n, FiniteArray (m n))
    {μ : ProbabilityMeasure Code} (hμ : Tendsto (fun n => (A n).law) atTop (𝓝 μ)) {D : ℕ}
    (hD : ∀ᶠ n in atTop, Palm.Rank.jumpCost ((A n).law : Measure Code) ≤ D) (rev : Bool) (i : Role) :
    ∀ᵐ x ∂(μ : Measure Code), Marked x 0 → ∃ a, directed rev x i a := by
  rw [ae_iff]; apply le_antisymm _ zero_le
  let B := {x : Code | ¬(Marked x 0 → ∃ a, directed rev x i a)}
  have hs (k : ℕ) : B ⊆ noNear rev i k := by
    intro x hx; change ¬(Marked x 0 → ∃ a, directed rev x i a) at hx
    obtain ⟨hx,hn⟩ := Classical.not_imp.mp hx
    exact ⟨hx,fun a _ hh => hn ⟨a,hh⟩⟩
  have hk (k : ℕ) : (k:ℝ≥0∞) * (μ : Measure Code) B ≤ D := by
    apply le_trans (mul_le_mul_right (measure_mono (hs k)) (k:ℝ≥0∞))
    apply le_of_tendsto (ENNReal.Tendsto.const_mul (tendsto_clopen_emeasure hμ (clopen_noNear rev i k))
      (a := (k : ℝ≥0∞)) (Or.inr (by simp)))
    filter_upwards [hD] with n hn
    exact (noNear_mul_le _ _ _ _).trans hn
  have he : ∀ᶠ k : ℕ in atTop, (μ : Measure Code) B ≤ (D : ℝ≥0∞) / k := by
    filter_upwards [eventually_ge_atTop 1] with k hpos
    apply (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast Nat.ne_of_gt hpos)) (Or.inl (by simp))).2
    simpa only [mul_comm] using hk k
  have hlim := ENNReal.Tendsto.const_div (a := (D : ℝ≥0∞)) ENNReal.tendsto_nat_nhds_top (Or.inr (by simp))
  change (μ : Measure Code) B ≤ 0
  simpa only [ENNReal.div_top] using (ge_of_tendsto hlim he)

end Erdos104.Stationary
