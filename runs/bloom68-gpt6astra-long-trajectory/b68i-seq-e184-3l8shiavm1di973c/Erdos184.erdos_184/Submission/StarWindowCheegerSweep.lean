import Submission.StarWindowGap

/-!
# Finite cardinal-cut sweep inequality

An elementary finite coarea proof: subtract the least positive level, and
induct on the size of the positive support. Thus every layer is an actual
finite level set. No integral, eigenvalue assumption, or spectral oracle is
used. `variation` counts directed edges twice; `boundarySize` counts a cut once.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators
noncomputable section

namespace StarWindow

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of actual edges from a shore to its complement, each counted once. -/
def boundarySize (S : Finset V) : ℕ := (G.interedges S Sᶜ).card

/-- Cardinal edge expansion on the smaller shores. -/
def CardExpansion (a : ℝ) : Prop :=
  ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → a * (S.card : ℝ) ≤ boundarySize G S

/-- Directed total variation (twice the undirected total variation). -/
def variation (f : V → ℝ) : ℝ :=
  ∑ v, ∑ w, if G.Adj v w then |f v - f w| else 0

/-- The strictly positive support of a real function on a finite type. -/
def positiveSupport (f : V → ℝ) : Finset V := Finset.univ.filter fun v => 0 < f v

@[simp] lemma mem_positiveSupport (f : V → ℝ) (v : V) :
    v ∈ positiveSupport f ↔ 0 < f v := by
  classical
  simp [positiveSupport]

lemma boundarySize_eq_sum (S : Finset V) :
    (boundarySize G S : ℝ) =
      ∑ v, ∑ w, if G.Adj v w ∧ v ∈ S ∧ w ∉ S then (1 : ℝ) else 0 := by
  classical
  have hs : G.interedges S Sᶜ = Finset.univ.filter
      (fun e : V × V => G.Adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∉ S) := by
    ext e
    simp only [SimpleGraph.interedges, Rel.mem_interedges_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_compl]
    tauto
  rw [boundarySize, hs, ← Finset.sum_boole, Fintype.sum_prod_type]


lemma variation_nonneg (f : V → ℝ) : 0 ≤ variation G f := by
  apply Finset.sum_nonneg
  intro v _
  apply Finset.sum_nonneg
  intro w _
  split_ifs <;> positivity

lemma variation_zero : variation G (fun _ => 0) = 0 := by simp [variation]

/-- One exact level-set telescoping step. -/
lemma variation_subtract_level (f : V → ℝ) (S : Finset V) (c : ℝ)
    (hc : 0 ≤ c) (hin : ∀ v ∈ S, c ≤ f v) (hout : ∀ v ∉ S, f v = 0) :
    variation G f = variation G (fun v => if v ∈ S then f v - c else 0) +
      2 * c * (boundarySize G S : ℝ) := by
  classical
  have point (v w : V) :
      (if G.Adj v w then |f v - f w| else 0) =
        (if G.Adj v w then
          |(if v ∈ S then f v - c else 0) - (if w ∈ S then f w - c else 0)| else 0) +
        c * (if G.Adj v w ∧ v ∈ S ∧ w ∉ S then 1 else 0) +
        c * (if G.Adj w v ∧ w ∈ S ∧ v ∉ S then 1 else 0) := by
    by_cases ha : G.Adj v w
    · have har := ha.symm
      by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
      · simp only [ha, har, hv, hw, not_true_eq_false, and_false, if_true, if_false,
          mul_zero, add_zero]
        congr 1
        ring
      · have hfv := hin v hv
        simp [ha, har, hv, hw, hout w hw, abs_of_nonneg (by linarith : 0 ≤ f v),
          abs_of_nonneg (sub_nonneg.mpr hfv)]
      · have hfw := hin w hw
        simp [ha, har, hv, hw, hout v hv, abs_of_nonneg (by linarith : 0 ≤ f w),
          abs_of_nonpos (sub_nonpos.mpr hfw)]
      · simp [ha, har, hv, hw, hout v hv, hout w hw]
    · have har : ¬G.Adj w v := fun h => ha h.symm
      simp [ha, har]
  unfold variation
  simp_rw [point, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← boundarySize_eq_sum]
  have hs : (∑ v, ∑ w, if G.Adj w v ∧ w ∈ S ∧ v ∉ S then (1 : ℝ) else 0) =
      (boundarySize G S : ℝ) := by rw [Finset.sum_comm, ← boundarySize_eq_sum]
  rw [hs]
  ring

/-- Finite coarea/sweep inequality for a nonnegative function supported on a smaller shore.
The proof removes one least positive level at a time; the support strictly decreases. -/
theorem sweep_le_variation {a : ℝ} (hexp : CardExpansion G a)
    (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    (hsmall : 2 * (positiveSupport f).card ≤ Fintype.card V) :
    2 * a * (∑ v, f v) ≤ variation G f := by
  classical
  suffices aux : ∀ n : ℕ, ∀ f : V → ℝ, (positiveSupport f).card = n →
      (∀ v, 0 ≤ f v) → 2 * (positiveSupport f).card ≤ Fintype.card V →
      2 * a * (∑ v, f v) ≤ variation G f by
    exact aux _ f rfl hf hsmall
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hn hf hsmall
    by_cases he : (positiveSupport f).Nonempty
    · obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (positiveSupport f) f he
      let S := positiveSupport f
      let c := f v
      have hc : 0 < c := (mem_positiveSupport f v).mp hv
      have hin : ∀ w ∈ S, c ≤ f w := hmin
      have hout : ∀ w ∉ S, f w = 0 := by
        intro w hw
        exact le_antisymm (le_of_not_gt (by simpa [S] using hw)) (hf w)
      let g : V → ℝ := fun w => if w ∈ S then f w - c else 0
      have hg : ∀ w, 0 ≤ g w := by
        intro w
        dsimp [g]
        split_ifs with hw
        · exact sub_nonneg.mpr (hin w hw)
        · rfl
      have hsub : positiveSupport g ⊆ S := by
        intro w hw
        by_contra hn
        have : 0 < g w := (mem_positiveSupport g w).mp hw
        simp [g, hn] at this
      have hstrict : (positiveSupport g).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
        intro heq
        have : v ∈ positiveSupport g := heq.symm ▸ hv
        simpa [g, S, hv, c] using this
      have hsmallg : 2 * (positiveSupport g).card ≤ Fintype.card V :=
        (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hsmall
      have hrec := ih _ hstrict g rfl hg hsmallg
      have hsum : (∑ w, f w) = (∑ w, g w) + c * (S.card : ℝ) := by
        have hp (w : V) : f w = g w + if w ∈ S then c else 0 := by
          by_cases hw : w ∈ S
          · simp [g, hw]
          · simp [g, hw, hout w hw]
        simp_rw [hp, Finset.sum_add_distrib]
        simp [mul_comm]
      have hb := mul_le_mul_of_nonneg_left (hexp S hsmall) (by positivity : 0 ≤ 2 * c)
      rw [variation_subtract_level G f S c hc.le hin hout, hsum]
      dsimp [g] at hrec
      nlinarith
    · have hz : f = fun _ => 0 := by
        funext v
        have hv : ¬0 < f v := fun h => he ⟨v, (mem_positiveSupport f v).mpr h⟩
        exact le_antisymm (le_of_not_gt hv) (hf v)
      rw [hz, variation_zero]
      simp

end StarWindow
