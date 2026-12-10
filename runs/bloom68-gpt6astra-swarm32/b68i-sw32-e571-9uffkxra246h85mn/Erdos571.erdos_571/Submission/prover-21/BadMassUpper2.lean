import Submission.GoodPathSegments24
import Submission.HeavyPair29
import Submission.BadPathReservoir6

/-!
# From local heavy-path forcing to negligible bad-path mass

The current threshold is chosen only after the shorter thresholds have been
fixed.  The fixed size of the first reservoir side precedes the choice of its
density coefficient; this quantifier order is essential.
-/

namespace Erdos571.BadMassUpper2

open Finset GoodPaths24 PathPacking24 HeavyPair29

universe u v

open scoped Classical in
/-- Fixed-reservoir-size local forcing. The size `R` is fixed before `η`,
while the packing and degree cutoffs may depend on `η`. -/
def LocalForcing {W : Type v} (H : SimpleGraph W) (j R : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ m D₀ : ℕ,
    ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (D : ℕ), D₀ ≤ D → (∀ x, G.degree x ≤ D) →
      ∀ (x : V) (A B : Finset V), (A : Set V) ⊆ G.neighborSet x →
        A.card = R → η * (D : ℝ) ^ (j - 1) ≤ (B.card : ℝ) →
        (∀ a ∈ A, ∀ b ∈ B, PackedPair G j m a b) → H.IsContained G

/-- A bound using only the thresholds strictly below `j`. -/
def splitBound (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Icc 1 (j - 1), f i * f (j - i)

theorem splitBound_congr {f g : ℕ → ℕ} {j : ℕ}
    (hfg : ∀ i < j, f i = g i) : splitBound f j = splitBound g j := by
  unfold splitBound
  apply sum_congr rfl
  intro i hi
  obtain ⟨hi0, hij⟩ := mem_Icc.mp hi
  rw [hfg i (by omega), hfg (j - i) (by omega)]

theorem product_le_splitBound (f : ℕ → ℕ) {j : ℕ}
    (i : Fin (j + 1)) (hi : i ∈ internalIndices j) :
    f i.val * f (j - i.val) ≤ splitBound f j := by
  obtain ⟨hi0, hij⟩ := mem_internalIndices.mp hi
  unfold splitBound
  apply single_le_sum (f := fun i : ℕ => f i * f (j - i)) (fun _ _ => Nat.zero_le _)
  exact mem_Icc.mpr ⟨hi0, by omega⟩

/-- A sufficient current cutoff for a prescribed internally-disjoint packing. -/
def packingCutoff (f : ℕ → ℕ) (j m : ℕ) : ℕ :=
  max (f (j - 1)) ((j - 1) * (m - 1) * ((j - 1) * splitBound f j))

theorem previous_le_packingCutoff (f : ℕ → ℕ) (j m : ℕ) :
    f (j - 1) ≤ packingCutoff f j m := le_max_left _ _

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every bad endpoint pair is heavily packed once the current cutoff exceeds
`packingCutoff`; later thresholds are completely irrelevant. -/
theorem packed_of_bad (G : SimpleGraph V) (f g : ℕ → ℕ) {j m : ℕ}
    (hj : 2 ≤ j) (hfg : ∀ i < j, f i = g i)
    (hcut : packingCutoff f j m ≤ g j)
    {p : Fin (j + 1) → V} (hp : p ∈ badAdmissibleSequences G g j) :
    PackedPair G j m (p 0) (p (Fin.last j)) := by
  classical
  obtain ⟨hpA, hpB⟩ := mem_badAdmissibleSequences.mp hp
  have hprod : ∀ i : Fin (j + 1), i ∈ internalIndices j →
      g i.val * g (j - i.val) ≤ splitBound f j := by
    intro i hi
    rw [splitBound_congr hfg]
    exact product_le_splitBound g i hi
  have hthreshold : (j - 1) * (m - 1) * ((j - 1) * splitBound f j) ≤ g j :=
    (le_max_right _ _).trans hcut
  exact packedPair_of_bad_admissible G g hj hpA hpB hprod hthreshold

end Finite
open scoped Classical in
/-- Uniform bad-mass bound after choosing the current cutoff. The conclusion is
stable under every change of the future thresholds and under increasing the
current cutoff. No monotonicity assumption on the history is required. -/
theorem exists_threshold {W : Type v} (H : SimpleGraph W) {j R : ℕ}
    (hj : 2 ≤ j) (hforce : LocalForcing.{u, v} H j R)
    (f : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, f (j - 1) ≤ M ∧ ∃ D₀ : ℕ, 1 ≤ D₀ ∧
      ∀ g : ℕ → ℕ, (∀ i < j, f i = g i) → M ≤ g j →
      ∀ (V : Type u) [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) (D : ℕ), D₀ ≤ D → (∀ x, G.degree x ≤ D) →
        H.Free G → ((badAdmissibleSequences G g j).card : ℝ) ≤
          ε * (Fintype.card V : ℝ) * (D : ℝ) ^ j := by
  classical
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  obtain ⟨γ, hγ, D₁, hD₁, hres⟩ :=
    BadPathReservoir6.exists_uniform_bad_reservoir.{u}
      j R (f (j - 1)) ε' hj hε' (min_le_right _ _)
  obtain ⟨m, D₂, hforcing⟩ := hforce γ hγ
  refine ⟨packingCutoff f j m, previous_le_packingCutoff f j m,
    max D₁ D₂, hD₁.trans (le_max_left _ _), ?_⟩
  intro g hfg hcut V _ _ G D hD hdeg hfree
  by_contra hbad
  have hlarge : ε * (Fintype.card V : ℝ) * (D : ℝ) ^ j <
      ((badAdmissibleSequences G g j).card : ℝ) := lt_of_not_ge hbad
  have hne : (badAdmissibleSequences G g j).Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < (badAdmissibleSequences G g j).card :=
      lt_of_le_of_lt (by positivity) hlarge
    exact_mod_cast hpos
  have hmass : ε' * (Fintype.card V : ℝ) * (D : ℝ) ^ j ≤
      ((badAdmissibleSequences G g j).card : ℝ) := by
    apply le_trans ?_ hlarge.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left ε 1) (by positivity)) (by positivity)
  have hprev : g (j - 1) ≤ f (j - 1) := (hfg (j - 1) (by omega)).symm.le
  have hmax : G.maxDegree ≤ D := G.maxDegree_le_of_forall_degree_le D hdeg
  obtain ⟨x, A, hAN, B, _hBreach, hAc, hBc, hAB, _hdisj, _hx⟩ :=
    hres V G g hprev D ((le_max_left D₁ D₂).trans hD) hmax
      (badAdmissibleSequences G g j) (fun _ hp => hp) hne hmass
      (PackedPair G j m) (fun _ hp => packed_of_bad G f g hj hfg hcut hp)
  apply hfree
  apply hforcing V G D ((le_max_right D₁ D₂).trans hD) hdeg x A B ?_ hAc hBc hAB
  intro a ha
  exact (G.mem_neighborFinset x a).mp (hAN ha)

open scoped Classical in
/-- Stage interface for finite-history threshold recursion, using a single
`Function.update` at the current length. -/
theorem exists_update_threshold {W : Type v} (H : SimpleGraph W) {j R : ℕ}
    (hj : 2 ≤ j) (hforce : LocalForcing.{u, v} H j R)
    (f : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, f (j - 1) ≤ M ∧ ∃ D₀ : ℕ, 1 ≤ D₀ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) (D : ℕ), D₀ ≤ D → (∀ x, G.degree x ≤ D) →
        H.Free G → ((badAdmissibleSequences G (Function.update f j M) j).card : ℝ) ≤
          ε * (Fintype.card V : ℝ) * (D : ℝ) ^ j := by
  classical
  obtain ⟨M, hM, D₀, hD₀, hbound⟩ := exists_threshold H hj hforce f hε
  refine ⟨M, hM, D₀, hD₀, ?_⟩
  apply hbound (Function.update f j M)
  · intro i hi
    simp only [Function.update_of_ne (ne_of_lt hi)]
  · simp only [Function.update_self, le_refl]

open scoped Classical in
/-- `Fin N` specialization, with the constants chosen before the host size. -/
theorem exists_update_threshold_fin {W : Type v} (H : SimpleGraph W) {j R : ℕ}
    (hj : 2 ≤ j) (hforce : LocalForcing.{0, v} H j R)
    (f : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, f (j - 1) ≤ M ∧ ∃ D₀ : ℕ, 1 ≤ D₀ ∧
      ∀ (N D : ℕ), D₀ ≤ D → ∀ G : SimpleGraph (Fin N),
        (∀ x, G.degree x ≤ D) → H.Free G →
        ((badAdmissibleSequences G (Function.update f j M) j).card : ℝ) ≤
          ε * (N : ℝ) * (D : ℝ) ^ j := by
  classical
  obtain ⟨M, hM, D₀, hD₀, hbound⟩ := exists_update_threshold H hj hforce f hε
  refine ⟨M, hM, D₀, hD₀, ?_⟩
  intro N D hD G hdeg hfree
  simpa only [Fintype.card_fin] using hbound (Fin N) G D hD hdeg hfree

end Erdos571.BadMassUpper2
