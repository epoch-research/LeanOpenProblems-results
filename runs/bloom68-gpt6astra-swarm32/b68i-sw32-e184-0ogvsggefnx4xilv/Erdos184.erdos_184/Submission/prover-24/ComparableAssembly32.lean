import Submission.ComparableAssembly32.Preprocess
import Submission.ComparableAbsorption30

/-!
# Actual shared-bank comparable absorption

The local bounded-degree absorber is applied to every actual comparable source
with its exact prior-spoke mask. The sampled reservoir, local source degrees,
and six-bin windows discharge every local supply and scheduling condition.
The result exports the actual spent original edges, a native cycle/edge family,
its exact physical footprint, a lifetime owner quota, and an absolute linear cost.
-/

set_option linter.style.openClassical false
set_option autoImplicit false
open scoped BigOperators Classical
noncomputable section

namespace ComparableAssembly32

open OwnedSpokeScales OwnedDegreeBins GlobalDecomposition26

variable {V : Type*} [Fintype V] [dV : DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {q : ℕ} {O : OwnedOrientation23.Ownership G}
variable {R : OwnedReservoir.Reservoir q O} {J : Finset ℕ} {F : ℕ → SimpleGraph V}

/-- The local absorber's physical bank is exactly the original ownership bank. -/
theorem neighborBank_eq_bank (R : OwnedReservoir.Reservoir q O) (v : V) :
    @ComparableAbsorption30.neighborBank V (fun a b => Classical.propDecidable (a = b))
      v (neighbors R v) = bank R v := by
  rw [bank_eq_image_neighbors]
  unfold ComparableAbsorption30.neighborBank
  ext e
  simp only [Finset.mem_image]

namespace Family

/-- Every actual comparable family has an absorption, with no local-step or
clearing oracle as an input. All phases share the same permanent physical banks. -/
theorem exists_absorption (A : Family R J F) : Nonempty (Absorption R J F) := by
  have hdV : dV = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst dV
  apply A.assemble_of_local
  intro i prior hprior hquota
  let j : ℕ := phaseIndex J i
  have hj : j ∈ J := phaseIndex_mem J i
  have howned : Pairwise (fun u v => Disjoint
      (ComparableAbsorption30.neighborBank u (neighbors R u))
      (ComparableAbsorption30.neighborBank v (neighbors R v))) := by
    intro u v huv
    rw [neighborBank_eq_bank R u, neighborBank_eq_bank R v]
    exact bank_disjoint R huv
  have hFbank : ∀ v, Disjoint (F j).edgeFinset
      (ComparableAbsorption30.neighborBank v (neighbors R v)) := by
    intro v
    rw [neighborBank_eq_bank R v]
    exact (A.outside_banks j hj).mono_right (bank_subset_banks R v)
  have hFprior : Disjoint (F j).edgeFinset prior :=
    (A.outside_banks j hj).mono_right hprior
  have hM : 3 ≤ 2 * threshold j ^ 2 := by
    have ht : 2 ≤ threshold j := OwnedBankScales.two_le_t j
    nlinarith
  have hsupply : ∀ v, 0 < (F j).degree v →
      64 * (2 * threshold j ^ 2) +
        ((prior ∩ ComparableAbsorption30.neighborBank v (neighbors R v)).card +
          (F j).degree v) + 2 ≤ (neighbors R v).card := by
    intro v hv
    rw [neighborBank_eq_bank R v]
    have hs := A.prefix_supply i prior hquota hv
    dsimp only [j] at *
    simpa only [Nat.add_assoc] using hs
  have hterm : ∀ v, 0 < (F j).degree v → neighbors R v ⊆ terminals R j := by
    intro v hv
    exact neighbors_subset_terminals R (A.support_window j hj
      (((F j).degree_pos_iff_mem_support v).mp hv))
  obtain ⟨S, D, hS, _hSF, hSprior, huse, hgood, hpair, hcover, hcount⟩ :=
    ComparableAbsorption30.exists_absorption G (F j) (A.le_original j hj) (neighbors R)
      prior howned hFbank (fun _ _ ha => neighbors_adj R ha) hFprior
      (2 * threshold j ^ 2) hM (A.degree_le j hj) hsupply (terminals R j) hterm
  have hS' : S ⊆ banks R := by
    intro e he
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (hS he)
    rw [neighborBank_eq_bank R v] at hv
    exact bank_subset_banks R v hv
  refine ⟨S, D, hS', hSprior, ?_, ?_, hpair, ?_, ?_⟩
  · intro v
    have hu := huse v
    rw [neighborBank_eq_bank R v] at hu
    convert! hu using 1
  · intro H hH
    simpa only [ColoredLift.GoodPiece, Good, SimpleGraph.IsRegularOfDegree, SimpleGraph.degree,
      SimpleGraph.neighborFinset, SimpleGraph.edgeFinset,
      Set.toFinset_card, ← Nat.card_eq_fintype_card] using hgood H hH
  · apply Finset.coe_injective
    rw [coe_footprint]
    convert! hcover using 1
    ext e
    simp only [Finset.mem_coe, Finset.mem_union, Set.mem_union, j]
  · calc
      (D.card : ℝ) ≤ (((F j).edgeFinset.card / (2 * threshold j ^ 2) : ℕ) : ℝ) +
          12 * ((terminals R j).card : ℝ) * ((2 * threshold j ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hcount
      _ ≤ ((F j).edgeFinset.card : ℝ) / ((2 * threshold j ^ 2 : ℕ) : ℝ) +
          12 * ((terminals R j).card : ℝ) * ((2 * threshold j ^ 2 : ℕ) : ℝ) := by
        exact add_le_add Nat.cast_div_le le_rfl
      _ = _ := by simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, j]

end Family

namespace Preprocess.Output

variable {K : ℝ} {B : SimpleGraph V} {hBG : B ≤ G} {cutoff : ℕ}

/-- Direct actual CFS-preprocessing-to-shared-bank absorption, preserving the
preprocessing output's concrete low source family and its paid/parked metadata. -/
theorem exists_absorption (A : Preprocess.Output R B hBG cutoff K) :
    Nonempty (Absorption R (OwnedComparable2.indices G cutoff) A.F) :=
  A.family_F.exists_absorption

end Preprocess.Output

end ComparableAssembly32
