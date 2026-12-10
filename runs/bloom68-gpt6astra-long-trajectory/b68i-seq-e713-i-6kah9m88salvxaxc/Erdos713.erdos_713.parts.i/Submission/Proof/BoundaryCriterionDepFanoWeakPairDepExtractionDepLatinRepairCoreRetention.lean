import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairCoreRows

/-! Optional retained-cell bounds, after the row-permutation input is supplied.
This file does not assert a normalization theorem for partial Latin squares. -/
noncomputable section
namespace LatinRepairCore
attribute [local instance] Classical.propDecidable
variable {X : Type*} [Fintype X] [Nonempty X]

lemma mass_prod {Z : Type*} [Fintype Z] [Nonempty Z] (P : X → Z → Prop) :
    mass (fun p : X × Z => P p.1 p.2) = avg (fun x => mass (P x)) := by
  exact avg_prod (fun x z => if P x z then (1 : ℝ) else 0)

lemma mass_fst {Z : Type*} [Fintype Z] [Nonempty Z] (P : X → Prop) :
    mass (fun p : X × Z => P p.1) = mass P := by
  rw [mass_prod (fun x (_ : Z) => P x)]
  simp [mass]

lemma mass_snd {Z : Type*} [Fintype Z] [Nonempty Z] (P : Z → Prop) :
    mass (fun p : X × Z => P p.2) = mass P := by
  rw [mass_prod (fun (_ : X) z => P z)]
  exact avg_const _

namespace RepairInput
variable (D : RepairInput X)

lemma mass_good_output : mass (fun p : X × X => D.Good (D.T p.1 p.2)) = mass D.Good := by
  rw [mass_prod (fun x y => D.Good (D.T x y))]
  simp_rw [mass_perm]
  exact avg_const _

/-- The three labels relevant to a multiplication equation are all good. -/
def GoodTriple (p : X × X) : Prop := D.Good p.1 ∧ D.Good p.2 ∧ D.Good (D.T p.1 p.2)

lemma mass_goodTriple : 1 - 3 * D.a ≤ mass D.GoodTriple := by
  have h1 := mass_and_ge (fun p : X × X => D.Good p.2)
    (fun p : X × X => D.Good (D.T p.1 p.2))
  have h2 := mass_and_ge (fun p : X × X => D.Good p.1)
    (fun p : X × X => D.Good p.2 ∧ D.Good (D.T p.1 p.2))
  rw [mass_snd, D.mass_good_output] at h1
  change mass (fun p : X × X => D.Good p.1) +
    mass (fun p : X × X => D.Good p.2 ∧ D.Good (D.T p.1 p.2)) - 1 ≤
      mass D.GoodTriple at h2
  rw [mass_fst] at h2
  have h := D.mass_good
  linarith

/-- An exactly retained multiplication equation, on three good labels. -/
def RetainedPair (p : X × X) : Prop :=
  ∃ hx : D.Good p.1, ∃ hy : D.Good p.2, ∃ hz : D.Good (D.T p.1 p.2),
    D.phi ⟨D.T p.1 p.2, hz⟩ = D.phi ⟨p.1, hx⟩ * D.phi ⟨p.2, hy⟩

lemma mass_retained : 1 - 3 * D.a - 4 * D.eta ≤ mass D.RetainedPair := by
  have h := mass_and_ge D.GoodTriple (fun p => ¬ D.BadPair p)
  rw [mass_compl] at h
  have hm : mass (fun p => D.GoodTriple p ∧ ¬ D.BadPair p) ≤ mass D.RetainedPair := by
    apply mass_mono
    intro p hp
    rcases hp.1 with ⟨hx, hy, hz⟩
    refine ⟨hx, hy, hz, ?_⟩
    by_contra hne
    exact hp.2 ⟨hx, hy, hz, hne⟩
  have hg := D.mass_goodTriple
  have hb := D.mass_badPair
  linarith

/-- If only an `eps` fraction of original cells is absent, at least
`1 - 3a - 4a²` of all cells are original and agree with the repaired table. -/
theorem mass_original_retained (Original : X × X → Prop)
    (hholes : mass (fun p => ¬ Original p) ≤ D.eps) :
    1 - 3 * D.a - 4 * D.a ^ 2 ≤ mass (fun p => Original p ∧ D.RetainedPair p) := by
  have hi := mass_and_ge Original D.RetainedPair
  have hr := D.mass_retained
  rw [mass_compl] at hholes
  have heps : 0 ≤ D.eps := (avg_nonneg D.weight_nonneg).trans D.mean_weight
  have hb := D.budget
  linarith

end RepairInput
end LatinRepairCore
