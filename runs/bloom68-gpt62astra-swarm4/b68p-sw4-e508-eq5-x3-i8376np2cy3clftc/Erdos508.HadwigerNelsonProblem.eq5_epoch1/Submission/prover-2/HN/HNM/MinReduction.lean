import Submission.HN.HNM.MinProfile

/-! # From compact feasible profiles to minimal closed supports

Order the profiles by reverse inclusion of the essential supports of their positive classes.
The upper cone of each profile is relatively closed: off a specified closed support the
coordinate has zero mass, a single continuous linear test. Compactness supplies common
upper bounds for arbitrary chains, even when the chain is uncountable.
-/
open Set MeasureTheory Filter Topology

namespace HNM.Profiles
noncomputable section

def ess (A : Set ℂ) := ((volume : Measure ℂ).restrict A).support

theorem ess_closed (A : Set ℂ) : IsClosed (ess A) := Measure.isClosed_support

theorem ae_in_ess {A : Set ℂ} (hA : MeasurableSet A) : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ A → x ∈ ess A :=
  (ae_restrict_iff' hA).1 Measure.support_mem_ae

theorem ess_subset {A F : Set ℂ} (hA : MeasurableSet A) (hF : IsClosed F) :
    ess A ⊆ F ↔ ∀ᵐ x ∂(volume : Measure ℂ), x ∈ A → x ∈ F := by
  refine ⟨fun h => (ae_in_ess hA).mono fun x hx h' => h (hx h'), ?_⟩
  exact fun h => Measure.support_subset_of_isClosed hF ((ae_restrict_iff' hA).2 h)

theorem isClosed_ess_subset {F : Set ℂ} (hF : IsClosed F) :
    IsClosed {w : Coord | ess w.positive ⊆ F} := by
  have e : {w : Coord | ess w.positive ⊆ F} = {w | mass w.1 hF.isOpen_compl.measurableSet = 0} := by
    ext w
    simp only [mem_ofPred_eq, ess_subset w.positive_meas hF, w.mass_zero_iff, notMem_compl_iff]
  rw [e]
  exact isClosed_eq ((continuous_mass _).comp continuous_subtype_val) continuous_const

/-- Only compactness of the *specified* inequality-and-zero-conflict region is assumed. -/
theorem minimal_exists_of_compact {S : CircleLaw} {k : ℕ} (P : Pack S k)
    (hcomp : IsCompact (feasible S k)) :
    ∃ (F : Fin k → Set ℂ) (Q : Pack S k), (∀ i, IsClosed (F i)) ∧ Supported Q F ∧ Minimal (S := S) F := by
  classical
  let X := ↥(feasible S k)
  let : CompactSpace X := isCompact_iff_compactSpace.1 hcomp
  let : Nonempty X := ⟨ofPack P⟩
  let F (a : X) (i : Fin k) := ess (a.1 i).positive
  let R (a b : X) := ∀ i, F b i ⊆ F a i
  have tr {a b c : X} (hab : R a b) (hbc : R b c) : R a c := fun i => (hbc i).trans (hab i)
  have refl (a : X) : R a a := fun _ => Subset.rfl
  have closed (a : X) : IsClosed {b : X | R a b} := by
    change IsClosed {b : X | ∀ i, F b i ⊆ F a i}
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro i
    have hc : Continuous (fun b : X => b.1 i) := (continuous_apply i).comp continuous_subtype_val
    exact (isClosed_ess_subset (ess_closed (a.1 i).positive)).preimage hc
  have chain (c : Set X) (hc : IsChain R c) (hne : c.Nonempty) : ∃ b, ∀ a ∈ c, R a b := by
    let : Nonempty c := hne.to_subtype
    let t (a : c) := {b : X | R a.1 b}
    have dir : Directed (· ⊇ ·) t := by
      intro a b
      by_cases h : a.1 = b.1
      · obtain rfl : a = b := Subtype.ext h
        exact ⟨a, Subset.rfl, Subset.rfl⟩
      rcases hc a.2 b.2 h with hab | hba
      · exact ⟨b, fun _ hx => tr hab hx, Subset.rfl⟩
      · exact ⟨a, Subset.rfl, fun _ hx => tr hba hx⟩
    obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t dir
      (fun a => ⟨a.1, refl _⟩) (fun a => (closed a.1).isCompact) (fun a => closed a.1)
    exact ⟨b, fun a ha => mem_iInter.1 hb ⟨a, ha⟩⟩

  obtain ⟨m, hm⟩ := exists_maximal_of_nonempty_chains_bounded chain @tr
  refine ⟨F m, round m, fun i => ess_closed _, fun i => ae_in_ess (m.1 i).positive_meas, ?_⟩
  intro Q hQ i U hU hmiss
  let q : X := ofPack Q
  have eqs (j : Fin k) : F q j = ess (Q.A j) := by
    change ((volume : Measure ℂ).restrict (Coord.ofSet (Q.meas j)).positive).support = (volume.restrict _).support
    rw [Measure.restrict_congr_set (Coord.positive_ofSet (Q.meas j))]
  have hmq : R m q := fun j => (eqs j) ▸ (ess_subset (Q.meas j) (ess_closed _)).2 (hQ j)
  have hqm := hm q hmq i
  rw [eqs] at hqm
  exact Set.disjoint_left.2 fun _ hxU hxF => ((ess_subset (Q.meas i) hU.isClosed_compl).2 hmiss (hqm hxF)) hxU

end
end HNM.Profiles
