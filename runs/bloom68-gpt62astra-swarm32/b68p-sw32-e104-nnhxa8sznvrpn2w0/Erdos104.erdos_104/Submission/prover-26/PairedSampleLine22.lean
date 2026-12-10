import Submission.PairedSample22
import Submission.PairedCutFront104
import Submission.PairCapsAssist25

/-! # Physical same-line mass at a supported sample of actual marks

The three field hypotheses use the dictionaries on the physical labels, including both
points of the joint guest role. All field and cut conclusions below are at the *given*
`T.val`; no transfer across samplers or base-field embeddings is required.
-/

namespace Erdos104.PairedSample
open Filter MarkedSampler DenseSampling SupportBootstrap
open scoped EuclideanGeometry

/-- A bounded moving equation on the first endpoint, at this sample, forces a positive
quadratic mass of original sites whose two endpoints lie on one real affine line per stage.
Neither injectivity of `twin` nor separation from the companion at every site is needed. -/
theorem physical_same_line_mass {I : Type*} {U : Ultrafilter I} {n : I → ℕ}
    {w : I → Finset ℝ²} {hN : ∀ᶠ i in U, 0 < n i ^ 2} {D : ℕ}
    (three : ThreeEstimate) (grow : Tendsto n U atTop)
    (T : Sample U (fun i => n i ^ 2) w hN) (m : I → CleanTwin.Marks)
    (ab : DisjointRoles T (fun i => PairCapsAssist25.split ∘ (m i).a)
      (fun i => PairCapsAssist25.split ∘ (m i).b))
    (ah : DisjointRoles T (fun i => PairCapsAssist25.split ∘ (m i).a)
      (fun i => PairCapsAssist25.hub (m i).twin ∘ (m i).c))
    (bh : DisjointRoles T (fun i => PairCapsAssist25.split ∘ (m i).b)
      (fun i => PairCapsAssist25.hub (m i).twin ∘ (m i).c))
    (sub : ∀ᶠ i in U, w i ⊆ (m i).sites) (budget : ∀ᶠ i in U, (m i).Budget (n i))
    (proper : ∀ᶠ i in U, (m i).Proper)
    (move : ∀ᶠ i in U, ∀ q ∈ w i, (m i).a q + (m i).b q - q ≠ q)
    (inj : ∀ᶠ i in U, Set.InjOn (fun q => (m i).a q + (m i).b q - q) (w i : Set ℝ²))
    (F : I → MvPolynomial (Fin 2) ℝ) (good : ∀ᶠ i in U, Good D (F i))
    (vanish : ∀ᶠ j : I × ℝ² in T.val,
      MvPolynomial.eval ![(m j.1).a j.2 0, (m j.1).a j.2 1] (F j.1) = 0) :
    ∃ k : ℕ, ∀ᶠ i in U, ∃ S ⊆ w i, n i ^ 2 ≤ k * S.card ∧
      ∃ x y : ℝ², x ≠ y ∧ ∀ q ∈ S, (m i).a q ∈ line[ℝ,x,y] ∧ (m i).b q ∈ line[ℝ,x,y] := by
  let := sampleAlg (C := ℂ) T
  have hw := mem_witnesses T.property
  have hs : ∀ᶠ j : I × ℝ² in T.val, j.2 ∈ (m j.1).sites := by
    filter_upwards [hw, (tendsto_fst T.property) sub] with j hj hi
    exact hi hj
  have hr : ∀ᶠ j : I × ℝ² in T.val, j.2 ≠ opp (m j.1) j.2 := by
    filter_upwards [hw, (tendsto_fst T.property) move] with j hj hi
    exact (hi j.2 hj).symm
  obtain ⟨ta,tb⟩ := PairedCut.endpoints_trans m T.property grow sub budget
  have na := PairedCut.not_dom_of_supported T.property (fun i => (m i).a) F good vanish
  obtain ⟨avoid,nb,branch⟩ := fieldFork T m ab ah bh hs hr ta tb na
  obtain ⟨dc,dd⟩ := PairedCut.guests_dominant three grow m T.property sub budget proper inj avoid na nb
  rcases branch with nc | nd | lineCase
  · exact (nc dc).elim
  · exact (nd dd).elim
  · obtain ⟨k,hk⟩ := PairedCut.same_line_mass (fun i => (m i).a) (fun i => (m i).b)
      T.property Set.univ Filter.univ_mem lineCase
    refine ⟨k, hk.mono fun i hi => ?_⟩
    obtain ⟨S,hS,hmass,_,hline⟩ := hi
    exact ⟨S,hS,hmass,hline⟩

end Erdos104.PairedSample
