import Mathlib

/-!
The cardinality/degree core of a star-forest Hall swap.  The graph-level
star-forest packing theorem, radius-two degree flow, and unrestricted
Erdős--Sós statement are not established in this file.  This is an
independent scratch file; it does not import the supplied specification.
-/

open Finset SimpleGraph
open scoped Classical
namespace Erdos548StarForestSwapCore

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

/-- A hypothetical Hall obstruction has a vertex outside the current
centers and their obstructing neighbor union, and that vertex has strictly
fewer neighbors in the current centers than any obstructing center. -/
theorem obstruction_has_improving_pair {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R C J Y : Finset V) (ell : ℕ)
    (hJR : J ⊆ C) (hJ : J.Nonempty)
    (hR : ell + C.card ≤ R.card)
    (hdeg : ∀ c ∈ J, ell ≤ G.degree c)
    (hY : ∀ c ∈ J, G.neighborFinset c \ C ⊆ Y)
    (hsmall : Y.card + (C.card - J.card) < ell) :
    ∃ c ∈ J, ∃ z ∈ R, z ∉ C ∧ z ∉ Y ∧ ¬ G.Adj c z ∧
      (C.filter (G.Adj z)).card < (C.filter (G.Adj c)).card := by
  classical
  have hJC : J.card ≤ C.card := Finset.card_le_card hJR
  have hCY : (C ∪ Y).card < R.card := by
    have hle := Finset.card_union_le C Y
    omega
  have hzexists : ∃ z ∈ R, z ∉ C ∪ Y := by
    by_contra hn
    push Not at hn
    have hsub : R ⊆ C ∪ Y := by
      intro z hz
      exact hn z hz
    have hc := Finset.card_le_card hsub
    omega
  obtain ⟨z,hzR,hzCY⟩ := hzexists
  have hzC : z ∉ C := by intro hz; exact hzCY (Finset.mem_union_left Y hz)
  have hzY : z ∉ Y := by intro hz; exact hzCY (Finset.mem_union_right C hz)
  have hznot : ∀ c ∈ J, ¬ G.Adj c z := by
    intro c hc hcz
    have hmem : z ∈ G.neighborFinset c \ C :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset c z).mpr hcz, hzC⟩
    exact hzY (hY c hc hmem)
  have hsub : C.filter (G.Adj z) ⊆ C \ J := by
    intro v hv
    obtain ⟨hvC,hzv⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_sdiff.mpr ⟨hvC,?_⟩
    intro hvJ
    exact hznot v hvJ hzv.symm
  have hzc := Finset.card_le_card hsub
  have hdiff := Finset.card_sdiff_add_card_eq_card hJR
  obtain ⟨c,hcJ⟩ := hJ
  have hparts : (G.neighborFinset c \ C).card +
      (C.filter (G.Adj c)).card = G.degree c := by
    have hi : G.neighborFinset c ∩ C = C.filter (G.Adj c) := by
      ext v
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    simpa [hi, G.card_neighborFinset_eq_degree] using
      (Finset.card_sdiff_add_card_inter (G.neighborFinset c) C)
  have hleY := Finset.card_le_card (hY c hcJ)
  have hd := hdeg c hcJ
  refine ⟨c,hcJ,z,hzR,hzC,hzY,hznot c hcJ,?_⟩
  omega


/-- If every current center owns at least one slot, a Hall-deficient
subfamily leaves enough slots outside it to pay for all unused centers. -/
theorem deficient_union_card_bound {I V : Type} [Fintype I] [DecidableEq I]
    [DecidableEq V] (C Y : Finset V) (parent : I → V)
    (hparent : ∀ i, parent i ∈ C)
    (hsurj : ∀ c ∈ C, ∃ i, parent i = c)
    (S : Finset I) (hfail : Y.card < S.card) :
    Y.card + (C.card - (S.image parent).card) < Fintype.card I := by
  classical
  have hJC : S.image parent ⊆ C := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact hparent i
  have hsub : C \ S.image parent ⊆ (Finset.univ \ S).image parent := by
    intro c hc
    obtain ⟨hcC,hcJ⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨i,hi⟩ := hsurj c hcC
    have hiS : i ∉ S := by
      intro hiS
      apply hcJ
      exact Finset.mem_image.mpr ⟨i,hiS,hi⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hiS⟩,hi⟩
  have hle := (Finset.card_le_card hsub).trans (Finset.card_image_le)
  have hC := Finset.card_sdiff_add_card_eq_card hJC
  have hI := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  simp only [Finset.card_univ] at hI
  omega

/-- If Hall fails for leaf slots, there are a current center and a new
vertex in the allowed center set with strictly lower internal degree.
This proves the actual graph-theoretic Hall obstruction step; it does not
formalize the subsequent potential-minimization or star-forest packing. -/
theorem failed_hall_has_improving_pair {I V : Type}
    [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R C : Finset V)
    (parent : I → V) (hCR : C ⊆ R)
    (hparent : ∀ i, parent i ∈ C)
    (hsurj : ∀ c ∈ C, ∃ i, parent i = c)
    (hR : Fintype.card I + C.card ≤ R.card)
    (hdeg : ∀ v ∈ R, Fintype.card I ≤ G.degree v)
    (S : Finset I)
    (hfail : (S.biUnion (fun i => G.neighborFinset (parent i) \ C)).card < S.card) :
    ∃ c ∈ C, ∃ z ∈ R, z ∉ C ∧ ¬ G.Adj c z ∧
      (C.filter (G.Adj z)).card < (C.filter (G.Adj c)).card := by
  classical
  let J := S.image parent
  let Y := S.biUnion (fun i => G.neighborFinset (parent i) \ C)
  have hJC : J ⊆ C := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact hparent i
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hJne : J.Nonempty := by
    obtain ⟨i,hi⟩ := hSne
    exact ⟨parent i,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩
  have hsmall : Y.card + (C.card-J.card) < Fintype.card I := by
    exact deficient_union_card_bound C Y parent hparent hsurj S hfail
  have hcover : ∀ c ∈ J, G.neighborFinset c \ C ⊆ Y := by
    intro c hc v hv
    obtain ⟨i,hi,hic⟩ := Finset.mem_image.mp hc
    apply Finset.mem_biUnion.mpr
    refine ⟨i,hi,?_⟩
    simpa [hic] using hv
  have hdegrees : ∀ c ∈ J, Fintype.card I ≤ G.degree c := by
    intro c hc
    exact hdeg c (hCR (hJC hc))
  obtain ⟨c,hc,z,hzR,hzC,_,hnadj,hlt⟩ :=
    obstruction_has_improving_pair G R C J Y (Fintype.card I)
      hJC hJne hR hdegrees hcover hsmall
  exact ⟨c,hJC hc,z,hzR,hzC,hnadj,hlt⟩

#print axioms obstruction_has_improving_pair
#print axioms deficient_union_card_bound
#print axioms failed_hall_has_improving_pair
end Erdos548StarForestSwapCore
