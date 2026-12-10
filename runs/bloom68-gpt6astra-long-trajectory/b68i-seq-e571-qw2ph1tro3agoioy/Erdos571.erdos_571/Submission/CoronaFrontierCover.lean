import Submission.CoronaFrontierSelected

/-!
# Closed physical proper-state covers for selected frontier families

The P2 / unknown-frontier / known-frontier dichotomy now supplies every light
physical test. All homomorphism, output-constancy, and parent-restoration
obligations are discharged. A proper state is never charged as an analytic
cut; only the complete pendant D will be normalized.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier.Core
open SimpleGraph Finset StationaryTree RootedPacking TreeCut
variable {A B V I : Type*} [Fintype A] [Fintype B] [Fintype V] (C : Core A B)

/-- Every proper selected state has a nonempty unknown physical light test.
The only numerical hypothesis is the explicit restoration budget. The old
input threshold and the parent test threshold do not depend on the P2 cutoff. -/
theorem selected_state_test (G : SimpleGraph V) [DecidableRel G.Adj]
    {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (q u ℓ : ℕ) (hu : 0 < u) (hℓ : 0 < ℓ)
    (hbudget : ∀ K (hK : K ⊆ C.pendant p) (_hyK : Sum.inl p.val ∈ K),
      C.Admissible (N ∪ K) → C.restorationQ hN p hK u ≤ q)
    (W : Finset (A ⊕ B)) (hWD : W ⊆ C.pendant p) (hW : W.Nonempty) (hWp : W ≠ C.pendant p)
    (φ : I → C.SourceVertex _ (C.fullFold hN f p) → V)
    (hsel : ∀ i, C.Selected G hN f p q u ℓ (φ i))
    (hfix : ∀ i j v, ¬C.Unknown hN f p W v → φ i v = φ j v) :
    ∃ (K : Finset (A ⊕ B)) (hK : K ⊆ C.pendant p), Disjoint K W ∧
      ¬HasPacking (fun i => Set.range (C.selectedArray hN f p hK (φ i))) (max u ℓ) := by
  rcases C.proper_state_dichotomy hN f p W hWD hW hWp with hP | hU | hKcase
  · obtain ⟨e,hm,hx,hz⟩ := hP
    obtain ⟨v,hv,hvW⟩ := C.unknown_core hN f p W (e none) hm
    have hKD : {v.val} ⊆ C.pendant p := Finset.singleton_subset_iff.mpr v.property
    refine ⟨{v.val},hKD,?_,?_⟩
    · exact Finset.disjoint_singleton_left.mpr hvW
    · intro hh
      have hp := hh.mono (Nat.le_max_right u ℓ)
      have hp' : HasPacking (fun i => ({φ i (e none)} : Set V)) ℓ := by
        apply packing_mono_support hp
        intro i w hw
        have he : w = φ i (e none) := hw
        subst w
        refine ⟨⟨v.val,Finset.mem_singleton_self _⟩,?_⟩
        exact congrArg (φ i) hv
      obtain ⟨cs,hcs⟩ := hp'
      let i₀ := cs ⟨0,hℓ⟩
      have hne : φ i₀ (e (some false)) ≠ φ i₀ (e (some true)) := by
        intro he
        have hh := e.injective ((hsel i₀).injective he)
        cases hh
      have hsmall : CommonNeighbor.codegree G (φ i₀ (e (some false))) (φ i₀ (e (some true))) < ℓ := by
        by_contra hh
        exact (hsel i₀).paths e ⟨hne, Nat.le_of_not_gt hh⟩
      apply no_common_neighbor_packing G (φ i₀ (e (some false))) (φ i₀ (e (some true)))
        (fun i => φ i (e none)) ?_ ℓ hsmall ⟨cs,hcs⟩
      intro i
      rw [← hfix i i₀ (e (some false)) hx, ← hfix i i₀ (e (some true)) hz]
      exact ⟨(hsel i).hom (e.toHom.map_rel (by simp [CommonNeighbor.P2])),
        (hsel i).hom (e.toHom.map_rel (by simp [CommonNeighbor.P2]))⟩
  · obtain ⟨K,hK,hyK,hM⟩ := hU
    refine ⟨K,hK.subset,hK.disjoint,?_⟩
    intro hh
    obtain ⟨cs,hcs⟩ := hh.mono (Nat.le_max_left u ℓ)
    let i₀ := cs ⟨0,hu⟩
    apply (hsel i₀).parents K hK.subset hyK hM
    apply C.selected_parent_restoration G hN f p hK.subset hyK u hu (fun j => φ (cs j))
      (fun j => ⟨(hsel (cs j)).hom,(hsel (cs j)).injective⟩)
      (fun r => φ i₀ (C.parentFrame hN f p hK.subset hyK (.inl r)))
    · intro j r
      apply hfix
      exact C.caseU_outputs_fixed hN f p hK hyK r
    · exact hcs
    · intro j
      exact (hsel (cs j)).input.mono (hbudget K hK.subset hyK hM)
  · obtain ⟨hyW,K,hK,hKa⟩ := hKcase
    have hyK : Sum.inl p.val ∉ K := fun h => (hK.unknown h).2 hyW
    refine ⟨K,hK.subset,hK.disjoint,?_⟩
    intro hh
    obtain ⟨cs,hcs⟩ := hh.mono (Nat.le_max_left u ℓ)
    let i₀ := cs ⟨0,hu⟩
    apply (hsel i₀).ordinary K hK.subset hyK hKa
    let e := C.ordinaryInsideCopy hN f p hK.subset hyK
    let sourceCopies (j : Fin u) : Copy (C.source _ (C.fullFold hN f p)) G :=
      ⟨⟨φ (cs j),fun {_ _} h => (hsel (cs j)).hom h⟩,(hsel (cs j)).injective⟩
    let copies (j : Fin u) : Copy (C.pattern K) G :=
      (sourceCopies j).comp (e.comp (C.ordinaryPatternCopy K))
    have hrootcopy (j : Fin u) (r : C.Root K) : copies j (.inl r) =
        φ (cs j) (e (C.output K Fold.ordinary r)) := by
      change φ (cs j) (e (C.ordinaryPatternCopy K (.inl r))) = _
      rw [C.ordinaryPatternCopy_root]
    refine ⟨copies,?_,?_⟩
    · intro j r
      rw [hrootcopy]
      apply hfix
      exact C.caseK_outputs_fixed hN f p hyW hK r
    · exact hcs

/-- Full selected D packing is forbidden by the full parent test and exact
one-input restoration. All full-parent outputs are exterior coordinates. -/
theorem selected_no_full_packing (G : SimpleGraph V) [DecidableRel G.Adj]
    {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (hM : C.Admissible (N ∪ C.pendant p)) (q u ℓ : ℕ) (hu : 0 < u)
    (hbudget : C.restorationQ hN p (Finset.Subset.refl _) u ≤ q)
    (φ : I → C.SourceVertex _ (C.fullFold hN f p) → V)
    (hsel : ∀ i, C.Selected G hN f p q u ℓ (φ i))
    (hext : ∀ i j v, ¬C.Moving hN f p v → φ i v = φ j v) :
    ¬HasPacking (fun i => Set.range (C.selectedArray hN f p (Finset.Subset.refl _) (φ i))) u := by
  rintro ⟨cs,hcs⟩
  let i₀ := cs ⟨0,hu⟩
  apply (hsel i₀).parents (C.pendant p) (Finset.Subset.refl _) (C.pendant_self p) hM
  apply C.selected_parent_restoration G hN f p (Finset.Subset.refl _) (C.pendant_self p) u hu
    (fun j => φ (cs j)) (fun j => ⟨(hsel (cs j)).hom,(hsel (cs j)).injective⟩)
    (fun r => φ i₀ (C.parentFrame hN f p (Finset.Subset.refl _) (C.pendant_self p) (.inl r)))
  · intro j r
    exact hext (cs j) i₀ _ (C.full_parent_root_exterior hN f p r)
  · exact hcs
  · intro j
    exact (hsel (cs j)).input.mono hbudget

/-- All proper-state cover hypotheses are now automatically discharged for
any subfamily in a fixed exterior fibre; previous selections are preserved. -/
theorem selected_properStateCover (G : SimpleGraph V) [DecidableRel G.Adj]
    {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (q u ℓ : ℕ) (hu : 0 < u) (hℓ : 0 < ℓ)
    (hbudget : ∀ K (hK : K ⊆ C.pendant p) (_hyK : Sum.inl p.val ∈ K),
      C.Admissible (N ∪ K) → C.restorationQ hN p hK u ≤ q)
    (F : Finset (C.SourceVertex _ (C.fullFold hN f p) → V))
    (hF : ∀ φ ∈ F, C.Selected G hN f p q u ℓ φ)
    (hext : ∀ φ ∈ F, ∀ ψ ∈ F, ∀ v, ¬C.Moving hN f p v → φ v = ψ v) :
    ProperStateCover F (C.selectedArray hN f p (Finset.Subset.refl _))
      ((C.pendant p).card^2 * (max u ℓ - 1)) := by
  suffices ProperStateCover F (C.selectedArray hN f p (Finset.Subset.refl _))
      ((Fintype.card (C.pendant p))^2 * (max u ℓ - 1)) by simpa using this
  apply properStateCover_of_light_tests
  intro J z hJ hJp
  let x := C.selectedArray (V := V) hN f p (Finset.Subset.refl _)
  let F' := fibre F x J z
  have hmem (φ : F') : φ.val ∈ F := (mem_fibre F x J z φ.val).mp φ.property |>.1
  have hfix (φ ψ : F') (v : C.SourceVertex _ (C.fullFold hN f p))
      (hv : ¬C.Unknown hN f p (C.fixedCore p J) v) : φ.val v = ψ.val v := by
    apply C.fixed_agreement hN f p J φ.val ψ.val
      (hext φ.val (hmem φ) ψ.val (hmem ψ)) _ v hv
    intro a ha
    exact ((mem_fibre F x J z φ.val).mp φ.property).2 a ha |>.trans
      (((mem_fibre F x J z ψ.val).mp ψ.property).2 a ha).symm
  obtain ⟨K,hK,hd,hno⟩ := C.selected_state_test G hN f p q u ℓ hu hℓ hbudget
    (C.fixedCore p J) (C.fixedCore_subset p J) (C.fixedCore_nonempty p hJ) (C.fixedCore_proper p hJp)
    (fun φ : F' => φ.val) (fun φ => hF φ.val (hmem φ)) hfix
  refine ⟨C.coordinateSet p K,C.coordinateSet_disjoint p hd,?_⟩
  intro hp
  exact hno (C.packing_coordinateSet hN f p hK (fun φ : F' => φ.val) hp)

/-- Complete selected-family bound with the actual D core size. This is
universal structural recursion, not an enumeration certificate. -/
theorem selected_family_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (hM : C.Admissible (N ∪ C.pendant p)) (q u ℓ : ℕ) (hu : 0 < u) (hℓ : 0 < ℓ)
    (hbudget : ∀ K (hK : K ⊆ C.pendant p) (_hyK : Sum.inl p.val ∈ K),
      C.Admissible (N ∪ K) → C.restorationQ hN p hK u ≤ q)
    (F : Finset (C.SourceVertex _ (C.fullFold hN f p) → V))
    (hF : ∀ φ ∈ F, C.Selected G hN f p q u ℓ φ)
    (hext : ∀ φ ∈ F, ∀ ψ ∈ F, ∀ v, ¬C.Moving hN f p v → φ v = ψ v) :
    F.card ≤ fibreConstant (C.pendant p).card u (max u ℓ) := by
  have hinj : Set.InjOn (C.selectedArray (V := V) hN f p (Finset.Subset.refl _)) (F : Set _) := by
    intro φ hφ ψ hψ he
    funext v
    rcases v with ⟨a | v,hv⟩
    · exact hext φ hφ ψ hψ _ not_false
    · by_cases hd : v ∈ C.pendant p
      · exact congrFun he ⟨v,hd⟩
      · exact hext φ hφ ψ hψ _ hd
  have hno := C.selected_no_full_packing G hN f p hM q u ℓ hu
    (hbudget (C.pendant p) (Finset.Subset.refl _) (C.pendant_self p) hM)
    (fun φ : F => φ.val) (fun φ => hF φ.val φ.property)
    (fun φ ψ v hv => hext φ.val φ.property ψ.val ψ.property v hv)
  have hh := card_le_of_properStateCover F (C.selectedArray hN f p (Finset.Subset.refl _))
    hinj hno (C.selected_properStateCover G hN f p q u ℓ hu hℓ hbudget F hF hext)
  simpa only [Fintype.card_coe,fibreConstant] using hh

/-- Closed analytic interface: no packing, proper-state, source-tree, or cut
ledger hypotheses remain. Only supported selection by actual light tests and
an explicit finite numerical restoration budget occur in the assumptions. -/
theorem selected_cut_closed [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ v, 0 < G.degree v) {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (hM : C.Admissible (N ∪ C.pendant p)) (q u ℓ : ℕ) (hu : 0 < u) (hℓ : 0 < ℓ)
    (hbudget : ∀ K (hK : K ⊆ C.pendant p) (_hyK : Sum.inl p.val ∈ K),
      C.Admissible (N ∪ K) → C.restorationQ hN p hK u ≤ q)
    (side : V → Bool) (E : (C.SourceVertex _ (C.fullFold hN f p) → V) → Prop)
    (hE : ∀ φ, E φ → C.Selected G hN f p q u ℓ φ) :
    orientedProb G (C.source _ (C.fullFold hN f p)) side (C.sourceColor _ (C.fullFold hN f p)) E ≤
      2 * (fibreConstant (C.pendant p).card u (max u ℓ) : ℝ) *
        (Fintype.card V : ℝ)^(C.mass (C.pendant p) - (C.pendant p).card) / d^(C.mass (C.pendant p)) := by
  have hh : orientedProb G (C.source _ (C.fullFold hN f p)) side (C.sourceColor _ (C.fullFold hN f p)) E ≤
      2 * (fibreConstant (C.pendant p).card u (max u ℓ) : ℝ) *
        (Fintype.card V : ℝ)^((incidentGraph (C.source _ (C.fullFold hN f p)) (C.Moving hN f p)).edgeFinset.card -
          Fintype.card (TreeCut.Moving (C.Moving hN f p))) /
          d^((incidentGraph (C.source _ (C.fullFold hN f p)) (C.Moving hN f p)).edgeFinset.card) := by
    apply oriented_cut_bound G hG hd hmin (C.full_source_tree hN f p)
      side (C.sourceColor _ (C.fullFold hN f p)) (C.Moving hN f p) (C.cut_exterior_nonempty hN f p)
      E (fibreConstant (C.pendant p).card u (max u ℓ))
    intro ψ
    apply C.selected_family_bound G hN f p hM q u ℓ hu hℓ hbudget
    · intro φ hφ
      exact hE φ (Finset.mem_filter.mp hφ).2.1
    · intro φ hφ η hη v hv
      have hf := (Finset.mem_filter.mp hφ).2.2
      have he := (Finset.mem_filter.mp hη).2.2
      exact (congrFun hf ⟨v,hv⟩).trans (congrFun he ⟨v,hv⟩).symm
  simpa only [C.exact_cut_mass hN f p,C.exact_cut_size hN f p] using hh

end Erdos571.CoronaFrontier.Core
