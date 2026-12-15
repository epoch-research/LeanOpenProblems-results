import Submission.LowerCertificateSystem

/-!
# Solutions versus families of rooted copies

The bridge is two-sided: genuine families extend to solutions by choosing
linear-functionals witnessing noncollision, and solutions of an admissible
color system reconstruct injective rooted graph copies of precisely those
colors.  There is no disjointness requirement across different copies.
-/

open Set Finset MvPolynomial
open scoped BigOperators
open E571LowerTrdeg

namespace E571LowerCertificate

/-- A sharpened form of the existing one-copy reconstruction: in addition to
recovering the coordinates, it records the prescribed color of every role. -/
theorem copySystem_solution_colored
    {W K : Type*} [Field K] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (b d : ℕ)
    (c : CoeffIndex U b d → K) (color : W → Bool)
    (hproper : ∀ a b', G.Adj a b' → color a ≠ color b')
    (parameters x : RoleCoordinate W b → K)
    (hx : x ∈ polynomialOpenFibre (copySystemEqs G U b d c color)
      (copySystemNeqs (K := K) b color) parameters) :
    ∃ f : W ↪ Tagged b K,
      copyCoord f = x ∧ copyColor f = color ∧
      f ∈ rootedCopySet G U b d c
        (fun w => taggedMk (color w) (fun k => parameters (w, k))) := by
  classical
  have hnonzero (uv : SameSidePair color) :
      ∃ k, x (uv.1.1, k) ≠ x (uv.1.2, k) := by
    obtain ⟨k, hk⟩ := hx.2 uv
    refine ⟨k, ?_⟩
    simpa [copySystemNeqs, MvPolynomial.aeval_rename, differencePolynomial,
      Function.comp_def, sub_ne_zero] using hk
  have hinj : Function.Injective
      (fun a : W => taggedMk (color a) (fun k => x (a, k))) := by
    intro a b' heq
    by_contra hne
    have hs : color a = color b' := by
      have h := congrArg taggedSide heq
      simpa only [taggedSide_mk] using h
    let ab : SameSidePair color := ⟨(a, b'), hne, hs⟩
    obtain ⟨k, hk⟩ := hnonzero ab
    have h := congrArg (fun z => taggedCoord z k) heq
    apply hk
    simpa only [taggedCoord_mk] using h
  let f : W ↪ Tagged b K := ⟨fun a => taggedMk (color a) (fun k => x (a, k)), hinj⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · funext wk
    exact congrFun (taggedCoord_mk _ _) _
  · funext w
    exact taggedSide_mk _ _
  · intro a ha
    change taggedMk (color a) (fun k => x (a, k)) =
      taggedMk (color a) (fun k => parameters (a, k))
    congr 1
    funext k
    have h := hx.1 (Sum.inl (⟨a, ha⟩, k))
    simpa [copySystemEqs, sub_eq_zero] using h
  · intro a b' hab
    have heval (j : ↥U) : MvPolynomial.eval (x ∘ edgeIndex color a b')
        (genericPolynomial d c j) = 0 := by
      have h := hx.1 (Sum.inr (⟨(a, b'), hab⟩, j))
      simpa [copySystemEqs, MvPolynomial.aeval_rename, Function.comp_def] using h
    have hs := hproper a b' hab
    change genericAdj b d c
      (taggedMk (color a) (fun k => x (a, k)))
      (taggedMk (color b') (fun k => x (b', k)))
    cases ha : color a <;> cases hb : color b'
    · simp [ha, hb] at hs
    · change ∀ j, MvPolynomial.eval
          (Sum.elim (fun k => x (a, k)) (fun k => x (b', k)))
          (genericPolynomial d c j) = 0
      intro j
      have heq : x ∘ edgeIndex color a b' =
          Sum.elim (fun k => x (a, k)) (fun k => x (b', k)) := by
        funext z
        cases z <;> simp [edgeIndex, ha]
      rw [← heq]
      exact heval j
    · change ∀ j, MvPolynomial.eval
          (Sum.elim (fun k => x (b', k)) (fun k => x (a, k)))
          (genericPolynomial d c j) = 0
      intro j
      have heq : x ∘ edgeIndex color a b' =
          Sum.elim (fun k => x (b', k)) (fun k => x (a, k)) := by
        funext z
        cases z <;> simp [edgeIndex, ha]
      rw [← heq]
      exact heval j
    · simp [ha, hb] at hs

/-- A dot product equal to one witnesses a nonzero component. -/
theorem vector_ne_zero_of_dot_eq_one {K B : Type*} [Field K] [Fintype B]
    (weight a : B → K) (h : ∑ k, weight k * a k = 1) :
    ∃ k, a k ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  have : (0 : K) = 1 := by simpa [hn] using h
  exact zero_ne_one this

/-- A solution of an admissibly colored witness system reconstructs a family
of pairwise distinct injective rooted copies, allowing all overlaps between
copies. -/
theorem witness_solution_gives_family
    {W K : Type*} [Field K] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (b d P : ℕ) (colors : FamilyColor W P)
    (hcolors : FamilyColor.Admissible G U colors) (c : CoeffIndex U b d → K)
    (x : WitnessVar W b P colors → K)
    (hx : ∀ e, systemEval c x (witnessEqs G U b d P colors e) = 0) :
    ∃ (root : W → Tagged b K) (f : Fin P → (W ↪ Tagged b K)),
      Function.Injective f ∧
        ∀ i, f i ∈ rootedCopySet G U b d c root ∧ copyColor (f i) = colors.2 i := by
  classical
  have hopen (i : Fin P) : witnessCopy x i ∈ polynomialOpenFibre
      (copySystemEqs G U b d c (colors.2 i)) (copySystemNeqs (K := K) b (colors.2 i))
      (witnessRoot x) := by
    constructor
    · intro e
      have h := hx (.inl (i, e))
      rw [witnessEqs_copy_eval] at h
      simpa using h
    · intro uv
      let q : InternalPair colors := ⟨i, uv⟩
      have h := hx (.inr (.inl q))
      rw [witnessEqs_internal_eval] at h
      have hdot : (∑ k : Fin b, x (internalAuxVar q k) *
          (witnessCopy x i (uv.1.1, k) - witnessCopy x i (uv.1.2, k))) = 1 :=
        sub_eq_zero.mp h
      obtain ⟨k, hk⟩ := vector_ne_zero_of_dot_eq_one _ _ hdot
      refine ⟨k, ?_⟩
      simpa [copySystemNeqs, MvPolynomial.aeval_rename, differencePolynomial,
        Function.comp_def] using hk
  have hbuild (i : Fin P) := copySystem_solution_colored G U b d c (colors.2 i)
    (hcolors.1 i) (witnessRoot x) (witnessCopy x i) (hopen i)
  choose f hf using hbuild
  have hfinj : Function.Injective f := by
    intro i j heq
    by_contra hij
    have hsame : colors.2 i = colors.2 j := by
      calc
        colors.2 i = copyColor (f i) := (hf i).2.1.symm
        _ = copyColor (f j) := congrArg copyColor heq
        _ = colors.2 j := (hf j).2.1
    let q : SameColorCopyPair colors := ⟨(i, j), hij, hsame⟩
    have h := hx (.inr (.inr q))
    rw [witnessEqs_distinct_eval] at h
    have hdot : (∑ wk : RoleCoordinate W b, x (distinctAuxVar q wk) *
        (witnessCopy x i wk - witnessCopy x j wk)) = 1 := sub_eq_zero.mp h
    obtain ⟨wk, hk⟩ := vector_ne_zero_of_dot_eq_one _ _ hdot
    apply hk
    have hcoord : witnessCopy x i = witnessCopy x j := by
      calc
        witnessCopy x i = copyCoord (f i) := (hf i).1.symm
        _ = copyCoord (f j) := congrArg copyCoord heq
        _ = witnessCopy x j := (hf j).1
    rw [hcoord, sub_self]
  let root : W → Tagged b K := fun w =>
    taggedMk (colors.1 w) (fun k => witnessRoot x (w, k))
  refine ⟨root, f, hfinj, ?_⟩
  intro i
  refine ⟨?_, (hf i).2.1⟩
  rcases (hf i).2.2 with ⟨hroot, hedges⟩
  refine ⟨?_, hedges⟩
  intro w hw
  rw [hroot w hw]
  change taggedMk (colors.2 i w) (fun k => witnessRoot x (w, k)) =
    taggedMk (colors.1 w) (fun k => witnessRoot x (w, k))
  rw [hcolors.2 i w hw]

/-- The coloring data induced by an actual shared-root family. -/
def familyColors {W K : Type*} {b P : ℕ}
    (root : W → Tagged b K) (f : Fin P → (W ↪ Tagged b K)) : FamilyColor W P :=
  (fun w => taggedSide (root w), fun i => copyColor (f i))

/-- The colors of an actual rooted family are proper and agree at the roots. -/
theorem familyColors_admissible
    {W K : Type*} [Field K] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (b d P : ℕ) (c : CoeffIndex U b d → K)
    (root : W → Tagged b K) (f : Fin P → (W ↪ Tagged b K))
    (hf : ∀ i, f i ∈ rootedCopySet G U b d c root) :
    FamilyColor.Admissible G U (familyColors root f) := by
  constructor
  · intro i a b' hab
    exact genericHost_adj_side_ne b d c (f i a) (f i b') ((hf i).2 a b' hab)
  · intro i w hw
    exact congrArg taggedSide ((hf i).1 w hw)

/-- Every family of pairwise distinct rooted injective copies yields a
solution of one of the finitely many admissible colored witness systems. -/
theorem rooted_family_has_witness
    {W K : Type*} [Field K] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (b d P : ℕ) (c : CoeffIndex U b d → K)
    (root : W → Tagged b K) (f : Fin P → (W ↪ Tagged b K))
    (hinj : Function.Injective f) (hf : ∀ i, f i ∈ rootedCopySet G U b d c root) :
    ∃ colors : FamilyColor W P, FamilyColor.Admissible G U colors ∧
      ∃ x : WitnessVar W b P colors → K,
        ∀ e, systemEval c x (witnessEqs G U b d P colors e) = 0 := by
  classical
  let colors := familyColors root f
  have hgood : FamilyColor.Admissible G U colors :=
    familyColors_admissible G U b d P c root f hf
  have hnoncollision (q : InternalPair colors) :
      ∃ k : Fin b, copyCoord (f q.1) (q.2.1.1, k) -
        copyCoord (f q.1) (q.2.1.2, k) ≠ 0 := by
    obtain ⟨k, hk⟩ := copyCoord_noncollision (colors.2 q.1) (f q.1) rfl q.2
    refine ⟨k, ?_⟩
    simpa [differencePolynomial] using hk
  have hweights : ∀ q : InternalPair colors, ∃ weight : Fin b → K,
      (∑ k, weight k * (copyCoord (f q.1) (q.2.1.1, k) -
        copyCoord (f q.1) (q.2.1.2, k))) = 1 := by
    intro q
    exact exists_linear_combination_one _ (hnoncollision q)
  choose internalWeight hinternalWeight using hweights
  have hcopyDistinct (q : SameColorCopyPair colors) :
      copyCoord (f q.1.1) ≠ copyCoord (f q.1.2) := by
    intro hcoord
    have hfeq : f q.1.1 = f q.1.2 :=
      copyCoord_injOn_color (rootedCopySet G U b d c root) (colors.2 q.1.1)
        ⟨hf q.1.1, rfl⟩ ⟨hf q.1.2, q.2.2.symm⟩ hcoord
    exact q.2.1 (hinj hfeq)
  have hdistinctWeights : ∀ q : SameColorCopyPair colors,
      ∃ weight : RoleCoordinate W b → K,
        (∑ wk, weight wk * (copyCoord (f q.1.1) wk - copyCoord (f q.1.2) wk)) = 1 := by
    intro q
    apply exists_linear_combination_one
    obtain ⟨wk, hwk⟩ := Function.ne_iff.mp (hcopyDistinct q)
    exact ⟨wk, sub_ne_zero.mpr hwk⟩
  choose distinctWeight hdistinctWeight using hdistinctWeights
  let x : WitnessVar W b P colors → K
    | .inl (.inl wk) => rootCoord root wk
    | .inl (.inr (i, wk)) => copyCoord (f i) wk
    | .inr (.inl (q, k)) => internalWeight q k
    | .inr (.inr (q, wk)) => distinctWeight q wk
  refine ⟨colors, hgood, x, ?_⟩
  intro e
  rcases e with (⟨i, e⟩ | (q | q))
  · rw [witnessEqs_copy_eval]
    have h := (copySystem_source_mem G U b d c root (colors.2 i) (f i) (hf i) rfl).1 e
    have hroot : witnessRoot x = rootCoord root := by
      funext wk
      rfl
    have hcopy : witnessCopy x i = copyCoord (f i) := by
      funext wk
      rfl
    rw [hroot, hcopy]
    simpa using h
  · rw [witnessEqs_internal_eval]
    simp only [witnessCopy, copyVar, internalAuxVar, x]
    exact sub_eq_zero.mpr (hinternalWeight q)
  · rw [witnessEqs_distinct_eval]
    simp only [witnessCopy, copyVar, distinctAuxVar, x]
    exact sub_eq_zero.mpr (hdistinctWeight q)

#print axioms copySystem_solution_colored
#print axioms vector_ne_zero_of_dot_eq_one
#print axioms witness_solution_gives_family
#print axioms familyColors_admissible
#print axioms rooted_family_has_witness

end E571LowerCertificate
