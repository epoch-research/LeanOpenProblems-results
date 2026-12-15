import Submission.LowerTrdegCompact

/-!
# Fixed-color polynomial systems for rooted copies

For a fixed role coloring, the root and edge equations are polynomials in the
scalar role coordinates and free root parameters. Injectivity is expressed as
finite vector-nonvanishing. This bridges actual graph copies and the abstract
ultrapower compactness lemma.
-/

open Set Finset MvPolynomial
open scoped BigOperators

namespace E571LowerTrdeg

/-- Scalar coordinate positions of all pattern roles. -/
abbrev RoleCoordinate (W : Type*) (b : ℕ) := W × Fin b

/-- Equations fixing root coordinates. -/
abbrev RootConstraint (W : Type*) [DecidableEq W] (U : Finset W) (b : ℕ) :=
  {w : W // w ∉ U} × Fin b

/-- Equations indexed by a directed pattern edge and a polynomial label. -/
abbrev EdgeConstraint {W : Type*} (G : SimpleGraph W) (U : Finset W) :=
  {uv : W × W // G.Adj uv.1 uv.2} × ↥U

/-- The root and edge equations for a given fixed color pattern. The first
copy of the coordinate index records parameters, the second records the
variable copy coordinates. -/
noncomputable def copySystemEqs {W K : Type*} [Field K] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (b d : ℕ)
    (c : (↥U × Monomial (Fin b ⊕ Fin b) d) → K) (color : W → Bool) :
    (RootConstraint W U b ⊕ EdgeConstraint G U) →
      MvPolynomial (RoleCoordinate W b ⊕ RoleCoordinate W b) K
  | .inl (w, k) => MvPolynomial.X (.inr (w, k)) - MvPolynomial.X (.inl (w, k))
  | .inr (uv, j) => MvPolynomial.rename (Sum.inr ∘ edgeIndex color uv.1.1 uv.1.2)
      (genericPolynomial d c j)

/-- Noncollision vector for each pair of distinct same-side roles. -/
noncomputable def copySystemNeqs {W K : Type*} [Field K] (b : ℕ) (color : W → Bool) :
    SameSidePair color → Fin b →
      MvPolynomial (RoleCoordinate W b ⊕ RoleCoordinate W b) K :=
  fun uv k => MvPolynomial.rename Sum.inr (differencePolynomial (K := K) uv k)

/-- Scalar coordinates of a root assignment. -/
def rootCoord {W K : Type*} {b : ℕ} (root : W → Tagged b K) : RoleCoordinate W b → K :=
  fun wk => taggedCoord (root wk.1) wk.2

/-- Each actual copy in the chosen color class is a solution of the
corresponding open polynomial system. -/
theorem copySystem_source_mem
    {W K : Type*} [Field K] [DecidableEq W] (G : SimpleGraph W) (U : Finset W)
    (b d : ℕ) (c : (↥U × Monomial (Fin b ⊕ Fin b) d) → K)
    (root : W → Tagged b K) (color : W → Bool) (f : W ↪ Tagged b K)
    (hf : f ∈ rootedCopySet G U b d c root) (hcolor : copyColor f = color) :
    copyCoord f ∈ polynomialOpenFibre (copySystemEqs G U b d c color)
      (copySystemNeqs (K := K) b color) (rootCoord root) := by
  constructor
  · intro e
    cases e with
    | inl r =>
      rcases r with ⟨w, k⟩
      simp [copySystemEqs, rootCoord, copyCoord, hf.1 w w.property]
    | inr e =>
      rcases e with ⟨uv, j⟩
      have h := copy_edge_polynomial_vanishes U b d c f color hcolor
        uv.1.1 uv.1.2 (hf.2 _ _ uv.property) j
      rw [MvPolynomial.eval_rename] at h
      simpa [copySystemEqs, MvPolynomial.aeval_rename, Function.comp_def] using h
  · intro uv
    obtain ⟨k, hk⟩ := copyCoord_noncollision color f hcolor uv
    refine ⟨k, ?_⟩
    simpa [copySystemNeqs, MvPolynomial.aeval_rename, Function.comp_def] using hk

/-- Every solution of the fixed-color system over an extension field is an
actual injective rooted copy in the extended generic host. Its scalar
coordinates are exactly the original solution. -/
theorem copySystem_solution_embedding
    {W K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (b d : ℕ)
    (c : (↥U × Monomial (Fin b ⊕ Fin b) d) → K) (color : W → Bool)
    (hproper : ∀ a b', G.Adj a b' → color a ≠ color b')
    (parameters : RoleCoordinate W b → L) (x : RoleCoordinate W b → L)
    (hx : x ∈ polynomialOpenFibre (copySystemEqs G U b d c color)
      (copySystemNeqs (K := K) b color) parameters) :
    ∃ f : W ↪ Tagged b L,
      copyCoord f = x ∧
      f ∈ rootedCopySet G U b d ((algebraMap K L) ∘ c)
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
  let f : W ↪ Tagged b L := ⟨fun a => taggedMk (color a) (fun k => x (a, k)), hinj⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · funext wk
    exact congrFun (taggedCoord_mk _ _) _
  · intro a ha
    change taggedMk (color a) (fun k => x (a, k)) =
      taggedMk (color a) (fun k => parameters (a, k))
    congr 1
    funext k
    have h := hx.1 (Sum.inl (⟨a, ha⟩, k))
    simpa [copySystemEqs, sub_eq_zero] using h
  · intro a b' hab
    have heval (j : ↥U) : MvPolynomial.eval (x ∘ edgeIndex color a b')
        (genericPolynomial d ((algebraMap K L) ∘ c) j) = 0 := by
      have h := hx.1 (Sum.inr (⟨(a, b'), hab⟩, j))
      have h' : MvPolynomial.aeval (x ∘ edgeIndex color a b') (genericPolynomial d c j) = 0 := by
        simpa [copySystemEqs, MvPolynomial.aeval_rename, Function.comp_def] using h
      rw [← genericPolynomial_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact h'
    have hs := hproper a b' hab
    change genericAdj b d ((algebraMap K L) ∘ c)
      (taggedMk (color a) (fun k => x (a, k)))
      (taggedMk (color b') (fun k => x (b', k)))
    cases ha : color a <;> cases hb : color b'
    · simp [ha, hb] at hs
    · change ∀ j, MvPolynomial.eval
          (Sum.elim (fun k => x (a, k)) (fun k => x (b', k)))
          (genericPolynomial d ((algebraMap K L) ∘ c) j) = 0
      intro j
      have heq : x ∘ edgeIndex color a b' =
          Sum.elim (fun k => x (a, k)) (fun k => x (b', k)) := by
        funext z
        cases z <;> simp [edgeIndex, ha]
      rw [← heq]
      exact heval j
    · change ∀ j, MvPolynomial.eval
          (Sum.elim (fun k => x (b', k)) (fun k => x (a, k)))
          (genericPolynomial d ((algebraMap K L) ∘ c) j) = 0
      intro j
      have heq : x ∘ edgeIndex color a b' =
          Sum.elim (fun k => x (b', k)) (fun k => x (a, k)) := by
        funext z
        cases z <;> simp [edgeIndex, ha]
      rw [← heq]
      exact heval j
    · simp [ha, hb] at hs

open Classical in
/-- Every fixed-color polynomial fibre is finite over any extension of the
field of generic coefficients. -/
theorem copySystem_finite
    {F K L W : Type*} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b d : ℕ) (hb : G.edgeFinset.card = b)
    (c : (↥U × Monomial (Fin b ⊕ Fin b) d) → K)
    (hc : AlgebraicIndependent F c) (color : W → Bool)
    (hproper : ∀ a b', G.Adj a b' → color a ≠ color b')
    (hdegree : (b * (rootIndices U).card + 1) * b ≤ d + 1)
    (parameters : RoleCoordinate W b → L) :
    (polynomialOpenFibre (copySystemEqs G U b d c color)
      (copySystemNeqs (K := K) b color) parameters).Finite := by
  let A := polynomialOpenFibre (copySystemEqs G U b d c color)
    (copySystemNeqs (K := K) b color) parameters
  let root : W → Tagged b L := fun w => taggedMk (color w) (fun k => parameters (w, k))
  let cL := (algebraMap K L) ∘ c
  have hcL : AlgebraicIndependent F cL :=
    hc.map' (f := IsScalarTower.toAlgHom F K L) (FaithfulSMul.algebraMap_injective K L)
  have hfinite := generic_host_rooted_copies_finite G U hbalanced b d hb cL hcL root hdegree
  let f : A → (W ↪ Tagged b L) := fun x =>
    Classical.choose (copySystem_solution_embedding G U b d c color hproper parameters x x.property)
  have hf (x : A) : copyCoord (f x) = x.val ∧ f x ∈ rootedCopySet G U b d cL root :=
    Classical.choose_spec (copySystem_solution_embedding G U b d c color hproper parameters x x.property)
  have hinj : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    calc
      x.val = copyCoord (f x) := (hf x).1.symm
      _ = copyCoord (f y) := congrArg copyCoord heq
      _ = y.val := (hf y).1
  have hrange : (Set.range f).Finite := hfinite.subset (Set.range_subset_iff.mpr (fun x => (hf x).2))
  exact Set.finite_coe_iff.mp ((Set.finite_range_iff hinj).mp hrange)

open Classical in
/-- For each fixed coloring there is a uniform bound, independent of the root
tuple, on the number of distinct injective copies of that color. -/
theorem generic_host_fixed_color_uniform
    {F K W : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b d : ℕ) (hb : G.edgeFinset.card = b)
    (c : (↥U × Monomial (Fin b ⊕ Fin b) d) → K)
    (hc : AlgebraicIndependent F c) (color : W → Bool)
    (hdegree : (b * (rootIndices U).card + 1) * b ≤ d + 1) :
    ∃ N : ℕ, ∀ (root : W → Tagged b K) (f : Fin N → (W ↪ Tagged b K)),
      Function.Injective f →
      (∀ i, f i ∈ rootedCopySet G U b d c root ∧ copyColor (f i) = color) → False := by
  by_cases hproper : ∀ a b', G.Adj a b' → color a ≠ color b'
  · let : Algebra F (UltraField K) := Algebra.compHom (UltraField K) (algebraMap F K)
    let : SMul K (UltraField K) := (inferInstance : Algebra K (UltraField K)).toSMul
    let : SMul F (UltraField K) := (inferInstance : Algebra F (UltraField K)).toSMul
    let : IsScalarTower F K (UltraField K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hfinite : ∀ parameters : RoleCoordinate W b → UltraField K,
        (polynomialOpenFibre (copySystemEqs G U b d c color)
          (copySystemNeqs (K := K) b color) parameters).Finite := by
      intro parameters
      exact copySystem_finite G U hbalanced b d hb c hc color hproper hdegree parameters
    obtain ⟨N, hN⟩ := polynomialOpenFibre_uniform
      (copySystemEqs G U b d c color) (copySystemNeqs (K := K) b color) hfinite
    refine ⟨N, ?_⟩
    intro root f hfinj hfm
    let S := rootedCopySet G U b d c root
    have hinj : Function.Injective (fun i => copyCoord (f i)) := by
      intro i j heq
      apply hfinj
      exact copyCoord_injOn_color S color (hfm i) (hfm j) heq
    obtain ⟨i, hi⟩ := hN (rootCoord root) (fun i => copyCoord (f i)) hinj
    exact hi (copySystem_source_mem G U b d c root color (f i) (hfm i).1 (hfm i).2)
  · refine ⟨1, ?_⟩
    intro root f _ hfm
    apply hproper
    intro a b' hab heq
    have h := hfm 0
    have hs := genericHost_adj_side_ne b d c (f 0 a) (f 0 b') (h.1.2 a b' hab)
    apply hs
    rw [show taggedSide (f 0 a) = color a from congrFun h.2 _,
      show taggedSide (f 0 b') = color b' from congrFun h.2 _]
    exact heq

#print axioms copySystem_source_mem
#print axioms copySystem_solution_embedding
#print axioms copySystem_finite
#print axioms generic_host_fixed_color_uniform

end E571LowerTrdeg
