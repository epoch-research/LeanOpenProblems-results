import Submission.MotionGerm24
/-!
# Uniform finite polynomial charts for the double generic motion

The construction is canonical in coefficient arrays. This matters when
incidence tests on limiting rows are pulled back to the finite templates.
-/
noncomputable section
namespace Erdos101.MaskModel24
open Filter MvPolynomial MotionGerm24
variable {I σ k : Type*} [Field k] [Finite σ]

/-- One finite monomial catalogue independent of all the varying coefficients
(including the varying input spatial index and the chosen moving row). -/
def exps (σ : Type*) [Finite σ] (d : ℕ) : Finset (σ →₀ ℕ) :=
  let S := {s : σ →₀ ℕ | s.sum (fun _ e => e) ≤ d}
  (show S.Finite by
    have H : {s : σ →₀ ℕ | ∀ i, s i ≤ d}.Finite :=
      (Set.Finite.pi' fun _ => Set.finite_le_nat d).preimage DFunLike.coe_injective.injOn
    apply H.subset
    intro s hs i
    exact (eq_or_ne (s i) 0).elim (fun e => e.trans_le (Nat.zero_le _))
      (fun e => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr e)).trans hs)).toFinset

@[simp] theorem mem_exps {m : σ →₀ ℕ} {d : ℕ} : m ∈ exps σ d ↔ m.sum (fun _ j => j) ≤ d := Set.Finite.mem_toFinset _

theorem support_le {d : ℕ} {p : MvPolynomial σ k} (hp : p.totalDegree ≤ d) : p.support ⊆ exps σ d :=
  fun _ hm => mem_exps.mpr ((Finset.le_sup (f := fun a : σ →₀ ℕ => a.sum fun _ e => e) hm).trans hp)

/-- Spatial germ of a uniformly bounded expression, with its coefficient
test definitional on the finite monomial catalogue. -/
def chart (l : Filter I) (d : ℕ) (p : I → MvPolynomial σ k) : MvPolynomial σ (Germ l k) :=
  ∑ m ∈ exps σ d, monomial m (Germ.ofFun fun i => coeff m (p i))

@[simp] theorem degree_chart (l : Filter I) (d : ℕ) (p : I → MvPolynomial σ k) :
    (chart l d p).totalDegree ≤ d := totalDegree_finsetSum_le fun _ hm => (totalDegree_monomial_le ..).trans (mem_exps.mp hm)

theorem as_family (l : Filter I) (d : ℕ) (p : I → MvPolynomial σ k) :
    chart l d p = MvPolynomial.map (Germ.coeRingHom l) (∑ m ∈ exps σ d, monomial m (fun i => coeff m (p i))) := by
  simp [chart]

theorem coord_chart (l : Filter I) {d : ℕ} {p : I → MvPolynomial σ k} (hp : ∀ i, (p i).totalDegree ≤ d) (m : σ →₀ ℕ) :
    coeff m (chart l d p) = Germ.ofFun (fun i => coeff m (p i)) := by
  classical
  by_cases h : m ∈ exps σ d
  · simp [chart, coeff_sum, coeff_monomial, h]
  · have hz i := notMem_support_iff.mp (fun q => h (support_le (hp i) q))
    simp [chart, coeff_sum, coeff_monomial, hz, h]
    rfl

theorem eval_chart (l : Filter I) {d : ℕ} {p : I → MvPolynomial σ k} (hp : ∀ i, (p i).totalDegree ≤ d) (x : I → σ → k) :
    eval (fun j => Germ.ofFun fun i => x i j) (chart l d p) = Germ.ofFun (fun i => eval (x i) (p i)) := by
  classical
  rw [as_family, eval_family]
  congr 1; funext i; congr 1
  simp only [map_sum,map_monomial,Pi.evalRingHom_apply]
  apply Eq.trans _ (support_sum_monomial_coeff (p i))
  exact (Finset.sum_subset (support_le (hp i)) (fun m _ hm => by simp [notMem_support_iff.mp hm])).symm

abbrev E (U : Ultrafilter I) (k : Type*) := Germ (U : Filter I) k
abbrev Omega (U : Ultrafilter I) (k : Type*) := Germ (hyperfilter ℕ : Filter ℕ) (E U k)

def ys (U : Ultrafilter I) (s : I → ℕ → σ → k) (t : ℕ) (j : σ) : E U k :=
  Germ.ofFun (fun i => s i t j)

def generic (U : Ultrafilter I) (s : I → ℕ → σ → k) (j : σ) : Omega U k :=
  Germ.ofFun (fun t => ys U s t j)

theorem generic_chart (U : Ultrafilter I) (s : I → ℕ → σ → k) {d : ℕ}
    {p : I → MvPolynomial σ k} (hp : ∀ i, (p i).totalDegree ≤ d) :
    aeval (generic U s) (chart U d p) = Germ.ofFun (fun t => (Germ.ofFun (fun i => eval (s i t) (p i)) : E U k)) := by
  have he := DFunLike.congr_fun (poly_germize (hyperfilter ℕ : Filter ℕ) (ys U s)).symm (chart U d p)
  change aeval (generic U s) (chart U d p) = Germ.ofFun _ at he
  apply he.trans
  apply congrArg (@Germ.ofFun ℕ (E U k) (hyperfilter ℕ : Filter ℕ))
  funext t
  exact eval_chart (U : Filter I) hp (fun i => s i t)

/-- The canonical expression chart has the nonlinearity of `motion_model`
while retaining each input coefficient as a spatially internal parameter. -/
theorem independent (U : Ultrafilter I) (s : I → ℕ → σ → k) {D : Type*} [Fintype D]
    {d : ℕ} {p : D → I → MvPolynomial σ k} (hp : ∀ j i, (p j i).totalDegree ≤ d) (cap : ℕ)
    (hc : ∀ (t : Finset ℕ), t.card = cap+1 → ∀ᶠ i in U,
      ∀ c : D → k, c ≠ 0 → ∃ u ∈ t, ∑ j, c j * eval (s i u) (p j i) ≠ 0) :
    LinearIndependent (E U k) (fun j => aeval (generic U s) (chart U d (p j))) := by
  simp_rw [fun j => generic_chart U s (hp j)]
  exact two_level_independent U _ cap hc

/-- The finitely generated intermediate field to which the generic seed
coordinates really belong. Uses only finitely many seed axes, not a bound on
the total number of template rows. -/
abbrev seedField (U : Ultrafilter I) (s : I → ℕ → σ → k) :=
  IntermediateField.adjoin (E U k) (Set.range (generic U s))

def seedElt (U : Ultrafilter I) (s : I → ℕ → σ → k) (j : σ) : seedField U s :=
  ⟨generic U s j, IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)⟩

instance seed_finite (U : Ultrafilter I) (s : I → ℕ → σ → k) : Algebra.EssFiniteType (E U k) (seedField U s) := by
  apply IntermediateField.essFiniteType_iff.mpr
  exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)

omit [Finite σ] in
@[simp] theorem coe_eval_seed (U : Ultrafilter I) (s : I → ℕ → σ → k) (q : MvPolynomial σ (E U k)) :
    (aeval (seedElt U s) q : seedField U s).val = aeval (generic U s) q := by
  change (seedField U s).val (aeval (seedElt U s) q) = _
  rw [comp_aeval_apply]
  rfl

def mono {R : Type*} [CommSemiring R] (v : σ → R) (a : σ →₀ ℕ) : R := ∏ j ∈ a.support, v j ^ a j

/-- Explicit canonical generic member after ANY map from the seed field.
`extSeed` can be (ψ ∘ seedElt U s) after choosing a curve embedding. -/
theorem eval₂_chart {M : Type*} [Field M] (U : Ultrafilter I) (f : E U k →+* M) (extSeed : σ → M)
    (p : I → MvPolynomial σ k) (d : ℕ) :
    eval₂Hom f extSeed (chart U d p) = ∑ m ∈ exps σ d, f (Germ.ofFun (fun i => coeff m (p i))) * mono extSeed m := by
  simp [chart,eval₂Hom_monomial,mono,Finsupp.prod]

/-- A single finitely generated space in the seed field contains ALL homogeneous
coordinates from all row sequences, before the generic curve embedding. -/
def space (U : Ultrafilter I) (s : I → ℕ → σ → k) (d : ℕ) : Submodule (E U k) (seedField U s) := by
  classical
  exact Submodule.span _ (↑((exps σ d).image (mono (seedElt U s))) : Set _)

theorem space_fg (U : Ultrafilter I) (s : I → ℕ → σ → k) (d : ℕ) : (space U s d).FG := by classical exact ⟨_,rfl⟩

theorem mem_space (U : Ultrafilter I) (s : I → ℕ → σ → k) (d : ℕ) (p : I → MvPolynomial σ k) :
    aeval (seedElt U s) (chart U d p) ∈ space U s d := by
  change eval₂Hom _ _ _ ∈ _
  rw [eval₂_chart]
  apply Submodule.sum_mem
  intro m hm
  rw [← Algebra.smul_def]
  classical
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hm))

theorem independent_seed (U : Ultrafilter I) (s : I → ℕ → σ → k) {D : Type*} [Fintype D]
    {d : ℕ} {p : D → I → MvPolynomial σ k} (hp : ∀ j i, (p j i).totalDegree ≤ d) (cap : ℕ)
    (hc : ∀ (t : Finset ℕ), t.card = cap+1 → ∀ᶠ i in U,
      ∀ c : D → k, c ≠ 0 → ∃ u ∈ t, ∑ j, c j * eval (s i u) (p j i) ≠ 0) :
    LinearIndependent (E U k) (fun j => aeval (seedElt U s) (chart U d (p j))) := by
  apply LinearIndependent.of_comp ((seedField U s).val.toLinearMap : _ →ₗ[E U k] _)
  simpa [Function.comp_def] using! independent U s hp cap hc

end Erdos101.MaskModel24
