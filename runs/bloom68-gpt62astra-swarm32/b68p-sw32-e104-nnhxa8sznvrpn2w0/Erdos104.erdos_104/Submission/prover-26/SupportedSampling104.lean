import Submission.CircleCommonThird104

/-! # Preparing a cubic true-circle sample from raw three-support data

The separating projection is chosen on the entire genuine primary pool before taking a
subarray or any sample. Starting from quadratic mark density we build the existing f456
cubic sampler, and return exactly the f468/f622 hypotheses (on that sampler, with the same
ordinary real support polynomials). The sequence entry works even when failures are sparse.
-/

noncomputable section
namespace Erdos104.ESCapture.SupportedSampling
open CircleCollisions8 ScalarProjection8 CircleThird Filter MvPolynomial Finset

abbrev Poly := MvPolynomial (Fin 2) ℝ

/-- Unprojected, finite stage density and support conditions. -/
structure Raw {W : Type*} (M : Marks W) (F : Fin 3 → Poly) (n D k : ℕ) : Prop where
  size : ∀ j, (M.sites.image (M.p j)).card ≤ n
  good : ∀ j, F j ≠ 0 ∧ (F j).totalDegree ≤ D
  van : ∀ j e, e ∈ M.sites → eval ![(M.p j e).1,(M.p j e).2] (F j) = 0
  many : n^2 ≤ k*M.sites.card

/-- The rational projection selected from the pool alone, independently of all polynomials,
classes, retained pairs and filters. This matters when reusing it in the second pass. -/
def slope {W : Type*} (M : Marks W) : ℚ := (exists_rat_injOn_ell M.pool).choose

theorem slope_separates {W : Type*} (M : Marks W) : Set.InjOn (ell (slope M)) ↑M.pool :=
  (exists_rat_injOn_ell M.pool).choose_spec

variable {I : Type*} {W : I → Type*} {U : Ultrafilter I} {N : I → ℕ}
  {M : (i : I) → Marks (W i)} {F : I → Fin 3 → Poly} {D k : ℕ}

abbrev projection (M : (i : I) → Marks (W i)) (i : I) : ℝ := slope (M i)
abbrev pairs (M : (i : I) → Marks (W i)) (i : I) := (M i).collisions

/-- Verbatim preconditions for the fixed-sampler circuit theorem. -/
structure Ready (U : Ultrafilter I) (N : I → ℕ) (M : (i : I) → Marks (W i))
    (F : I → Fin 3 → Poly) (D : ℕ) (τ : I → ℝ) (s : (i : I) → Finset (W i × W i)) : Prop where
  grow : Tendsto N U atTop
  subset : ∀ᶠ i in U, s i ⊆ (M i).collisions
  size : ∀ᶠ i in U, ∀ j : Fin 3, ((M i).sites.image ((M i).p j)).card ≤ N i
  separates : ∀ᶠ i in U, Set.InjOn (ell (τ i)) ↑(M i).pool
  cert : ∀ᶠ i in U, ∀ j, PrimaryEquationsOn (τ i) (F i j) D ((M i).sites.image ((M i).p j) : Set Pt)

/-- The same support certificates and projection can be retained after ANY thinning. No
assumption that a bad stage still has a nonempty set of actual witnesses. -/
theorem prepare (hg : Tendsto N U atTop) (h : ∀ᶠ i in U, Raw (M i) (F i) (N i) D k)
    {s : (i : I) → Finset (W i × W i)} (hs : ∀ᶠ i in U, s i ⊆ (M i).collisions) :
    Ready U N M F D (projection M) s := by
  refine ⟨hg, hs, h.mono fun _ hi => hi.size, .of_forall (fun i => slope_separates (M i)), ?_⟩
  filter_upwards [h] with i hi j
  refine primaryEquationsOn _ (hi.good j).1 (hi.good j).2 ?_
  intro p hp
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  exact hi.van _ _ he

/-- Finite Cauchy–Schwarz on true mark pairs, with the subtype cardinality expected by f456. -/
theorem cubic (h : ∀ᶠ i in U, Raw (M i) (F i) (N i) D k) :
    ∀ᶠ i in U, N i^3 ≤ k^2*Fintype.card ↥(pairs M i) := by
  filter_upwards [h] with i hi
  simpa only [Fintype.card_coe] using (M i).many hi.many (hi.size 2)

/-- The full first-pass ES sampler exists from ordinary quadratic density, with no choice of
an auxiliary class array. A second-pass sampler can instead be given to `prepare` directly. -/
def fullSampler (hg : Tendsto N U atTop) (h : ∀ᶠ i in U, Raw (M i) (F i) (N i) D k) :
    Sampler U N (fun i => ↥(pairs M i)) := Sampler.ofDense hg (cubic h)

/-- Interface expanded in raw types so consumers need not import a particular static-bound
namespace. This matches `SupportBootstrap.ThreeEstimate` with its `Size`, `Good`, `All`.
-/
def UniformEstimate : Prop := ∀ D k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ M : Marks Pt,
  (∀ j, (M.sites.image (M.p j)).card ≤ n) → ∀ F : Fin 3 → Poly,
  (∀ j, F j ≠ 0 ∧ (F j).totalDegree ≤ D) →
  (∀ j e, e ∈ M.sites → eval ![(M.p j e).1,(M.p j e).2] (F j) = 0) → k*M.sites.card ≤ n^2

/-- Negation of the eventual estimate does not give a bad array at every *original* scale.
For every lower bound i choose an actual bad scale `N i ≥ i`; this suffices for U-growth.
The same two natural numbers `D,k` work for the entire chosen sequence. -/
theorem countersequence (h : ¬ UniformEstimate) :
    ∃ (D k : ℕ) (N : ℕ → ℕ) (M : ℕ → Marks Pt) (F : ℕ → Fin 3 → Poly),
      Tendsto N atTop atTop ∧ ∀ i, Raw (M i) (F i) (N i) D k := by
  classical
  unfold UniformEstimate at h
  push Not at h
  obtain ⟨D,k,h⟩ := h
  have hbad := frequently_atTop.mp h
  choose N hN M hm F hf hv hmany using hbad
  exact ⟨D,k,N,M,F,tendsto_atTop.mpr (fun j => (eventually_ge_atTop j).mono (fun i hi => hi.trans (hN i))),
    fun i => ⟨hm i,hf i,hv i,(hmany i).le⟩⟩

/-- Uniform static-bound failure gives one named stage ultrafilter, a true pair sampler, and
all fixed-sampler geometric input predicates, keeping the original F_i and all genuine hits.
The generic coordinates use arbitrary later class labels on these same records. -/
theorem ready_of_not_uniform (h : ¬ UniformEstimate) :
    ∃ (D k : ℕ) (N : ℕ → ℕ) (M : ℕ → Marks Pt) (F : ℕ → Fin 3 → Poly),
      (∀ i, Raw (M i) (F i) (N i) D k) ∧ Ready (hyperfilter ℕ) N M F D (projection M) (pairs M) ∧
      Nonempty (Sampler (hyperfilter ℕ) N (fun i => ↥(pairs M i))) := by
  obtain ⟨D,k,N,M,F,hg,hr⟩ := countersequence h
  have hg' := hg.mono_left Nat.hyperfilter_le_atTop
  have hh : ∀ᶠ i in hyperfilter ℕ, Raw (M i) (F i) (N i) D k := .of_forall hr
  exact ⟨D,k,N,M,F,hr,prepare hg' hh (.of_forall fun _ => Subset.rfl),⟨fullSampler hg' hh⟩⟩

end Erdos104.ESCapture.SupportedSampling
