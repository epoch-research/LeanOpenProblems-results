import Submission.StarWindowSchurMask

/-!
# Harmonic extension and the variational Schur form

Existence is proved by injectivity/surjectivity of a finite Dirichlet linear
map. Its kernel is zero by connectedness and a surviving boundary vertex.
Harmonic extensions minimize the actual quadratic energy. Thus `schurEnergy`
is a defined infimum with a proved minimizer, not a supplied Schur oracle.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators
noncomputable section

namespace StarWindow

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Agreement on all surviving original labels. -/
def BoundaryEq (Z : Finset V) (f g : V → ℝ) : Prop := ∀ v, v ∉ Z → f v = g v

/-- Extend a function on the mask by zero, as an actual linear map. -/
def zeroExtend (Z : Finset V) : (Z → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x v := if h : v ∈ Z then x ⟨v, h⟩ else 0
  map_add' x y := by
    funext v
    by_cases hv : v ∈ Z <;> simp [hv]
  map_smul' a x := by
    funext v
    by_cases hv : v ∈ Z <;> simp [hv]

@[simp] lemma zeroExtend_on (Z : Finset V) (x : Z → ℝ) (v : Z) :
    zeroExtend Z x v = x v := by simp [zeroExtend, v.property]

@[simp] lemma zeroExtend_off (Z : Finset V) (x : Z → ℝ) {v : V} (hv : v ∉ Z) :
    zeroExtend Z x v = 0 := by simp [zeroExtend, hv]

/-- The finite Dirichlet operator, using the ORIGINAL graph's Laplacian. -/
def dirichletMap (Z : Finset V) : (Z → ℝ) →ₗ[ℝ] (Z → ℝ) :=
  (LinearMap.pi fun v : Z => LinearMap.proj (v : V)).comp
    ((Matrix.toLin' (G.lapMatrix ℝ)).comp (zeroExtend Z))

@[simp] lemma dirichletMap_apply (Z : Finset V) (x : Z → ℝ) (v : Z) :
    dirichletMap G Z x v = ((G.lapMatrix ℝ).mulVec (zeroExtend Z x)) v := rfl

lemma harmonic_laplace_zero (Z : Finset V) (f : V → ℝ) (hf : HarmonicOn G Z f)
    {v : V} (hv : v ∈ Z) : ((G.lapMatrix ℝ).mulVec f) v = 0 := by
  rw [lapMatrix_mulVec_eq_degree_residual, residual, hf v hv, sub_self, mul_zero]

/-- A supported Dirichlet-kernel vector vanishes. This uses genuine graph connectedness. -/
lemma eq_zero_of_supported_laplace_zero (hconn : G.Connected) (Z : Finset V)
    (hsurvive : ∃ v, v ∉ Z) (f : V → ℝ)
    (hoff : ∀ v, v ∉ Z → f v = 0)
    (hon : ∀ v ∈ Z, ((G.lapMatrix ℝ).mulVec f) v = 0) : f = 0 := by
  have hE : energy G f = 0 := by
    rw [energy_eq_dotProduct, dotProduct]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : v ∈ Z
    · rw [hon v hv, mul_zero]
    · rw [hoff v hv, zero_mul]
  rw [energy_eq_lapMatrix] at hE
  have hconstant := (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable f).mp hE
  obtain ⟨w, hw⟩ := hsurvive
  funext v
  exact (hconstant v w (hconn.preconnected v w)).trans (hoff w hw)

lemma dirichletMap_injective (hconn : G.Connected) (Z : Finset V)
    (hsurvive : ∃ v, v ∉ Z) : Function.Injective (dirichletMap G Z) := by
  have hker (x : Z → ℝ) (hx : dirichletMap G Z x = 0) : x = 0 := by
    have hz : zeroExtend Z x = 0 := eq_zero_of_supported_laplace_zero G hconn Z hsurvive
      (zeroExtend Z x) (fun _ hv => zeroExtend_off Z x hv) (by
        intro v hv
        have h := congrFun hx ⟨v, hv⟩
        exact h)
    funext v
    have h := congrFun hz (v : V)
    simpa using h
  intro x y hxy
  have hz : dirichletMap G Z (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hker _ hz)

/-- An actual harmonic extension exists. Positivity is needed only on the masked rows. -/
theorem exists_harmonic_extension (hconn : G.Connected) (Z : Finset V)
    (hsurvive : ∃ v, v ∉ Z) (hdegree : ∀ v ∈ Z, G.degree v ≠ 0) (f : V → ℝ) :
    ∃ z : V → ℝ, BoundaryEq Z z f ∧ HarmonicOn G Z z := by
  let b : V → ℝ := fun v => if v ∈ Z then 0 else f v
  have hsurj := LinearMap.injective_iff_surjective.mp
    (dirichletMap_injective G hconn Z hsurvive)
  obtain ⟨x, hx⟩ := hsurj (fun v : Z => -((G.lapMatrix ℝ).mulVec b) v)
  refine ⟨b + zeroExtend Z x, ?_, ?_⟩
  · intro v hv
    simp [b, hv]
  · intro v hv
    have hxv := congrFun hx ⟨v, hv⟩
    have hL : ((G.lapMatrix ℝ).mulVec (b + zeroExtend Z x)) v = 0 := by
      rw [Matrix.mulVec_add, Pi.add_apply]
      change ((G.lapMatrix ℝ).mulVec b) v + dirichletMap G Z x ⟨v, hv⟩ = 0
      rw [hxv]
      ring
    rw [lapMatrix_mulVec_eq_degree_residual] at hL
    have hd : (G.degree v : ℝ) ≠ 0 := by exact_mod_cast hdegree v hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hL).resolve_left hd)

/-- Uniqueness is proved, not used as a property of an unspecified solver. -/
theorem harmonic_extension_unique (hconn : G.Connected) (Z : Finset V)
    (hsurvive : ∃ v, v ∉ Z) (f z z' : V → ℝ)
    (hz : BoundaryEq Z z f) (hz' : BoundaryEq Z z' f)
    (hhar : HarmonicOn G Z z) (hhar' : HarmonicOn G Z z') : z = z' := by
  apply sub_eq_zero.mp
  apply eq_zero_of_supported_laplace_zero G hconn Z hsurvive
  · intro v hv
    simp [hz v hv, hz' v hv]
  · intro v hv
    rw [Matrix.mulVec_sub, Pi.sub_apply, harmonic_laplace_zero G Z z hhar hv,
      harmonic_laplace_zero G Z z' hhar' hv, sub_self]

/-- The harmonic cross term is zero for a perturbation supported on the mask. -/
lemma harmonic_cross_eq_zero (Z : Finset V) (z u : V → ℝ)
    (hz : HarmonicOn G Z z) (hu : ∀ v, v ∉ Z → u v = 0) :
    dotProduct u ((G.lapMatrix ℝ).mulVec z) = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : v ∈ Z
  · rw [harmonic_laplace_zero G Z z hz hv, mul_zero]
  · rw [hu v hv, zero_mul]

/-- Exact Dirichlet energy decomposition. No inverse matrix or existence axiom is needed. -/
lemma harmonic_energy_decomposition (Z : Finset V) (z g : V → ℝ)
    (hz : HarmonicOn G Z z) (hboundary : BoundaryEq Z g z) :
    energy G g = energy G z + energy G (g - z) := by
  have hc : dotProduct (g - z) ((G.lapMatrix ℝ).mulVec z) = 0 :=
    harmonic_cross_eq_zero G Z z (g - z) hz (by
      intro v hv
      simp [hboundary v hv])
  have h := energy_add G z (g - z)
  rw [hc, mul_zero, add_zero] at h
  have he : z + (g - z) = g := by ext v; simp
  rwa [he] at h

theorem harmonic_energy_minimizes (Z : Finset V) (z g : V → ℝ)
    (hz : HarmonicOn G Z z) (hboundary : BoundaryEq Z g z) : energy G z ≤ energy G g := by
  rw [harmonic_energy_decomposition G Z z g hz hboundary]
  exact le_add_of_nonneg_right (energy_nonneg G _)

/-- The variational Schur energy on surviving labels; values of `f` on `Z` are ignored. -/
def schurEnergy (Z : Finset V) (f : V → ℝ) : ℝ :=
  sInf (energy G '' {g | BoundaryEq Z g f})

lemma boundary_energies_nonempty (Z : Finset V) (f : V → ℝ) :
    (energy G '' {g | BoundaryEq Z g f}).Nonempty :=
  ⟨energy G f, ⟨f, (fun _ _ => rfl), rfl⟩⟩

lemma boundary_energies_bddBelow (Z : Finset V) (f : V → ℝ) :
    BddBelow (energy G '' {g | BoundaryEq Z g f}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨g, _, rfl⟩
  exact energy_nonneg G g

/-- The infimum is attained by every harmonic extension, with its actual energy. -/
theorem schurEnergy_eq_harmonic (Z : Finset V) (f z : V → ℝ)
    (hboundary : BoundaryEq Z z f) (hz : HarmonicOn G Z z) :
    schurEnergy G Z f = energy G z := by
  apply le_antisymm
  · exact csInf_le (boundary_energies_bddBelow G Z f) ⟨z, hboundary, rfl⟩
  · apply le_csInf (boundary_energies_nonempty G Z f)
    rintro _ ⟨g, hg, rfl⟩
    exact harmonic_energy_minimizes G Z z g hz (fun v hv => (hg v hv).trans (hboundary v hv).symm)

/-- Masked graph energy only sees the surviving labels. -/
lemma puncture_energy_congr (Z : Finset V) {f g : V → ℝ} (h : BoundaryEq Z f g) :
    energy (puncture G Z) f = energy (puncture G Z) g := by
  unfold energy starEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  by_cases he : (puncture G Z).Adj v w
  · simp only [edgeEnergy, if_pos he, h v he.2.1, h w he.2.2]
  · simp only [edgeEnergy, if_neg he]

/-- Variational Schur comparison on ALL boundary data. The extension is now produced by the proof. -/
theorem schur_mask_comparison (hconn : G.Connected) (Z : Finset V)
    (hsurvive : ∃ v, v ∉ Z) (hpositive : ∀ v ∈ Z, G.degree v ≠ 0)
    {ε ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdegree : ∀ w, maskDegree G Z w ≤ ρ * (G.degree w : ℝ))
    (hmask : ∀ f, smoothedMask G Z f ≤ ε * energy G f) (f : V → ℝ) :
    (1 - 2 * ε - 4 * ρ) * schurEnergy G Z f ≤ energy (puncture G Z) f ∧
      energy (puncture G Z) f ≤ schurEnergy G Z f := by
  obtain ⟨z, hb, hz⟩ := exists_harmonic_extension G hconn Z hsurvive hpositive f
  rw [schurEnergy_eq_harmonic G Z f z hb hz]
  rw [← puncture_energy_congr G Z hb]
  exact harmonic_mask_comparison G Z z hz hρ hdegree (hmask z)

/-- Full corrected-S* comparison, with one original-reference committed-edge subtraction. -/
theorem schur_mask_current_comparison (hconn : G.Connected)
    (J : SimpleGraph V) [DecidableRel J.Adj] (Z : Finset V)
    (hsurvive : ∃ v, v ∉ Z) (hpositive : ∀ v ∈ Z, G.degree v ≠ 0)
    {ε ρ θ : ℝ} (hρ : 0 ≤ ρ)
    (hdegree : ∀ w, maskDegree G Z w ≤ ρ * (G.degree w : ℝ))
    (hmask : ∀ f, smoothedMask G Z f ≤ ε * energy G f)
    (hcommitted : ∀ f, energy J f ≤ θ * energy G f) (f : V → ℝ) :
    (1 - 2 * ε - 4 * ρ - θ) * schurEnergy G Z f ≤ energy (puncture (G \ J) Z) f := by
  obtain ⟨z, hb, hz⟩ := exists_harmonic_extension G hconn Z hsurvive hpositive f
  rw [schurEnergy_eq_harmonic G Z f z hb hz]
  rw [← puncture_energy_congr (G \ J) Z hb]
  exact harmonic_mask_current_comparison G J Z z hz hρ hdegree (hmask z) (hcommitted z)

end StarWindow
