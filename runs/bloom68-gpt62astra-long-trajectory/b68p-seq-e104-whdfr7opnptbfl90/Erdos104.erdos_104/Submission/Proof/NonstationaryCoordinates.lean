import Submission.Proof.NonstationaryField
import Submission.Proof.SecantFrames

/-! # Cartesian readout along a shrinking sequence

`coordinateField` adjoins *both* coordinates of *every* label. A single field
map gives all real coordinates. The polynomial kernel and the finite distance
tests are read at this one placement, not at one sample per pair.
-/

namespace Audit104.Nonstationary
noncomputable section
open Filter IntermediateField
open scoped Topology EuclideanGeometry

variable {ι : Type*}

/-- The rational field of the actual coordinate germs, inside the real ultrapower. -/
def coordinateGerm (a : ℕ → ι → ℝ²) (v : ι × Fin 2) : RealGerm := seqHom fun n ↦ a n v.1 v.2

def coordinateField (a : ℕ → ι → ℝ²) : IntermediateField ℚ RealGerm :=
  adjoin ℚ (Set.range (coordinateGerm a))

def coordinate (a : ℕ → ι → ℝ²) (v : ι × Fin 2) : coordinateField a :=
  ⟨coordinateGerm a v, subset_adjoin _ _ ⟨v, rfl⟩⟩

theorem exists_coordinate_embedding [Finite ι] (a : ℕ → ι → ℝ²) :
    Nonempty (coordinateField a →ₐ[ℚ] ℝ) := exists_real_hom_adjoin (Set.finite_range _)

variable {a : ℕ → ι → ℝ²} (f : coordinateField a →ₐ[ℚ] ℝ)

/-- An ordinary Euclidean point, not a pair of independent complex slots. -/
def placed (i : ι) : ℝ² := WithLp.toLp 2 fun k ↦ f (coordinate a (i,k))

@[simp] theorem placed_apply (i : ι) (k : Fin 2) : placed f i k = f (coordinate a (i,k)) := rfl

/-- Equality of the full rational polynomial kernels (and hence of all nonzero
polynomial tests), in the stated Cartesian coordinates. -/
theorem placed_relation_iff (p : MvPolynomial (ι × Fin 2) ℚ) :
    MvPolynomial.aeval (fun v : ι × Fin 2 ↦ placed f v.1 v.2) p = 0 ↔
      MvPolynomial.aeval (coordinateGerm a) p = 0 := by
  let g : coordinateField a →ₐ[ℚ] RealGerm := (algebraMap (coordinateField a) RealGerm).toRatAlgHom
  have h : g (MvPolynomial.aeval (coordinate a) p) = MvPolynomial.aeval (coordinateGerm a) p :=
    MvPolynomial.comp_aeval_apply (coordinate a) g p
  rw [show (fun v : ι × Fin 2 ↦ placed f v.1 v.2) = (fun v ↦ f (coordinate a v)) from rfl,
    ← MvPolynomial.comp_aeval_apply, map_eq_zero]
  exact (map_eq_zero g).symm.trans (iff_of_eq (congrArg (· = 0) h))

theorem cartesian_dist_sq (x y : ℝ²) :
    dist x y ^ 2 = (x 0-y 0)^2 + (x 1-y 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp only [Real.dist_eq, sq_abs]

def squared (a : ℕ → ι → ℝ²) (i j : ι) : coordinateField a :=
  (coordinate a (i,0) - coordinate a (j,0))^2 + (coordinate a (i,1) - coordinate a (j,1))^2

theorem squared_val (i j : ι) : ((squared a i j : coordinateField a) : RealGerm) =
    seqHom (fun n ↦ dist (a n i) (a n j)^2) :=
  Germ.coe_eq.mpr (.of_forall fun n ↦ (cartesian_dist_sq (a n i) (a n j)).symm)

theorem placed_dist_sq (i j : ι) : dist (placed f i) (placed f j)^2 = f (squared a i j) := by
  simp only [cartesian_dist_sq, placed_apply, squared, map_add, map_pow, map_sub]

/-- The exact positive and negative unit tests survive at one ordinary placement. -/
theorem placed_unit_iff (i j : ι) : dist (placed f i) (placed f j) = 1 ↔
    ∀ᶠ n in hyperfilter ℕ, dist (a n i) (a n j) = 1 := by
  simp_rw [← pow_eq_one_iff_of_nonneg (n := 2) dist_nonneg two_ne_zero]
  rw [placed_dist_sq, show f (squared a i j) = 1 ↔ squared a i j = 1 by
    rw [← f.injective.eq_iff, map_one]; rfl, ← Subtype.coe_inj, squared_val]
  exact Germ.coe_eq

theorem placed_ne_of_eventually_ne (i j : ι) (hn : ∀ᶠ n in hyperfilter ℕ, a n i ≠ a n j) :
    placed f i ≠ placed f j := by
  intro he
  have hz : f (squared a i j) = 0 := by rw [← placed_dist_sq, he, dist_self, zero_pow two_ne_zero]
  have h := congrArg Subtype.val ((map_eq_zero f).mp hz)
  rw [squared_val] at h
  obtain ⟨n, hne, hzero⟩ := (hn.and (Germ.coe_eq.mp h)).exists
  exact (pow_ne_zero 2 (dist_ne_zero.mpr hne)) hzero

/-- Over the rationals an algebraic real germ is constant on a filter set:
an annihilator has finitely many real roots. -/
theorem transcendental_vanishing {u : ℕ → ℝ} (ht : Tendsto u atTop (𝓝 0))
    (hn : ∀ᶠ n in hyperfilter ℕ, u n ≠ 0) : Transcendental ℚ (seqHom u) := by
  rintro ⟨p,hp,he⟩
  have h : seqHom (Polynomial.aeval u p) = 0 :=
    (Polynomial.aeval_algHom_apply seqHom.toRatAlgHom u p).symm.trans he
  rw [Polynomial.aeval_pi_apply u p] at h
  have hz : ∀ᶠ n in hyperfilter ℕ, Polynomial.aeval (u n) p = 0 := Germ.coe_eq.mp h
  have hr : ∀ᶠ n in hyperfilter ℕ, ∃ c ∈ p.rootSet ℝ, u n = c :=
    hz.mono fun n hn ↦ ⟨_, Polynomial.mem_rootSet.mpr ⟨hp, hn⟩, rfl⟩
  obtain ⟨c, _, hc⟩ := (Ultrafilter.eventually_exists_mem_iff (p.rootSet_finite ℝ)).mp hr
  have hc' : u =ᶠ[(hyperfilter ℕ).toFilter] fun _ ↦ c := hc
  have hc0 : c = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' hc'.symm)
    (ht.mono_left Nat.hyperfilter_le_atTop)
  obtain ⟨n, hn', he'⟩ := (hn.and hc).exists
  exact hn' (he'.trans hc0)

theorem placed_transcendental_sq (i j : ι) (ht : Tendsto (fun n ↦ dist (a n i) (a n j)) atTop (𝓝 0))
    (hn : ∀ᶠ n in hyperfilter ℕ, a n i ≠ a n j) :
    Transcendental ℚ (dist (placed f i) (placed f j)^2) := by
  rw [placed_dist_sq]
  intro halg
  have h := ((isAlgebraic_algHom_iff f f.injective).mp halg).algHom (coordinateField a).val
  change IsAlgebraic ℚ ((squared a i j : coordinateField a) : RealGerm) at h
  rw [squared_val] at h
  exact transcendental_vanishing (by simpa using ht.pow 2)
    (hn.mono fun _ hne ↦ pow_ne_zero 2 (dist_ne_zero.mpr hne)) h

end
end Audit104.Nonstationary
