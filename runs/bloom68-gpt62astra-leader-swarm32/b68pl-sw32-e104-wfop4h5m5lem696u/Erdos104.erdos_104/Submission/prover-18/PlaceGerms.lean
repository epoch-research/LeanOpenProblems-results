import Submission.PlaceParam

/-! # Simultaneous specialization of finite systems of field equations at a place

The canonical meromorphic representatives sum the absolute Laurent series on a punctured
disc. Grouping the absolutely convergent product along integral antidiagonals proves that
the map to complex germs is a ring homomorphism, not merely an element-by-element realization.
-/

noncomputable section
open Polynomial HahnSeries Filter Finset
open scoped PowerSeries LaurentSeries RatFunc IntermediateField Topology NNReal

namespace Erdos104.PlaceShift

def term (f : ℂ⸨X⸩) (z : ℂ) (j : ℤ) := f.coeff j * z^j

/-- Absolute Laurent summation on a sufficiently small ordinary punctured disc. -/
lemma eventually_hasSum (f : ℂ⸨X⸩) (h : IsAlgebraic (RatFunc ℂ) f) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), HasSum (term f z) (specialize f z) := by
  let p := f.powerSeriesPart
  obtain ⟨r,hr,hs⟩ := algebraic_summable (algebraic_part _ h)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0 < (r:ℝ) from hr)] with z hz hn
  change z ≠ 0 at hn
  have hzr : ‖z‖ ≤ r := (by simpa [Metric.mem_ball] using hz : ‖z‖ < r).le
  have hs' : Summable (fun n => ‖PowerSeries.coeff n p*z^n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
    intro n; rw [norm_mul, norm_pow]; gcongr
  have he : ∀ n : ℕ, term f z (f.order + n) = z^f.order * (PowerSeries.coeff n p * z^n) := by
    intro n; rw [term, zpow_add₀ hn, zpow_natCast, LaurentSeries.powerSeriesPart_coeff]; ring
  let i (n : ℕ) := f.order + n
  have hi : Function.Injective i := fun a b h => by simpa [i] using h
  apply (hi.hasSum_iff _).mp
  · have heq : (circleSeries p).sum z = ∑' n, PowerSeries.coeff n p * z^n := by
      change FormalMultilinearSeries.ofScalarsSum _ _ = _
      simp [FormalMultilinearSeries.ofScalars_sum_eq]
    change HasSum (term f z ∘ i) (z ^ f.order * (circleSeries p).sum z)
    rw [heq]
    exact (hs'.of_norm.hasSum.mul_left _).congr_fun he
  · intro j hj
    have hj' : j < f.order := by
      by_contra! hle; exact hj ⟨(j-f.order).toNat, by dsimp [i]; omega⟩
    simp [term, HahnSeries.coeff_eq_zero_of_lt_order hj']

lemma specialize_add (f g : ℂ⸨X⸩) (hf : IsAlgebraic (RatFunc ℂ) f) (hg : IsAlgebraic (RatFunc ℂ) g) :
    specialize (f+g) =ᶠ[𝓝[≠] (0:ℂ)] specialize f + specialize g := by
  filter_upwards [eventually_hasSum f hf, eventually_hasSum g hg, eventually_hasSum _ (hf.add hg)]
    with z h₁ h₂ h₃
  exact h₃.unique <| (h₁.add h₂).congr_fun fun j => by simp [term, add_mul]

/-- Cauchy product indexed by integers; the fiber of addition has finite coefficient support. -/
lemma term_fiber (f g : ℂ⸨X⸩) {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    (∑' v : ((fun v : ℤ × ℤ => v.1+v.2) ⁻¹' {n} : Set (ℤ × ℤ)), term f z v.1.1 * term g z v.1.2) =
      term (f*g) z n := by
  classical
  let S := Finset.antidiagonal f.isPWO_support g.isPWO_support n
  let p := fun v : ℤ × ℤ => v ∈ ((fun v => v.1+v.2) ⁻¹' {n} : Set (ℤ × ℤ))
  let I := S.subtype p
  have hm : ∀ v∈S, p v := fun v h => (Finset.mem_antidiagonal.mp h).2.2
  rw [tsum_eq_sum (s := I) (fun v hv => ?_)]
  · change (∑ v ∈ S.subtype p, (fun a : ℤ × ℤ => term f z a.1 * term g z a.2) v.val) = _
    rw [sum_subtype_of_mem (fun a : ℤ×ℤ => term f z a.1 * term g z a.2) hm]
    change _ = (f*g).coeff n * z^n
    rw [HahnSeries.coeff_mul, sum_mul]
    apply sum_congr rfl; intro v hv
    have e := (Finset.mem_antidiagonal.mp hv).2.2
    simp only [term, ←e, zpow_add₀ hz]; ring
  · have hh : v.1 ∉ S := by simpa [I] using hv
    by_cases h₁ : f.coeff v.1.1=0
    · simp [term,h₁]
    · have h₂ : g.coeff v.1.2=0 := by
        by_contra e; exact hh ((Finset.mem_antidiagonal).mpr ⟨f.mem_support _ |>.mpr h₁,
          g.mem_support _ |>.mpr e, v.2⟩)
      simp [term,h₂]

lemma specialize_mul (f g : ℂ⸨X⸩) (hf : IsAlgebraic (RatFunc ℂ) f) (hg : IsAlgebraic (RatFunc ℂ) g) :
    specialize (f*g) =ᶠ[𝓝[≠] (0:ℂ)] specialize f * specialize g := by
  filter_upwards [self_mem_nhdsWithin, eventually_hasSum f hf, eventually_hasSum g hg,
    eventually_hasSum _ (hf.mul hg)] with z hz h₁ h₂ h₃
  have H := (h₁.mul h₂ (summable_mul_of_summable_norm (summable_norm_iff.mpr h₁.summable)
    (summable_norm_iff.mpr h₂.summable))).tsum_fiberwise (fun v : ℤ × ℤ => v.1+v.2)
  exact h₃.unique (H.congr_fun fun n => (term_fiber f g hz n).symm)

lemma specialize_single (m : ℤ) (c z : ℂ) : specialize (HahnSeries.single m c) z = c * z^m := by
  by_cases hc : c=0
  · rw [hc]; simp [specialize, circleSeries, FormalMultilinearSeries.sum]
  have h : LaurentSeries.powerSeriesPart (HahnSeries.single m c : ℂ⸨X⸩) = PowerSeries.C c := by
    ext n; rw [LaurentSeries.powerSeriesPart_coeff, HahnSeries.order_single hc, HahnSeries.coeff_single,
      PowerSeries.coeff_C]; simp [eq_comm]
  rw [specialize, h, HahnSeries.order_single hc]
  change z^m * FormalMultilinearSeries.ofScalarsSum _ _ = _
  rw [FormalMultilinearSeries.ofScalars_sum_eq]; simp [PowerSeries.coeff_C, mul_comm]

lemma specialize_C (c z : ℂ) : specialize (HahnSeries.C c) z = c := by
  simpa only [zpow_zero, mul_one,HahnSeries.C_apply] using specialize_single 0 c z

lemma specialize_one (z : ℂ) : specialize 1 z = 1 := by simpa using specialize_C 1 z

lemma specialize_zero (z : ℂ) : specialize 0 z = 0 := by simpa using specialize_C 0 z

/-- Algebraic Laurent series, i.e. the relative algebraic closure of the rational field. -/
abbrev AlgLaurent := algebraicClosure (RatFunc ℂ) ℂ⸨X⸩

/-- Germs on the punctured plane near the origin. -/
abbrev Germ₀ := (𝓝[≠] (0:ℂ)).Germ ℂ

/-- Algebraic Laurent series specialize to complex punctured germs compatibly with field equations. -/
def toGerm : AlgLaurent →+* Germ₀ where
  toFun f := ↑(specialize f)
  map_zero' := by change Germ.ofFun (specialize 0) = Germ.ofFun (0 : ℂ → ℂ); exact Germ.coe_eq.mpr (Eventually.of_forall specialize_zero)
  map_one' := by change Germ.ofFun (specialize 1) = Germ.ofFun (1 : ℂ → ℂ); exact Germ.coe_eq.mpr (Eventually.of_forall specialize_one)
  map_add' f g := by
    change Germ.ofFun (specialize ((f:ℂ⸨X⸩) + g)) = Germ.ofFun (specialize f + specialize g)
    exact Germ.coe_eq.mpr (specialize_add _ _ (mem_algebraicClosure_iff.mp f.prop) (mem_algebraicClosure_iff.mp g.prop))
  map_mul' f g := by
    change Germ.ofFun (specialize ((f:ℂ⸨X⸩)*g)) = Germ.ofFun (specialize f * specialize g)
    exact Germ.coe_eq.mpr (specialize_mul _ _ (mem_algebraicClosure_iff.mp f.prop) (mem_algebraicClosure_iff.mp g.prop))

/-- Reciprocals agree even though arbitrary punctured germs need not form a field. -/
lemma specialize_inv (x : AlgLaurent) :
    specialize ((x:ℂ⸨X⸩)⁻¹) =ᶠ[𝓝[≠] (0:ℂ)] (specialize x)⁻¹ := by
  by_cases hx : (x:ℂ⸨X⸩)=0
  · filter_upwards with z; simp [hx, specialize_zero]
  have h := specialize_mul x x⁻¹ (mem_algebraicClosure_iff.mp x.prop) (mem_algebraicClosure_iff.mp (x⁻¹).prop)
  change specialize ((x:ℂ⸨X⸩)*(x:ℂ⸨X⸩)⁻¹) =ᶠ[_] _ at h
  filter_upwards [h] with z hz
  change specialize _ z = (specialize _ z)⁻¹
  simp only [mul_inv_cancel₀ hx, specialize_one, Pi.mul_apply] at hz
  exact eq_inv_of_mul_eq_one_right hz.symm

end Erdos104.PlaceShift

namespace Erdos104.PlaceDigits.Chart
open PlaceShift
variable {R L : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R] (s : Chart ℂ R)
    [Field L] [Algebra R L] [IsFractionRing R L] [Algebra ℂ L] [IsScalarTower ℂ R L]

/-- Every algebraic function field over the uniformizer has an injective ring hom to
ordinary meromorphic representatives modulo agreement on a punctured neighborhood. -/
def placeGerm [Algebra.IsAlgebraic ℂ⟮algebraMap R L s.π⟯ L] : L →+* Germ₀ :=
  toGerm.comp ((s.toLaurent L).codRestrict AlgLaurent fun x => mem_algebraicClosure_iff.mpr
    (s.toLaurent_isAlgebraic _ (Algebra.IsAlgebraic.isAlgebraic x)))

lemma placeGerm_apply [Algebra.IsAlgebraic ℂ⟮algebraMap R L s.π⟯ L] (x : L) :
    s.placeGerm (L:=L) x = Germ.ofFun (s.complexRep x) := rfl

lemma placeGerm_const [Algebra.IsAlgebraic ℂ⟮algebraMap R L s.π⟯ L] (a : ℂ) :
    s.placeGerm (algebraMap ℂ L a) = Germ.ofFun (fun _ => a) := by
  rw [s.placeGerm_apply]; apply Germ.coe_eq.mpr; filter_upwards with z
  simp [complexRep, s.toLaurent_const, specialize_single]

lemma placeGerm_uniformizer [Algebra.IsAlgebraic ℂ⟮algebraMap R L s.π⟯ L] :
    s.placeGerm (algebraMap R L s.π) = Germ.ofFun (id : ℂ→ℂ) := by
  rw [s.placeGerm_apply]; apply Germ.coe_eq.mpr; filter_upwards with z
  simp [complexRep, s.toLaurent_pi, specialize_single]

end Erdos104.PlaceDigits.Chart
