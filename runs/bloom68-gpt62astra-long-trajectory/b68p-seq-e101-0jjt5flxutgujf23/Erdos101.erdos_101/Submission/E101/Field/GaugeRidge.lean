import Submission.E101.Field.GaugeMv
import Submission.E101.Analysis.RidgePolynomial

/-! # Reconstructing a vector polynomial from fixed four-code tuples

No integration or differentiation of the given field is needed here. At
one fixed true tuple apply the four-slope theorem to `(A·F,B·F)`. Scalar
polynomial readings form a submodule; spanning puts *every coordinate* in it.
We also recover the symbol at **each** fixed code having the ridge identity,
not just at the finitely many codes used for reconstruction.
-/

namespace E101.Gauge
open MeasureTheory Measure Matrix
noncomputable section
variable {b : ℕ} {F : Plane → Vec b}

/-- A fixed code has two finite offset functions. Neither a joint choice
of these functions across codes nor any moments are required. -/
def HasRidge (F : Plane → Vec b) (v : ℝ) (z : Vec b) : Prop :=
  ∃ f g : ℝ → ℝ, AEMeasurable f volume ∧ AEMeasurable g volume ∧
    ∀ᵐ q : Plane, z ⬝ᵥ F q = f (Ridge.normal v q) + q.1*g (Ridge.normal v q)

private theorem ridge_eq_nullMeasurable {v : ℝ} {z : Vec b} (mF : Measurable F) {f g : ℝ → ℝ}
    (mf : AEMeasurable f volume) (mg : AEMeasurable g volume) :
    NullMeasurableSet {q : Plane | z ⬝ᵥ F q = f (Ridge.normal v q) + q.1*g (Ridge.normal v q)} volume := by
  have m : Measurable (fun q => z ⬝ᵥ F q) := by unfold dotProduct; fun_prop
  have n := Ridge.quasiMeasurePreserving_normal v
  exact nullMeasurableSet_eq_fun m.aemeasurable
    ((mf.comp_quasiMeasurePreserving n).add (measurable_fst.aemeasurable.mul (mg.comp_quasiMeasurePreserving n)))

/-- Fubini interface for a measurable field: a.e. time on a.e. offset. -/
theorem hasRidge_of_linewise (mF : Measurable F) {v : ℝ} {z : Vec b} {f g : ℝ → ℝ}
    (mf : AEMeasurable f volume) (mg : AEMeasurable g volume)
    (h : ∀ᵐ x : ℝ, ∀ᵐ t : ℝ, z ⬝ᵥ F (t,x+v*t) = f x + t*g x) : HasRidge F v z := by
  refine ⟨f,g,mf,mg,(Ridge.ae_iff_ae_lines₀ v (ridge_eq_nullMeasurable mF mf mg)).mpr ?_⟩
  simpa [Ridge.normal] using h

/-- The second coefficient of the polynomial on a typical parallel line
vanishes, so (being independent of offset) it vanishes **universally**. -/
theorem HasRidge.symbol_eq_zero {P : QPoly b} {z : Vec b} {v : ℝ} (h : HasRidge F v z)
    (rep : F =ᵐ[volume] P.eval) : P.symbol v z = 0 := by
  obtain ⟨f,g,mf,mg,h⟩ := h
  have mP : Measurable P.eval := (QPoly.continuous_eval.comp (continuous_const.prodMk continuous_id)).measurable
  have hp : ∀ᵐ q, z ⬝ᵥ P.eval q = f (Ridge.normal v q) + q.1*g (Ridge.normal v q) := by
    filter_upwards [h,rep] with q eqn e using e ▸ eqn
  obtain ⟨x,hx⟩ := ((Ridge.ae_iff_ae_lines₀ v (ridge_eq_nullMeasurable mP mf mg)).mp hp).exists
  have ht : (fun t : ℝ => P.offset x z + t*P.slope x v z + t^2*P.symbol v z) =ᵐ[volume] fun t => f x+t*g x := by
    change ∀ᵐ t : ℝ, P.offset x z + t*P.slope x v z + t^2*P.symbol v z = f x+t*g x
    simpa [Ridge.normal,P.eval_wire] using hx
  have eqn := Measure.eq_of_ae_eq ht (by fun_prop) (by fun_prop)
  have H (t : ℝ) := congrFun eqn t
  linear_combination (H 1 + H (-1) - 2*H 0)/2

/-- In the coefficient chart, the support-symbol predicate is precisely the
fixed-code ridge test for the polynomial representative. -/
theorem QPoly.hasRidge_iff (P : QPoly b) (v : ℝ) (z : Vec b) : HasRidge P.eval v z ↔ P.symbol v z = 0 := by
  refine ⟨fun h => h.symbol_eq_zero .rfl,fun h => ?_⟩
  refine ⟨fun x => P.offset x z,fun x => P.slope x v z,?_,?_,ae_of_all _ fun q => ?_⟩
  · unfold offset; fun_prop
  · unfold slope; fun_prop
  · simpa [Ridge.normal] using P.affine_on_wire (Ridge.normal v q) v z h q.1

/-- Features whose reading against the field is a scalar bivariate polynomial
of total degree at most two, modulo plane null sets. -/
def polynomialReadings (F : Plane → Vec b) : Submodule ℝ (Vec b) where
  carrier := {z | ∃ p : QPoly.Bivariate, p.totalDegree ≤ 2 ∧
    ∀ᵐ q : Plane, z ⬝ᵥ F q = MvPolynomial.eval ![q.1,q.2] p}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro z w ⟨p,hp,ep⟩ ⟨r,hr,er⟩
    refine ⟨p+r,(MvPolynomial.totalDegree_add ..).trans (max_le hp hr),?_⟩
    filter_upwards [ep,er] with q eqp eqr; simp [add_dotProduct,eqp,eqr]
  smul_mem' := by
    rintro a z ⟨p,hp,ep⟩
    refine ⟨MvPolynomial.C a * p,(MvPolynomial.totalDegree_mul ..).trans (by simpa using hp),?_⟩
    filter_upwards [ep] with q eqn; simp [smul_dotProduct,eqn]

/-- Apply Ridge to one *fixed* tuple. The witnesses `A,B` need not form a
basis or come from the same choice of witnesses as any other tuple. -/
theorem polynomialReadings_of_row {v : Fin 4 → ℝ} {z : Fin 4 → Vec b} {A B : Vec b}
    (hv : Function.Injective v) (aff : ∀ i, z i = B-v i • A) (ridge : ∀ i, HasRidge F (v i) (z i)) :
    ∀ i, z i ∈ polynomialReadings F := by
  choose f g mf mg h using ridge
  let Z (q : Plane) : Plane := (A ⬝ᵥ F q, B ⬝ᵥ F q)
  have eqn (i : Fin 4) : ∀ᵐ q, Ridge.normal (v i) (Z q) = f i (Ridge.normal (v i) q) + q.1*g i (Ridge.normal (v i) q) := by
    simpa only [Z,Ridge.normal,aff i,sub_dotProduct,smul_dotProduct,smul_eq_mul] using h i
  obtain ⟨u,w,hu,hw,he⟩ := Ridge.ae_eq_polynomial_of_four_slopes hv mf mg eqn
  have hA : A ∈ polynomialReadings F := ⟨u,hu,he.mono fun q hq => congrArg Prod.fst hq⟩
  have hB : B ∈ polynomialReadings F := ⟨w,hw,he.mono fun q hq => congrArg Prod.snd hq⟩
  intro i; rw [aff i]; exact sub_mem hB ((polynomialReadings F).smul_mem _ hA)

/-- A spanning family suffices for *one* representative of the entire vector
field (including dimension zero). Null sets are combined only for the final
finite list of coordinates. -/
theorem exists_qpoly_of_spanning {T : Set (Vec b)} (spans : Submodule.span ℝ T = ⊤)
    (read : T ⊆ polynomialReadings F) : ∃ P : QPoly b, F =ᵐ[volume] P.eval := by
  have top : ⊤ ≤ polynomialReadings F := spans ▸ (Submodule.span_le.mpr read)
  have coord (j : Fin b) : Pi.single j 1 ∈ polynomialReadings F := top Submodule.mem_top
  choose p hp he using coord
  refine ⟨QPoly.ofMv p,?_⟩
  filter_upwards [ae_all_iff.mpr he] with q hq
  funext j; simpa only [single_dotProduct,one_mul,QPoly.eval_ofMv hp] using! hq j

end
end E101.Gauge
