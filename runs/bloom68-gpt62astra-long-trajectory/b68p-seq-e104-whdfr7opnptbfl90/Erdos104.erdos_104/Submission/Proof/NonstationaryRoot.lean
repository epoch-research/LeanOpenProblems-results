import Mathlib

/-! # Specializing a polynomial with a simple root in real sequence germs

After denominators have been cleared, only two tests need to be sampled together:
the polynomial vanishes and its formal derivative does not. At that real sample
the polynomial takes both signs. The two strict tests survive a perturbation of
the parameters into the dense set of rationally algebraically independent tuples.
-/

namespace Audit104.Nonstationary
noncomputable section
open Filter Polynomial Set
open scoped Topology

abbrev RealGerm := Germ (hyperfilter ℕ).toFilter ℝ
abbrev seqHom : (ℕ → ℝ) →+* RealGerm := Germ.coeRingHom _

private theorem continuous_parameter {ι : Type*} (p : MvPolynomial ι ℚ) :
    Continuous fun t : ι → ℝ ↦ MvPolynomial.aeval t p := by
  simpa only [MvPolynomial.aeval_def, MvPolynomial.eval_map] using
    (p.map (algebraMap ℚ ℝ)).continuous_eval

/-- In particular, the perturbation assertion includes the empty parameter tuple. -/
theorem dense_independent {ι : Type*} [Fintype ι] :
    Dense {t : ι → ℝ | AlgebraicIndependent ℚ t} := by
  classical
  let P := MvPolynomial ι ℚ
  have : Countable P := AddMonoidAlgebra.coeff_injective.countable
  let U (p : {p : P // p ≠ 0}) := {t : ι → ℝ | MvPolynomial.aeval t p.val ≠ 0}
  have ho (p) : IsOpen (U p) := isOpen_ne_fun (continuous_parameter _) continuous_const
  have hd (p) : Dense (U p) := by
    apply dense_iff_inter_open.mpr
    rintro V hV ⟨x, hx⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hV x hx
    by_contra hempty
    apply p.property
    apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
    rw [map_zero]
    apply MvPolynomial.funext_set (fun i ↦ Metric.ball (x i) r)
      (fun i ↦ infinite_of_mem_nhds _ (Metric.ball_mem_nhds (x i) hr))
    intro y hy
    rw [← ball_pi x hr] at hy
    simp only [map_zero, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact not_not.mp fun hn ↦ hempty ⟨y, hsub hy, hn⟩
  apply (dense_iInter_of_isOpen ho hd).mono
  intro t ht
  apply algebraicIndependent_iff.mpr
  intro p he
  by_contra hp
  exact (mem_iInter.mp ht ⟨p,hp⟩) he

/-- Nested polynomial evaluation, with a tuple of parameters and one root variable. -/
def specialize {ι A : Type*} [CommRing A] [Algebra ℚ A]
    (P : (MvPolynomial ι ℚ)[X]) (t : ι → A) (x : A) : A :=
  P.eval₂ (MvPolynomial.aeval t).toRingHom x

theorem map_specialize {ι A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (P : (MvPolynomial ι ℚ)[X]) (t : ι → A) (x : A) :
    f (specialize P t x) = specialize P (fun i ↦ f (t i)) (f x) := by
  have he : f.toRingHom.comp (MvPolynomial.aeval t).toRingHom =
      (MvPolynomial.aeval fun i ↦ f (t i)).toRingHom :=
    RingHom.ext (MvPolynomial.comp_aeval_apply t f)
  exact (P.hom_eval₂ _ f.toRingHom x).trans (by rw [he]; rfl)

private theorem continuous_specialize {ι : Type*} (P : (MvPolynomial ι ℚ)[X]) (x : ℝ) :
    Continuous fun t : ι → ℝ ↦ specialize P t x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [specialize, eval₂_add, Pi.add_def] using hp.add hq
  | monomial n p =>
    simpa only [specialize, eval₂_monomial, Pi.mul_def, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] using (continuous_parameter p).mul (continuous_const (y := x^n))

private theorem signs_of_simple_root (p : ℝ[X]) {x : ℝ} (he : p.eval x = 0)
    (hd : p.derivative.eval x ≠ 0) : (∃ a, p.eval a < 0) ∧ ∃ b, 0 < p.eval b := by
  constructor
  · by_contra! h
    exact hd ((show IsLocalMin (fun a ↦ p.eval a) x from
      .of_forall (fun a ↦ by simpa only [he] using h a)).hasDerivAt_eq_zero (p.hasDerivAt x))
  · by_contra! h
    exact hd ((show IsLocalMax (fun a ↦ p.eval a) x from
      .of_forall (fun a ↦ by simpa only [he] using h a)).hasDerivAt_eq_zero (p.hasDerivAt x))

private theorem rep (x : RealGerm) : ∃ f : ℕ → ℝ, seqHom f = x := Quotient.exists_rep x

private theorem specialize_seq {ι : Type*} (P : (MvPolynomial ι ℚ)[X]) (t : ι → ℕ → ℝ)
    (x : ℕ → ℝ) : seqHom (fun n ↦ specialize P (fun i ↦ t i n) (x n)) =
      specialize P (fun i ↦ seqHom (t i)) (seqHom x) := by
  refine Eq.trans ?_ (map_specialize seqHom.toRatAlgHom P t x)
  apply congrArg seqHom
  exact funext fun n ↦ (map_specialize (Pi.evalAlgHom ℚ (fun _ : ℕ ↦ ℝ) n) P t x).symm

/-- The root equation at an independent tuple, without any transfer principle for
real closed fields. This is not an order embedding of the field of germs. -/
theorem specialize_simple_root {ι : Type*} [Fintype ι] (P : (MvPolynomial ι ℚ)[X])
    (t : ι → RealGerm) (x : RealGerm) (he : specialize P t x = 0)
    (hd : specialize P.derivative t x ≠ 0) :
    ∃ (u : ι → ℝ) (y : ℝ), AlgebraicIndependent ℚ u ∧ specialize P u y = 0 := by
  choose T hT using fun i ↦ rep (t i)
  obtain ⟨xx, hX⟩ := rep x
  let v (n : ℕ) i := T i n
  have ev (Q : (MvPolynomial ι ℚ)[X]) :
      seqHom (fun n ↦ specialize Q (v n) (xx n)) = specialize Q t x := by
    simpa only [v, hT, hX] using specialize_seq Q T xx
  have h₀ : ∀ᶠ n in hyperfilter ℕ, specialize P (v n) (xx n) = 0 :=
    Germ.coe_eq.mp ((ev P).trans he)
  have h₁ : ∀ᶠ n in hyperfilter ℕ, specialize P.derivative (v n) (xx n) ≠ 0 :=
    Ultrafilter.eventually_not.mpr fun hn ↦ hd ((ev _).symm.trans (Germ.coe_eq.mpr hn))
  obtain ⟨n,hn₀,hn₁⟩ := (h₀.and h₁).exists
  let poly (u : ι → ℝ) := P.map (MvPolynomial.aeval u).toRingHom
  obtain ⟨⟨a,ha⟩,b,hb⟩ := signs_of_simple_root (poly (v n))
    ((eval_map ..).trans hn₀) (by simpa only [poly, derivative_map, eval_map, specialize] using hn₁)
  let V := {u : ι → ℝ | specialize P u a < 0 ∧ 0 < specialize P u b}
  have hopen : IsOpen V := (isOpen_lt (continuous_specialize P a) continuous_const).inter
    (isOpen_lt continuous_const (continuous_specialize P b))
  obtain ⟨u,hu,hu₁,hu₂⟩ := dense_independent.exists_mem_open hopen
    ⟨v n, by simpa only [poly, eval_map, specialize, Set.mem_Icc] using ha, by simpa only [poly, eval_map, specialize, Set.mem_Icc] using hb⟩
  obtain ⟨y,hy⟩ := intermediate_value_univ a b (poly u).continuous
    (show 0 ∈ Icc ((poly u).eval a) ((poly u).eval b) by
      simpa only [poly, eval_map, specialize, Set.mem_Icc] using And.intro hu₁.le hu₂.le)
  exact ⟨u, y, hu, (eval_map ..).symm.trans hy⟩

end
end Audit104.Nonstationary
