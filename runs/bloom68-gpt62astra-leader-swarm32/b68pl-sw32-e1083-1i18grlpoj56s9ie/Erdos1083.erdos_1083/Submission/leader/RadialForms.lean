import Submission.CurveCover3
import Submission.RadialAggregation

/-! Converting affine polynomial queries on a projective chart of directions to
 homogeneous cones and merging irreducible-query estimates. -/

namespace Erdos1083.RadialForms

open Finset MvPolynomial

variable {K σ : Type*} [Field K]

private theorem order_le_total {p : MvPolynomial σ K} (hp : p ≠ 0) :
    (p : MvPowerSeries σ K).order ≤ (p.totalDegree : ℕ∞) := by
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hp
  have h : (MvPowerSeries.coeff m) (p : MvPowerSeries σ K) ≠ 0 := by simpa using hm
  apply (MvPowerSeries.order_le h).trans
  have hdeg : m.degree ≤ p.totalDegree := le_totalDegree (mem_support_iff.mpr hm)
  exact_mod_cast hdeg

/-- Homogeneity says that the minimum degree of a nonzero coefficient reaches
 the polynomial's total (maximum) degree. -/
theorem homogeneous_iff_order {p : MvPolynomial σ K} :
    p.IsHomogeneous p.totalDegree ↔ (p.totalDegree : ℕ∞) ≤ (p : MvPowerSeries σ K).order := by
  constructor
  · intro h
    apply MvPowerSeries.nat_le_order; intro d hd
    simpa using h.coeff_eq_zero (ne_of_lt hd)
  · intro h d hd
    have ho := h.trans (MvPowerSeries.order_le (f := (p : MvPowerSeries σ K)) (d := d)
      (by simpa using hd))
    have hge : p.totalDegree ≤ d.degree := by exact_mod_cast ho
    have hle : d.degree ≤ p.totalDegree := le_totalDegree (mem_support_iff.mpr hd)
    simpa [← Finsupp.degree_eq_weight_one, Pi.one_def] using le_antisymm hle hge

/-- The positive-degree and negative-degree extremes both add under
 multiplication; a homogeneous nonzero product has homogeneous factors. -/
theorem homogeneous_factors {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hh : (p*q).IsHomogeneous (p*q).totalDegree) :
    p.IsHomogeneous p.totalDegree ∧ q.IsHomogeneous q.totalDegree := by
  have hp' := order_le_total hp
  have hq' := order_le_total hq
  obtain ⟨p₀, hp₀⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hp')
  obtain ⟨q₀, hq₀⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hq')
  have hsum := homogeneous_iff_order.mp hh
  rw [totalDegree_mul_of_isDomain hp hq, MvPolynomial.coe_mul, MvPowerSeries.order_mul,
    ← hp₀, ← hq₀] at hsum
  rw [←hp₀] at hp'; rw [←hq₀] at hq'
  norm_cast at hp' hq' hsum
  rw [homogeneous_iff_order, homogeneous_iff_order, ←hp₀, ←hq₀]
  exact_mod_cast (show p.totalDegree ≤ p₀ ∧ q.totalDegree ≤ q₀ by omega)

/-- An irreducible, homogeneous-factor cover of a homogeneous polynomial's
 zero set, with total degree cost bounded by the original degree. -/
theorem homogeneous_cover (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hhom : p.IsHomogeneous p.totalDegree) :
    ∃ F : Finset (MvPolynomial σ K),
      (∀ f ∈ F, Irreducible f ∧ f.IsHomogeneous f.totalDegree) ∧
      (∑ f ∈ F, f.totalDegree) ≤ p.totalDegree ∧
      ∀ x, eval x p = 0 → ∃ f ∈ F, eval x f = 0 := by
  classical
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (hp rfl)
  | unit p hu =>
    refine ⟨∅, by simp, by simp, fun x hx => False.elim ((hu.map (eval x)).ne_zero hx)⟩
  | mul p f hp₀ hf ih =>
    have ⟨hhf,hhp⟩ := homogeneous_factors hf.ne_zero hp₀ hhom
    rcases ih hp₀ hhp with ⟨F,hF,hd,hZ⟩
    refine ⟨insert f F, ?_, ?_, ?_⟩
    · intro g hg; rcases mem_insert.mp hg with rfl | hg
      · exact ⟨hf, hhf⟩
      · exact hF g hg
    · rw [totalDegree_mul_of_isDomain hf.ne_zero hp₀]
      by_cases hfin : f ∈ F
      · rw [insert_eq_of_mem hfin]; omega
      · rw [sum_insert hfin]; omega
    · intro x hx
      rw [map_mul, mul_eq_zero] at hx
      rcases hx with hx | hx
      · exact ⟨f, mem_insert_self .., hx⟩
      · rcases hZ x hx with ⟨g,hg,hgx⟩
        exact ⟨g, mem_insert_of_mem hg, hgx⟩

/-- Homogenize with `X 0` as the extra coordinate. -/
noncomputable def lift {d : ℕ} (p : MvPolynomial (Fin d) K) :
    MvPolynomial (Fin (d+1)) K :=
  ∑ i ∈ range (p.totalDegree + 1), X 0 ^ (p.totalDegree-i) *
    rename Fin.succ (homogeneousComponent i p)

theorem lift_homogeneous {d : ℕ} (p : MvPolynomial (Fin d) K) :
    (lift p).IsHomogeneous p.totalDegree := by
  apply IsHomogeneous.sum; intro i hi
  have hi' : i ≤ p.totalDegree := by simpa using hi
  simpa [Nat.sub_add_cancel hi'] using (isHomogeneous_X_pow (R := K) (0 : Fin (d+1)) (p.totalDegree-i)).mul
    ((homogeneousComponent_isHomogeneous i p).rename_isHomogeneous (f := Fin.succ))

/-- Dehomogenizing at `X 0 = 1` recovers the original polynomial, over any
 field (not merely extensionally over an infinite testing set). -/
theorem dehom_lift {d : ℕ} (p : MvPolynomial (Fin d) K) :
    aeval (Fin.cons (1 : MvPolynomial (Fin d) K) X) (lift p) = p := by
  simp only [lift, map_sum, map_mul, map_pow, aeval_X, Fin.cons_zero, one_pow, one_mul,
    aeval_rename, Function.comp_def, Fin.cons_succ, aeval_X_left, AlgHom.id_apply]
  exact sum_homogeneousComponent p

theorem lift_ne_zero {d : ℕ} {p : MvPolynomial (Fin d) K} (hp : p ≠ 0) : lift p ≠ 0 := by
  intro h; have hu := dehom_lift p; rw [h,map_zero] at hu; exact hp hu.symm

theorem eval_lift_one {d : ℕ} (p : MvPolynomial (Fin d) K) (z : Fin d → K) :
    eval (Fin.cons 1 z) (lift p) = eval z p := by
  simp only [lift, map_sum, map_mul, map_pow, eval_X, Fin.cons_zero, one_pow, one_mul,
    eval_rename, Function.comp_def, Fin.cons_succ]
  rw [← map_sum, sum_homogeneousComponent]

/-- A homogeneous form scales by a single power. -/
theorem eval_smul {p : MvPolynomial σ K} {m : ℕ} (hh : p.IsHomogeneous m)
    (u : σ → K) (c : K) : eval (c • u) p = c^m * eval u p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, mul_sum]
  apply sum_congr rfl; intro e he
  have hd : m = ∑ j ∈ e.support, e j := hh.degree_eq_sum_deg_support he
  simp only [eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finsupp.prod, prod_mul_distrib, prod_pow_eq_pow_sum, ←hd]
  ring

/-- Ratios on the affine chart `z₀ ≠ 0`. -/
noncomputable def affineDir {d : ℕ} (z : Fin (d+1) → K) : Fin d → K :=
  fun i => z i.succ / z 0

/-- Clearing precisely the degree of the affine direction test; in particular
 the zero-test is unchanged. -/
theorem eval_lift {d : ℕ} (p : MvPolynomial (Fin d) K)
    {z : Fin (d+1) → K} (hz : z 0 ≠ 0) :
    eval z (lift p) = z 0 ^ p.totalDegree * eval (affineDir z) p := by
  have ht : z 0 • Fin.cons 1 (affineDir z) = z := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_succ, affineDir]; field_simp
  simpa [ht, eval_lift_one] using eval_smul (lift_homogeneous p)
    (Fin.cons 1 (affineDir z)) (z 0)

theorem eval_lift_zero_iff {d : ℕ} (p : MvPolynomial (Fin d) K)
    {z : Fin (d+1) → K} (hz : z 0 ≠ 0) :
    eval z (lift p) = 0 ↔ eval (affineDir z) p = 0 := by rw [eval_lift p hz]; simp [hz]

/-- `StationarySecant.centered` is definitionally the substitution in this
 equation; this version also works for all finite/infinite variable sets. -/
theorem eval_shift (a x : σ → K) (f : MvPolynomial σ K) :
    eval x (aeval (fun i => X i-C (a i)) f) = eval (x-a) f := by
  change aeval x (bind₁ (fun i => X i-C (a i)) f) = aeval (x-a) f
  rw [aeval_bind₁]; simp [Pi.sub_def]

/-- Degree-one homogeneous queries are exactly hyperplane queries. The
 nonzero polynomial gives a nonzero coefficient vector. -/
theorem linear_form [Fintype σ] {f : MvPolynomial σ K} (hf : f ≠ 0)
    (hh : f.IsHomogeneous 1) : ∃ v : σ → K, v ≠ 0 ∧
      ∀ x, eval x f = ∑ i, v i * x i := by
  let v := fun i => coeff 0 (pderiv i f)
  have hc i : pderiv i f = C (v i) :=
    totalDegree_eq_zero_iff_eq_C.mp <| (totalDegree_zero_iff_isHomogeneous σ).mpr hh.pderiv
  have he : (∑ i, X i * C (v i)) = f := by
    simpa only [hc, one_smul] using hh.sum_X_mul_pderiv
  refine ⟨v, ?_, ?_⟩
  · intro hv; rw [hv] at he; simp at he; exact hf he.symm
  · intro x; rw [← he]; simp [mul_comm]

/-- Points whose vector from the pin vanishes on a form. The map `u` may
 also arise from projectivizing a spherical cloud in an affine chart. -/
noncomputable def sites [DecidableEq K] {α β : Type*} (P : Finset β)
    (u : α → β → σ → K) (a : α) (f : MvPolynomial σ K) : Finset β :=
  P.filter fun x => eval (u a x) f = 0

/-- From all irreducible homogeneous query bounds on the same pin, deduce
 the bound for every homogeneous form, with no extra degree or count loss. -/
theorem sites_le_of_irreducible [DecidableEq K] {α β : Type*} (P : Finset β)
    (u : α → β → σ → K) (a : α) (cap : ℕ)
    (h : ∀ f : MvPolynomial σ K, Irreducible f → f.IsHomogeneous f.totalDegree →
      (sites P u a f).card ≤ cap * f.totalDegree)
    {p : MvPolynomial σ K} (hp : p ≠ 0) (hh : p.IsHomogeneous p.totalDegree) :
    (sites P u a p).card ≤ cap * p.totalDegree := by
  classical
  rcases homogeneous_cover p hp hh with ⟨F,hF,hd,hZ⟩
  calc
    _ ≤ (F.biUnion (sites P u a)).card := by
      apply card_le_card; intro x hx
      obtain ⟨f,hf,hx'⟩ := hZ (u a x) (mem_filter.mp hx).2
      exact mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨(mem_filter.mp hx).1,hx'⟩⟩
    _ ≤ ∑ f ∈ F, (sites P u a f).card := card_biUnion_le
    _ ≤ ∑ f ∈ F, cap * f.totalDegree := sum_le_sum fun f hf => h _ (hF f hf).1 (hF f hf).2
    _ ≤ _ := by rw [←mul_sum]; gcongr

/-- One common exceptional pin set controls all charted affine polynomial
 queries of arbitrary degrees. Inputs are: a cap on linear hyperplane queries,
 and the total raw incidence estimate for any chosen irreducible nonlinear
 cone at each pin, with degrees bounded by a given dyadic scale. In the
 direction-rank application, `hlinear` comes from the planar distance bound,
 and `hcones` from the stationary-secant/curve-cover argument. -/
theorem simultaneous_chart_bound [DecidableEq K] {α β : Type*} {d : ℕ}
    (A : Finset α) (P : Finset β) (u : α → β → Fin (d+1) → K) (W cap V : ℕ)
    (hcard : P.card ≤ cap * (W+1))
    (hlinear : ∀ a ∈ A, ∀ v : Fin (d+1) → K, v ≠ 0 →
      (P.filter fun x => (∑ i, v i * u a x i) = 0).card ≤ cap)
    (hcones : ∀ B ⊆ A, ∀ (j : ℕ) (q : α → MvPolynomial (Fin (d+1)) K),
      (∀ a ∈ B, (Irreducible (q a) ∧ (q a).IsHomogeneous (q a).totalDegree ∧
        1 < (q a).totalDegree) ∧ (q a).totalDegree ≤ 2^(j+1)) →
      (∑ a ∈ B, (sites P u a (q a)).card) ≤ 2^(j+1) * V) :
    ∃ Bad ⊆ A, Bad.card * cap ≤ 2*V*(W.log2+1) ∧ ∀ a ∈ A, a ∉ Bad →
      ∀ p : MvPolynomial (Fin d) K, p ≠ 0 →
        (P.filter fun x => u a x 0 ≠ 0 ∧ eval (affineDir (u a x)) p = 0).card ≤
          cap * p.totalDegree := by
  classical
  let adm := fun (_ : α) (f : MvPolynomial (Fin (d+1)) K) =>
    Irreducible f ∧ f.IsHomogeneous f.totalDegree ∧ 1 < f.totalDegree
  obtain ⟨Bad,hBad,hsize,hq⟩ := Radial.typical_pins A adm (fun _ f => f.totalDegree)
    (fun a f => (sites P u a f).card) W cap V hcones
  refine ⟨Bad,hBad,hsize, ?_⟩
  intro a ha hn p hp
  have hirr (f : MvPolynomial (Fin (d+1)) K) (hf : Irreducible f)
      (hh : f.IsHomogeneous f.totalDegree) : (sites P u a f).card ≤ cap * f.totalDegree := by
    by_cases hbig : W < f.totalDegree
    · exact (card_filter_le ..).trans (hcard.trans (Nat.mul_le_mul_left _ hbig))
    by_cases hlow : 1 < f.totalDegree
    · exact hq a ha hn f ⟨hf,hh,hlow⟩ (by omega) (by omega)
    by_cases hzero : f.totalDegree = 0
    · have he := totalDegree_eq_zero_iff_eq_C.mp hzero
      have hc : coeff 0 f ≠ 0 := by intro hc; rw [hc, map_zero] at he; exact hf.ne_zero he
      have hz : sites P u a f = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro x hx
        have hx' := (mem_filter.mp hx).2; change eval _ f = 0 at hx'; rw [he, eval_C] at hx'; exact hc hx'
      simp [hz]
    · have hone : f.totalDegree = 1 := by omega
      obtain ⟨v,hv,he⟩ := linear_form hf.ne_zero (by simpa only [hone] using hh)
      simpa [sites, he, hone] using hlinear a ha v hv
  have hlh := lift_homogeneous p
  have hld := hlh.totalDegree (lift_ne_zero hp)
  calc
    _ ≤ (sites P u a (lift p)).card := by
      apply card_le_card; intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,
        (eval_lift_zero_iff p (mem_filter.mp hx).2.1).mpr (mem_filter.mp hx).2.2⟩
    _ ≤ cap * (lift p).totalDegree :=
      sites_le_of_irreducible P u a cap hirr (lift_ne_zero hp) (hld.symm ▸ hlh)
    _ = _ := by rw [hld]

/-- Complex test hyperplanes against real data require no additional cap: a
 nonzero complex covector has nonzero real or imaginary part. -/
theorem complex_linear_cap [Fintype σ] {β : Type*} (P : Finset β) (u : β → σ → ℝ)
    (b : ℕ) (hr : ∀ t : σ → ℝ, t ≠ 0 → (P.filter fun x => (∑ i, t i*u x i)=0).card ≤ b)
    (s : σ → ℂ) (hs : s ≠ 0) :
    (P.filter fun x => (∑ i, s i*(u x i : ℂ))=0).card ≤ b := by
  classical
  by_cases hz : (fun i => (s i).re) = 0
  · have hi : (fun i => (s i).im) ≠ 0 := by
      intro hi; apply hs; funext i; apply Complex.ext
      · exact congrFun hz i
      · exact congrFun hi i
    apply le_trans (b := (P.filter fun x => (∑ i, (s i).im*u x i)=0).card) _ (hr _ hi)
    apply card_le_card; intro x hx
    apply mem_filter.mpr; refine ⟨(mem_filter.mp hx).1,?_⟩
    simpa using congrArg Complex.im (mem_filter.mp hx).2
  · apply le_trans (b := (P.filter fun x => (∑ i, (s i).re*u x i)=0).card) _ (hr _ hz)
    apply card_le_card; intro x hx
    apply mem_filter.mpr; refine ⟨(mem_filter.mp hx).1,?_⟩
    simpa using congrArg Complex.re (mem_filter.mp hx).2

end Erdos1083.RadialForms
