import Submission.ClinePolys
import Submission.UnaryCurve
namespace Erdos104.StableCline
noncomputable section
open Polynomial UnaryCurve ClineFold
open scoped ComplexConjugate
def fstar (f : ℂ[X][X]) := (Bivariate.swap f).map (mapRingHom (starRingEnd ℂ))
private abbrev ι : ℂ →+* ℂ[X][X] := C.comp C
local notation "Z₀" => (C X : ℂ[X][X])
private def bil (a b c d : ℂ) : ℂ[X][X] := ι a * Z₀ * X + ι b * Z₀ + ι c * X + ι d
private theorem swap_entry (p : ℂ[X][X]) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n p =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul, coeff_X_pow, coeff_monomial]
    split <;> simp_all [eq_comm]
theorem fstar_eq_swap_map (f : ℂ[X][X]) :
    fstar f = Bivariate.swap (f.map (mapRingHom (starRingEnd ℂ))) := by
  ext i j
  simp [fstar, swap_entry]
private theorem entries {f : ℂ[X][X]} (h : Associated f (fstar f)) :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ i j : ℕ, conj ((f.coeff i).coeff j) = u * ((f.coeff j).coeff i) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨p, hp, heq⟩ := Polynomial.isUnit_iff.mp e.isUnit
  obtain ⟨u, hu, hpeq⟩ := Polynomial.isUnit_iff.mp hp
  refine ⟨u, hu.ne_zero, fun i j => ?_⟩
  rw [← heq, ← hpeq] at he
  have hh := congrArg (fun Q : ℂ[X][X] => (Q.coeff j).coeff i) he.symm
  simpa [fstar, swap_entry, mul_comm] using hh
private theorem hermitian_scale {a b c d u : ℂ} (ha : conj a = u*a) (hb : conj b = u*c)
    (hc : conj c = u*b) (hd : conj d = u*d) :
    ∃ k : ℂ, k ≠ 0 ∧ ∃ (A D : ℝ) (v : ℂ),
      k*a = A ∧ k*b = conj v ∧ k*c = v ∧ k*d = D := by
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t + conj t * u ≠ 0 := by
    by_cases h : u = -1
    · exact ⟨Complex.I, by simp [h, ← two_mul]⟩
    · exact ⟨1, by simpa [ne_comm, ← neg_eq_iff_add_eq_zero] using h⟩
  have ident {z w : ℂ} (h : conj w = u*z) :
      (t + conj t*u)*z = t*z + conj (t*w) := by rw [map_mul, h]; ring
  refine ⟨_, ht, _, _, t*c + conj (t*b), (ident ha).trans (Complex.add_conj _), ?_,
    ident hb, (ident hd).trans (Complex.add_conj _)⟩
  rw [ident hc, map_add, Complex.conj_conj, add_comm]
private theorem scale (a b c d k : ℂ) (hk : k ≠ 0) :
    Associated (bil a b c d) (bil (k*a) (k*b) (k*c) (k*d)) := by
  have he : bil (k*a) (k*b) (k*c) (k*d) = ι k * bil a b c d := by
    simp only [bil, map_mul]; ring
  rw [he]
  exact associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hk).map ι)
set_option maxHeartbeats 500000 in
private theorem associated_hermitian {f : ℂ[X][X]} (hw : f.natDegree = 1)
    (hs : Associated f (fstar f)) : ∃ (A D : ℝ) (v : ℂ), (A ≠ 0 ∨ v ≠ 0) ∧
      Associated f (bil A (conj v) v D) := by
  obtain ⟨u, -, hu⟩ := entries hs
  have hz (i : ℕ) : (f.coeff i).natDegree ≤ 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have hh := hu i j
    rw [coeff_eq_zero_of_natDegree_lt (hw.trans_lt hj), coeff_zero, mul_zero, map_eq_zero] at hh
    exact hh
  let a := (f.coeff 1).coeff 1
  let b := (f.coeff 0).coeff 1
  let c := (f.coeff 1).coeff 0
  let d := (f.coeff 0).coeff 0
  have h1 : f.coeff 1 = C a * X + C c := eq_X_add_C_of_natDegree_le_one (hz 1)
  have h0 : f.coeff 0 = C b * X + C d := eq_X_add_C_of_natDegree_le_one (hz 0)
  have he : f = bil a b c d := calc
    _ = C (f.coeff 1) * X + C (f.coeff 0) := eq_X_add_C_of_natDegree_le_one hw.le
    _ = _ := by rw [h1, h0]; simp only [bil, ι, RingHom.comp_apply, map_add, map_mul]; ring
  obtain ⟨k, hk, A, D, v, ha, hb, hc, hd⟩ :=
    hermitian_scale (a := a) (b := b) (c := c) (d := d) (hu 1 1) (hu 0 1) (hu 1 0) (hu 0 0)
  refine ⟨A, D, v, ?_, (Associated.of_eq he).trans (by simpa only [ha, hb, hc, hd] using scale a b c d k hk)⟩
  by_contra! h
  have ha0 : a = 0 := (mul_eq_zero.mp (ha.trans (by simp [h.1]))).resolve_left hk
  have hc0 : c = 0 := (mul_eq_zero.mp (hc.trans h.2)).resolve_left hk
  have hne : f.coeff 1 ≠ 0 := by
    rw [← hw, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega))
  exact hne (by simpa [ha0, hc0] using h1)
def circlePoly (o : ℂ) (s : ℝ) : ℂ[X][X] := (Z₀-ι o)*(X-ι (conj o)) - ι (s : ℂ)
private theorem circle_normalize {A D : ℝ} {v : ℂ} (ha : A ≠ 0) :
    ∃ (o : ℂ) (s : ℝ), Associated (bil A (conj v) v D) (circlePoly o s) := by
  let o := -v / (A : ℂ)
  let s := Complex.normSq o - D/A
  have ha' : (A : ℂ) ≠ 0 := by exact_mod_cast ha
  have hv : (A : ℂ)*(-o) = v := by dsimp [o]; field_simp
  have hv' : (A : ℂ)*(-(conj o)) = conj v := by simpa using congrArg conj hv
  have hd : (A : ℂ)*(o*conj o - (s : ℂ)) = D := by
    rw [Complex.mul_conj]; simp only [s, Complex.ofReal_sub, Complex.ofReal_div]; field_simp; ring
  have he : circlePoly o s = bil 1 (-(conj o)) (-o) (o*conj o - (s : ℂ)) := by
    simp only [circlePoly, bil, map_neg, map_sub, map_mul, map_one]; ring
  refine ⟨o, s, ?_⟩
  rw [he]
  simpa only [mul_one, hv, hv', hd] using
    (scale 1 (-(conj o)) (-o) (o*conj o - (s : ℂ)) A ha').symm
theorem onCurve_iff_of_associated {f g : ℂ[X][X]} (h : Associated f g) {K : Type*}
    [CommRing K] [Algebra ℂ K] (z w : K) : OnCurve f z w ↔ OnCurve g z w := by
  let φ : ℂ[X][X] →+* K := eval₂RingHom (aeval z).toRingHom w
  obtain ⟨e, rfl⟩ := h
  change φ f = 0 ↔ φ (f * e) = 0
  rw [map_mul]; exact (associated_mul_unit_right _ _ (e.isUnit.map φ)).eq_zero_iff
theorem onCurve_circlePoly {K : Type*} [CommRing K] [Algebra ℂ K] (o : ℂ) (s : ℝ) (z w : K) :
    OnCurve (circlePoly o s) z w ↔
      (z-algebraMap ℂ K o)*(w-algebraMap ℂ K (conj o)) = algebraMap ℂ K (s : ℂ) := by
  simp [OnCurve, circlePoly, ι, eval₂_mul, sub_eq_zero]
private theorem orient {v : ℂ} (hv : v ≠ 0) : ∃ (n : ℂ) (s : ℝ),
    Good (.line n 0) ∧ s ≠ 0 ∧ v = (s : ℂ)*n := by
  let n := v / (‖v‖ : ℂ)
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hn : ‖n‖ = 1 := by simp [n, hnv]
  have hnv' : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hnv
  have he : v = (‖v‖ : ℂ)*n := by dsimp [n]; field_simp
  by_cases h : 0 < n.re ∨ (n.re = 0 ∧ 0 < n.im)
  · exact ⟨n, ‖v‖, ⟨hn, h⟩, hnv, he⟩
  have hn0 : n ≠ 0 := by intro hn0; simp [hn0] at hn
  have : ¬(n.re = 0 ∧ n.im = 0) := fun ⟨hr, hi⟩ => hn0 (Complex.ext hr hi)
  refine ⟨-n, -‖v‖, ⟨by simpa using hn, ?_⟩, neg_ne_zero.mpr hnv, by simpa using he⟩
  simp only [Complex.neg_re, Complex.neg_im]
  grind
private theorem line_normalize (D : ℝ) {v : ℂ} (hv : v ≠ 0) :
    ∃ g : Cline, Good g ∧ Associated (bil 0 (conj v) v D) (splitPoly g) := by
  obtain ⟨n, s, hg, hs, hvs⟩ := orient hv
  have hunit : n * conj n = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hg.1]
  have hn : n ≠ 0 := by intro hn; simp [hn] at hunit
  have hcn : conj n = n⁻¹ := by rw [← mul_right_inj' hn, hunit, mul_inv_cancel₀ hn]
  let e := -D / (2*s)
  have hm : v * (-(lineM n)) = conj v := by
    simp only [hvs, lineM, neg_neg, map_mul, Complex.conj_ofReal, hcn]
    field_simp
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hb : v * (-(lineB n e)) = D := by
    simp only [hvs, lineB, e, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    field_simp
  have he : splitPoly (.line n e) = bil 0 (-(lineM n)) 1 (-(lineB n e)) := by
    simp only [splitPoly, bil, ι, RingHom.comp_apply, map_zero, map_one, map_neg, map_mul, map_add]
    ring
  refine ⟨.line n e, hg, ?_⟩
  rw [he]
  simpa only [mul_zero, mul_one, hm, hb] using (scale 0 (-(lineM n)) 1 (-(lineB n e)) v hv).symm
theorem classify_poly {f : ℂ[X][X]} (hw : f.natDegree = 1) (hs : Associated f (fstar f)) :
    (∃ g : Cline, Good g ∧ Associated f (splitPoly g)) ∨
      ∃ (o : ℂ) (s : ℝ), s ≤ 0 ∧ Associated f (circlePoly o s) := by
  obtain ⟨A, D, v, h, hf⟩ := associated_hermitian hw hs
  by_cases ha : A = 0
  · subst A
    obtain ⟨g, hg, he⟩ := line_normalize D (h.resolve_left (not_not.mpr rfl))
    exact Or.inl ⟨g, hg, (by simpa using hf : Associated f (bil 0 (conj v) v D)).trans he⟩
  obtain ⟨o, s, ho⟩ := circle_normalize (D := D) (v := v) ha
  by_cases hp : 0 < s
  · refine Or.inl ⟨.circle o (Real.sqrt s), Real.sqrt_pos_of_pos hp, ?_⟩
    have he : splitPoly (.circle o (Real.sqrt s)) = circlePoly o s := by
      simp [splitPoly, circlePoly, ι, ← Complex.ofReal_pow, Real.sq_sqrt hp.le]
    exact he ▸ hf.trans ho
  · exact Or.inr ⟨o, s, le_of_not_gt hp, hf.trans ho⟩
def SplitOn {K : Type*} [CommRing K] [Algebra ℂ K] (g : Cline) (z w : K) : Prop :=
  match g with
  | .line n d => w = algebraMap ℂ K (lineM n)*z + algebraMap ℂ K (lineB n d)
  | .circle o r => (z-algebraMap ℂ K o)*(w-algebraMap ℂ K (conj o)) = (algebraMap ℂ K (r : ℂ))^2
theorem onCurve_iff_on {f : ℂ[X][X]} {g : Cline} (hg : Good g) (h : Associated f (splitPoly g))
    (z : ℂ) : OnCurve f z (conj z) ↔ On g z :=
  (onCurve_iff_of_associated h ..).trans (on_iff_splitPoly_aeval_eq_zero hg z).symm
theorem onCurve_iff_normSq {f : ℂ[X][X]} {o : ℂ} {s : ℝ} (h : Associated f (circlePoly o s))
    (z : ℂ) : OnCurve f z (conj z) ↔ Complex.normSq (z-o) = s := by
  rw [onCurve_iff_of_associated h, onCurve_circlePoly]
  simp only [Algebra.algebraMap_self_apply, ← map_sub, Complex.mul_conj, Complex.ofReal_inj]
theorem onCurve_iff_contact {f : ℂ[X][X]} {g : Cline} (ha : Associated f (splitPoly g))
    {K : Type*} [Field K] [Algebra ℂ K] (q r h : K) (hh : h ≠ 0) :
    OnCurve f (q+h) (r+h⁻¹) ↔
      let u := ClineFold.coeff g q r
      u.1*h^2 + u.2.1*h + u.2.2 = 0 :=
  (onCurve_iff_of_associated ha ..).trans (splitPoly_contact_iff g q r h hh)
universe u
theorem classify_irreducible {f : ℂ[X][X]} (hf : Irreducible f) (hw : f.natDegree = 1)
    (hs : Associated f (fstar f)) :
    (∃ g : Cline, Good g ∧ Associated f (splitPoly g)) ∨ ∀ z : ℂ, ¬OnCurve f z (conj z) := by
  rcases classify_poly hw hs with h | ⟨o, s, h, he⟩
  · exact Or.inl h
  right
  have hneg : s < 0 := h.lt_of_ne fun hs0 => by
    subst s
    have hfac : circlePoly o 0 = C (X - C o) * (X - C (C (conj o))) := by
      simp [circlePoly, ι]
    rcases (he.irreducible hf).isUnit_or_isUnit hfac with h₁ | h₂
    · exact (irreducible_X_sub_C o).not_isUnit (isUnit_C.mp h₁)
    · exact (irreducible_X_sub_C (C (conj o))).not_isUnit h₂
  exact fun z hz => (hneg.trans_le (Complex.normSq_nonneg _)).ne' ((onCurve_iff_normSq he z).mp hz)
end
end Erdos104.StableCline
