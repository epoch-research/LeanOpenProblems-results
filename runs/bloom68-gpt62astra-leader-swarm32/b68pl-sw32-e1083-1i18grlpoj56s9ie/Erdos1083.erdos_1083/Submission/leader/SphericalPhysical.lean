import Submission.SphericalCoordinates
import Submission.ProjectiveTransport
import Submission.RayRank

/-! # Spherical physical tests in an affine Witt chart

A finite spherical cloud with `s` distances and no antipodes has physical pair
selectors of degree `8s` in its `2d`-dimensional affine chart. More generally
projective-patch `D`-selectors on two arbitrary endpoint subclouds give affine
pair selectors of degree `2(D₁+D₂)`, even for a different choice of physical frame.
-/

namespace Erdos1083.SphericalCoordinates

open scoped RealInnerProductSpace BigOperators
open WittStereographic MvPolynomial ProjectiveTransport

variable {d : ℕ}

abbrev Coord (d : ℕ) := Fin d ⊕ Fin d
abbrev Pol (d : ℕ) := MvPolynomial (Coord d) ℝ

/-- A single affine coordinate tuple for a point of the split space. -/
noncomputable def pack {K : Type*} [Field K] (d : ℕ) : ((Fin d → K) × (Fin d → K)) ≃ₗ[K] (Coord d → K) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ _ _).symm

@[simp] theorem pack_left {K : Type*} [Field K] (z : (Fin d → K) × (Fin d → K)) (i : Fin d) :
    pack d z (Sum.inl i) = z.1 i := rfl

@[simp] theorem pack_right {K : Type*} [Field K] (z : (Fin d → K) × (Fin d → K)) (i : Fin d) :
    pack d z (Sum.inr i) = z.2 i := rfl

noncomputable abbrev pairPoint (R : Frame d) (p : E (d+1) × E (d+1)) := pack d (affine R p)

/-- An ordinary projective patch for the individual physical sites. -/
noncomputable def site (R : Frame d) (x : E (d+1)) : V d := (R x 0)⁻¹ • fun j => R x j.succ

/-- Left and right slots of a match. -/
inductive Side | left | right

def Side.pick {α : Type*} : Side → α × α → α
  | .left => Prod.fst
  | .right => Prod.snd

noncomputable def splitPolynomial (d : ℕ) : Pol d :=
  (∑ j : Fin d, X (Sum.inl j)^2) - ∑ j : Fin d, X (Sum.inr j)^2

@[simp] theorem eval_splitPolynomial (z : V d × V d) :
    eval (pack d z) (splitPolynomial d) = flatQuad (B d) z := by
  simp [splitPolynomial, flatQuad, sq]

theorem totalDegree_splitPolynomial (d : ℕ) : (splitPolynomial d).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans
  apply max_le <;> apply totalDegree_finsetSum_le <;> intro j _ <;> exact (totalDegree_pow _ _).trans (by simp)

/-- The homogeneous site coordinates in either slot are polynomials on the normalized Witt chart. -/
noncomputable def coordPoly (d : ℕ) (s : Side) : Fin (d+1) → Pol d :=
  Fin.cons (C (1/2:ℝ) * (match s with
    | .left => 1 - splitPolynomial d
    | .right => 1 + splitPolynomial d))
    (fun j => match s with | .left => X (Sum.inl j) | .right => X (Sum.inr j))

theorem totalDegree_coordPoly (s : Side) (j : Fin (d+1)) : (coordPoly d s j).totalDegree ≤ 2 := by
  cases j using Fin.cases with
  | zero =>
    cases s <;> simp only [coordPoly, Fin.cons_zero] <;>
      apply (totalDegree_mul _ _).trans <;> rw [totalDegree_C, zero_add]
    · exact (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_splitPolynomial d))
    · exact (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_splitPolynomial d))
  | succ i => cases s <;> simp only [coordPoly, Fin.cons_succ, totalDegree_X] <;> decide

theorem eval_coordPoly (z : V d × V d) (s : Side) (j : Fin (d+1)) :
    eval (pack d z) (coordPoly d s j) =
      Fin.cons (α := fun _ : Fin (d+1) => ℝ) (s.pick (lift (B d) z)).1 (s.pick (lift (B d) z)).2 j := by
  cases s <;> cases j using Fin.cases <;> simp [coordPoly, Side.pick, lift] <;> try ring

theorem eval_coordPoly_affine {P : Finset (E (d+1))} (hp : UnitCloud P)
    {R : Frame d} (hg : Good R P) {p : E (d+1) × E (d+1)} (h : p ∈ P ×ˢ P) (s : Side) :
    (fun j => eval (pairPoint R p) (coordPoly d s j)) = (weight (label R p))⁻¹ • (R (s.pick p)).ofLp := by
  ext j
  rw [eval_coordPoly]
  have h' := lift_chart (B d) (label_null hp R h) (hg.pair _ (Finset.mem_product.mp h).1 _ (Finset.mem_product.mp h).2)
  change lift _ (affine R p) = _ at h'
  rw [h']
  cases s <;> cases j using Fin.cases <;> rfl

/-- Linear rechart on physical homogeneous site tuples. -/
noncomputable def transition (R S : Frame d) : V (d+1) ≃ₗ[ℝ] V (d+1) :=
  let e := WithLp.linearEquiv 2 ℝ (V (d+1))
  ((e.symm.trans R.symm.toLinearEquiv).trans S.toLinearEquiv).trans e

@[simp] theorem transition_frame (R S : Frame d) (x : E (d+1)) :
    transition R S (R x).ofLp = (S x).ofLp := by simp [transition]

noncomputable def recoord (R S : Frame d) (s : Side) (j : Fin (d+1)) : Pol d :=
  subst (coordPoly d s) (linearForm ((LinearMap.proj j).comp (transition R S).toLinearMap))

theorem totalDegree_recoord (R S : Frame d) (s : Side) (j : Fin (d+1)) :
    (recoord R S s j).totalDegree ≤ 2 := by
  apply (totalDegree_subst _ (totalDegree_coordPoly s)).trans
  exact (Nat.mul_le_mul_right _ (totalDegree_linearForm _)).trans_eq (one_mul _)

theorem eval_recoord {P : Finset (E (d+1))} (hp : UnitCloud P)
    {R : Frame d} (hg : Good R P) (S : Frame d) {p : E (d+1) × E (d+1)} (h : p ∈ P ×ˢ P)
    (s : Side) (j : Fin (d+1)) : eval (pairPoint R p) (recoord R S s j) =
       (weight (label R p))⁻¹ * S (s.pick p) j := by
  rw [recoord, eval_subst, eval_linearForm, eval_coordPoly_affine hp hg h]
  simp

/-- Pull a physical affine-patch test all the way to the split affine label space. -/
noncomputable def pullSite (R S : Frame d) (s : Side) (D : ℕ) (f : MvPolynomial (Fin d) ℝ) : Pol d :=
  clear D (recoord R S s 0) (fun j => recoord R S s j.succ) f

theorem totalDegree_pullSite (R S : Frame d) (s : Side) {D : ℕ} {f : MvPolynomial (Fin d) ℝ}
    (hf : f.totalDegree ≤ D) : (pullSite R S s D f).totalDegree ≤ 2*D := by
  simpa [pullSite, Nat.mul_comm] using totalDegree_clear D 2 (totalDegree_recoord R S s 0)
    (fun j : Fin d => totalDegree_recoord R S s j.succ) hf

theorem eval_pullSite {P : Finset (E (d+1))} (hp : UnitCloud P)
    {R : Frame d} (hg : Good R P) (S : Frame d) {p : E (d+1) × E (d+1)} (h : p ∈ P ×ˢ P)
    (s : Side) (hS : S (s.pick p) 0 ≠ 0) {D : ℕ} {f : MvPolynomial (Fin d) ℝ} (hf : f.totalDegree ≤ D) :
    eval (pairPoint R p) (pullSite R S s D f) =
      ((weight (label R p))⁻¹ * S (s.pick p) 0)^D * eval (site S (s.pick p)) f := by
  apply eval_clear hf (eval_recoord hp hg S h s 0)
  intro j
  rw [eval_recoord hp hg S h]
  simp [site, mul_assoc, hS]

/-- Physical point selectors (the data may already be partitioned into subclouds). -/
def Selects {α σ K : Type*} [Field K] (x : α → σ → K) (A : Finset α) (D : ℕ) : Prop :=
  ∀ a ∈ A, ∃ f : MvPolynomial σ K, f.totalDegree ≤ D ∧ eval (x a) f = 1 ∧ ∀ b ∈ A, b ≠ a → eval (x b) f = 0

/-- Transfer projective data to ordinary pair selectors without requiring Cartesian completeness. -/
theorem selects_pair {P A C' : Finset (E (d+1))} (hp : UnitCloud P) (hA : A ⊆ P) (hC : C' ⊆ P)
    {R : Frame d} (hg : Good R P) (S U : Frame d)
    (hS : ∀ a ∈ A, S a 0 ≠ 0) (hU : ∀ c ∈ C', U c 0 ≠ 0)
    {D₁ D₂ : ℕ} (ha : Selects (site S) A D₁) (hc : Selects (site U) C' D₂)
    (Z : Finset (E (d+1) × E (d+1))) (hZ : Z ⊆ A ×ˢ C') :
    Selects (pairPoint R) Z (2*(D₁+D₂)) := by
  classical
  have hz' {p : E (d+1) × E (d+1)} (h : p ∈ Z) := Finset.mem_product.mp (hZ h)
  have hzP {p : E (d+1) × E (d+1)} (h : p ∈ Z) := Finset.mem_product.mpr ⟨hA (hz' h).1, hC (hz' h).2⟩
  intro z hz
  obtain ⟨f,hf,h1,h0⟩ := ha _ (hz' hz).1
  obtain ⟨g,hu,hu1,hu0⟩ := hc _ (hz' hz).2
  let G := pullSite R S .left D₁ f * pullSite R U .right D₂ g
  have hval : eval (pairPoint R z) G ≠ 0 := by
    have hw := hg.pair _ (hA (hz' hz).1) _ (hC (hz' hz).2)
    simp [G, eval_pullSite hp hg S (hzP hz) .left (hS _ (hz' hz).1) hf,
      eval_pullSite hp hg U (hzP hz) .right (hU _ (hz' hz).2) hu, Side.pick, h1, hu1, hw, hS _ (hz' hz).1, hU _ (hz' hz).2]
  refine ⟨C ((eval (pairPoint R z) G)⁻¹) * G, (totalDegree_mul _ _).trans ?_, by simp [hval], ?_⟩
  · rw [totalDegree_C, zero_add, Nat.mul_add]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_pullSite _ _ _ hf) (totalDegree_pullSite _ _ _ hu))
  · intro p he hne
    change eval (pairPoint R p) (MvPolynomial.C _ * (pullSite _ _ _ _ _ * pullSite _ _ _ _ _)) = 0
    simp only [map_mul, eval_C, eval_pullSite hp hg S (hzP he) .left (hS _ (hz' he).1) hf,
      eval_pullSite hp hg U (hzP he) .right (hU _ (hz' he).2) hu, Side.pick]
    by_cases hh : p.1=z.1
    · have hh' : p.2≠z.2 := fun h => hne (Prod.ext hh h)
      simp [hu0 _ (hz' he).2 hh']
    · simp [h0 _ (hz' he).1 hh]

/-- In homogeneous sphere coordinates `|⟨a,b⟩|=1` means equality up to antipode. -/
theorem dot_sq_ne_one {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {a b : E (d+1)} (ha : a ∈ P) (hb : b ∈ P) (hne : a≠b) : ⟪a,b⟫^2 ≠ 1 := by
  intro he
  rcases (sq_eq_sq_iff_eq_or_eq_neg (a := ⟪a,b⟫) (b := (1:ℝ))).mp (by simpa using he) with h | h
  · have hh := norm_sub_sq_real a b
    rw [h, hp _ ha, hp _ hb] at hh
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (a-b)])))
  · have hh := norm_add_sq_real a b
    rw [h, hp _ ha, hp _ hb] at hh
    exact hn a ha (neg_eq_iff_add_eq_zero.mpr (norm_eq_zero.mp (by nlinarith [norm_nonneg (a+b)])) |>.symm ▸ hb)

/-- Physical chord lengths give an actual dot palette, of no larger cardinality.
The squared-dot extreme values are omitted. -/
noncomputable def nontrivialDotPalette (P : Finset (E (d+1))) : Finset ℝ :=
  ((distanceSet P).image (fun t : ℝ => 1-t^2/2)).filter (fun t => t^2 ≠ 1)

theorem card_dotPalette_le (P : Finset (E (d+1))) :
    (nontrivialDotPalette P).card ≤ distinctDistances P :=
  (Finset.card_filter_le _ _).trans Finset.card_image_le

theorem dot_mem_palette {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {a b : E (d+1)} (ha : a ∈ P) (hb : b ∈ P) (hne : a≠b) : ⟪a,b⟫ ∈ nontrivialDotPalette P := by
  have hd : dist a b ∈ distanceSet P := Finset.mem_image.mpr ⟨(a,b),Finset.mem_offDiag.mpr ⟨ha,hb,hne⟩,rfl⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨dist a b, hd, ?_⟩, dot_sq_ne_one hp hn ha hb hne⟩
  rw [dist_eq_norm]
  linarith [show ‖a - b‖ ^ 2 = 1 - 2 * ⟪a,b⟫ + 1 by simpa [hp _ ha, hp _ hb] using norm_sub_sq_real a b]

noncomputable def patchDot (R : Frame d) (a : E (d+1)) : MvPolynomial (Fin d) ℝ :=
  C (R a 0) + ∑ j : Fin d, C (R a j.succ) * X j

noncomputable def patchNorm (d : ℕ) : MvPolynomial (Fin d) ℝ := 1 + ∑ j : Fin d, X j^2

theorem eval_patchDot (R : Frame d) (a q : E (d+1)) (hq : R q 0 ≠ 0) :
    eval (site R q) (patchDot R a) = (R q 0)⁻¹ * ⟪a,q⟫ := by
  rw [← dot_frame R a q]
  simp only [dot, B_apply]
  simp only [patchDot, map_add, eval_C, map_sum, map_mul, eval_X]
  change R a 0 + (∑ j : Fin d, (R a j.succ) * ((R q 0)⁻¹ * R q j.succ)) =
    (R q 0)⁻¹*(R a 0*R q 0 + ∑ j : Fin d, R a j.succ * R q j.succ)
  rw [mul_add, Finset.mul_sum]
  congr 1
  · field_simp
  · apply Finset.sum_congr rfl; intro i _; ring

theorem eval_patchNorm (R : Frame d) (q : E (d+1)) (hq : R q 0 ≠ 0) :
    eval (site R q) (patchNorm d) = (R q 0)⁻¹^2 * ‖q‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← dot_frame R q q]
  simp only [dot, B_apply]
  simp only [patchNorm, site, map_add, map_one, map_sum, map_pow, eval_X, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, mul_add]
  congr 1
  · change 1 = (R q 0)⁻¹^2 * (R q 0 * R q 0); field_simp
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    change (R q j.succ)^2 = (R q j.succ) * (R q j.succ); ring

noncomputable def metricFactor (R : Frame d) (a : E (d+1)) (t : ℝ) : MvPolynomial (Fin d) ℝ :=
  (patchDot R a)^2 - C (t^2) * patchNorm d

theorem totalDegree_metricFactor (R : Frame d) (a : E (d+1)) (t : ℝ) :
    (metricFactor R a t).totalDegree ≤ 2 := by
  have hd : (patchDot R a).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans (max_le (by simp) ?_)
    apply totalDegree_finsetSum_le; intro i _; exact (totalDegree_mul _ _).trans (by simp)
  have hn : (patchNorm d).totalDegree ≤ 2 := by
    apply (totalDegree_add _ _).trans (max_le (by simp) ?_)
    apply totalDegree_finsetSum_le; intro i _; exact (totalDegree_pow _ _).trans (by simp)
  apply (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_pow _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hn)

theorem eval_metricFactor (R : Frame d) (a q : E (d+1)) (t : ℝ) (hq : R q 0 ≠ 0) (hu : ‖q‖=1) :
    eval (site R q) (metricFactor R a t) = (R q 0)⁻¹^2 * (⟪a,q⟫^2 - t^2) := by
  simp only [metricFactor, map_sub, map_pow, map_mul, eval_C, eval_patchDot R a q hq,
    eval_patchNorm R q hq, hu]; ring

/-- Degree `2s` separators on the individual projective sphere cloud in any open frame. -/
theorem selects_site_metric {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    (R : Frame d) (hR : ∀ a ∈ P, R a 0 ≠ 0) : Selects (site R) P (2*distinctDistances P) := by
  classical
  intro a ha
  let U := nontrivialDotPalette P
  let f := ∏ t ∈ U, metricFactor R a t
  have hdeg : f.totalDegree ≤ 2*distinctDistances P := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ t ∈ U, (metricFactor R a t).totalDegree ≤ ∑ _t ∈ U, 2 := Finset.sum_le_sum fun _ _ => totalDegree_metricFactor ..
         _ ≤ _ := by simpa [U,Nat.mul_comm] using Nat.mul_le_mul_left 2 (card_dotPalette_le P)
  have h1 : eval (site R a) f ≠ 0 := by
    rw [map_prod]; apply Finset.prod_ne_zero_iff.mpr
    intro t ht
    simpa [eval_metricFactor _ _ _ _ (hR _ ha) (hp _ ha), real_inner_self_eq_norm_sq, hp _ ha, hR _ ha, sub_ne_zero]
      using (Finset.mem_filter.mp ht).2.symm
  refine ⟨C ((eval (site R a) f)⁻¹) * f, (totalDegree_mul _ _).trans (by simpa using hdeg), by simp [h1], ?_⟩
  intro b hb hne
  have h := dot_mem_palette hp hn ha hb hne.symm
  have h0 : eval (site R b) f = 0 := by
    rw [map_prod]; exact Finset.prod_eq_zero h (by simp [eval_metricFactor R a b _ (hR _ hb) (hp _ hb)])
  simp [h0]

/-- Global spherical specialization with the input problem's literal `distinctDistances`. -/
theorem selects_witt_metric {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P) :
    ∃ R : Frame d, Good R P ∧ ∀ Z ⊆ P ×ˢ P, Selects (pairPoint R) Z (8*distinctDistances P) := by
  obtain ⟨R,hR⟩ := exists_good P hp hn
  have hs := selects_site_metric hp hn R hR.site
  refine ⟨R,hR, fun Z hZ => ?_⟩
  simpa only [show 2*(2*distinctDistances P+2*distinctDistances P) = 8*distinctDistances P by omega]
    using selects_pair hp (fun _ h => h) (fun _ h => h) hR R R hR.site hR.site hs hs Z hZ
/-- Scalar extension neither loses interpolation nor changes its degree bound. -/
theorem Selects.extend {α σ K L : Type*} [Field K] [Field L] {x : α → σ → K}
    {Z : Finset α} {D : ℕ} (hx : Selects x Z D) (h : K →+* L) :
    Selects (fun i => h ∘ x i) Z D := by
  intro i hi
  obtain ⟨f,hD,h1,h0⟩ := hx i hi
  refine ⟨map h f, (totalDegree_map_le h f).trans hD, ?_, ?_⟩
  · rw [← map_eval, h1, map_one]
  · intro j hj hn; rw [← map_eval, h0 j hj hn, map_zero]

/-- Occupancy at any terminal affine component from its bounded-degree function image. -/
theorem Selects.card_le_image {α σ K A : Type*} [Field K] [CommRing A] [Algebra K A] [Finite σ]
    {x : α → σ → K} {Z : Finset α} {D : ℕ} (hx : Selects x Z D) (φ : MvPolynomial σ K →ₐ[K] A)
    (hk : ∀ f : MvPolynomial σ K, φ f = 0 → ∀ i ∈ Z, eval (x i) f = 0) :
    Z.card ≤ Module.finrank K ((restrictTotalDegree σ K D).map φ.toLinearMap) := by
  classical
  rw [← Fintype.card_coe]
  apply RayRank.card_le_filtered_finrank (fun i : Z => x i.1) φ (fun f hf i => hk f hf _ i.2) D
  intro i
  obtain ⟨f,hD,h1,h0⟩ := hx i.1 i.2
  refine ⟨f,hD, fun j => ?_⟩
  by_cases he : j = i
  · simpa [he] using h1
  · simpa [he] using h0 j.1 j.2 (fun h => he (Subtype.ext h))

end Erdos1083.SphericalCoordinates
