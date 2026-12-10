import Submission.ComplexPencil
import Submission.GenusBasis
import Submission.PinnedHeight

/-! # A common pole divisor and intrinsic scale for the sparse-pencil curve

Transport a spanning monomial box to a genuine curve, extract a rational basis, and
bound its poles and the genus by the total box width times the same height scale
which controls all the pinned sites, all the marked centers, and their parameter. -/

noncomputable section
namespace Erdos104.CurveBank
open Set TauCeti FunctionHeight
open scoped IntermediateField
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
section Rat
variable [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]

theorem rat_mem (c : RatFunc k) : algebraMap (RatFunc k) F c ∈
    k⟮algebraMap (RatFunc k) F RatFunc.X⟯ := by
  let f := IsScalarTower.toAlgHom k (RatFunc k) F
  have h : f c ∈ (k⟮(RatFunc.X : RatFunc k)⟯).map f :=
    IntermediateField.mem_map _ |>.mpr ⟨c,by rw [RatFunc.adjoin_X]; exact Set.mem_univ c,rfl⟩
  simpa only [IntermediateField.adjoin_map,Set.image_singleton,IsScalarTower.toAlgHom_apply,f] using h

theorem to_parameter_span {S : Set F} (hs : Submodule.span (RatFunc k) S = ⊤) :
    Submodule.span k⟮algebraMap (RatFunc k) F RatFunc.X⟯ S = ⊤ := by
  let L := k⟮algebraMap (RatFunc k) F RatFunc.X⟯
  apply top_unique
  intro x htop
  clear htop
  have hx : x ∈ Submodule.span (RatFunc k) S := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    let c' : L := ⟨algebraMap (RatFunc k) F c,rat_mem c⟩
    have he : c • x = c' • x := by rw [Algebra.smul_def,Algebra.smul_def]; rfl
    rw [he]; exact Submodule.smul_mem _ c' hx
end Rat

theorem basis_of_span (R : Type*) [Field R] [Algebra R F] [FiniteDimensional R F] {S : Set F}
    (hs : Submodule.span R S = ⊤) : ∃ b : Module.Basis (Fin (Module.finrank R F)) R F, ∀i, b i ∈ S := by
  have hh := Submodule.exists_fun_fin_finrank_span_eq R S
  rw [hs,finrank_top] at hh
  obtain ⟨f,hf,sp,li⟩ := hh
  exact ⟨Module.Basis.mk li sp.ge,by simpa only [Module.Basis.mk_apply] using hf⟩

/-- The set expression in the sparse local-power monomial basis theorem. -/
def sparseMonomials {A σ : Type*} [CommMonoid A] (y : σ → A) (W : σ → ℕ) : Set A :=
  {a | ∃ e : σ →₀ ℕ, (∀j, e j ≤ W j) ∧ e.prod (fun j l ↦ y j ^ l) = a}

lemma sparse_certificate {A σ : Type*} [CommMonoid A] [Fintype σ] (y : σ → A) (W : σ → ℕ) :
    ∀ z ∈ sparseMonomials y W, ∃ m : σ → ℕ, (∀j, m j ≤ W j) ∧ (∏j, y j ^ m j) = z := by
  rintro _ ⟨e,he,rfl⟩
  exact ⟨e,he,(e.prod_fintype _ (fun j ↦ pow_zero (y j))).symm⟩

section Budget

variable {σ : Type*} [Fintype σ] (hF : IsFunctionField k F)

/-- The cost of the entire box is this one divisor, not the sum of the heights of
all the distinct monomials in it. -/
def common (y : σ → F) (W : σ → ℕ) : Divisor k F := ∑ j, W j • poleDiv hF (y j)

theorem common_nonneg (y : σ → F) (W : σ → ℕ) : 0 ≤ common hF y W :=
  Finset.sum_nonneg fun j _ ↦ nsmul_nonneg (poleDiv_nonneg hF (y j)) _

theorem common_degree (y : σ → F) (W : σ → ℕ) :
    Divisor.degree (common hF y W) = ∑ j, (W j : ℤ) * height hF (y j) := by
  simp [common, height]

theorem common_degree_le (y : σ → F) (W : σ → ℕ) {H : ℝ} (h : ∀j, (height hF (y j):ℝ) ≤ H) :
    (Divisor.degree (common hF y W):ℝ) ≤ (∑ j, W j : ℕ) * H := by
  rw [common_degree]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg _)

/-- A single coefficient-divisor bound for a rational-function basis; this basis
also satisfies the order bounds used by the ramification lemma. -/
structure Bank [Algebra (RatFunc k) F] (τ : F) (D : Divisor k F) where
  b : Module.Basis (Fin (Module.finrank (RatFunc k) F)) (RatFunc k) F
  pole_basis : ∀i, poleDiv hF (b i) ≤ D
  genus_le : (genus k F : ℤ) + height hF τ ≤ Divisor.degree D + 1

open TauCeti.AlgebraicGeometry in
theorem Bank.ord_basis [Algebra (RatFunc k) F] {τ D} (B : Bank hF τ D) (v : Place k F) (i) :
    -D v ≤ v.ord (B.b i) := by
  have hh := WeilDivisor.coeff_le_coeff (B.pole_basis i) v
  rw [coeff_poleDiv] at hh
  change max (-v.ord (B.b i)) 0 ≤ D v at hh
  omega

/-- Arbitrary bounded bank spanning over the literal rational field. -/
theorem bank_of_spans [IsAlgClosed k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] {S : Set F} (hs : Submodule.span (RatFunc k) S = ⊤)
    (D : Divisor k F) (hD : ∀z∈S, poleDiv hF z ≤ D) :
    Nonempty (Bank hF (algebraMap (RatFunc k) F RatFunc.X) D) := by
  let τ := algebraMap (RatFunc k) F RatFunc.X
  have ht : Transcendental k τ := (transcendental_algebraMap_iff (R:=k)
    (algebraMap (RatFunc k) F).injective).mpr RatFunc.transcendental_X
  let := hF.finiteDimensional_adjoin ht
  obtain ⟨b,hb⟩ := basis_of_span (RatFunc k) hs
  obtain ⟨b',hb'⟩ := basis_of_span (k⟮τ⟯ : IntermediateField k F) (to_parameter_span hs)
  have := genus_le_of_basis hF τ ht b' D (fun i ↦ hD _ (hb' i))
  exact ⟨⟨b,fun i ↦ hD _ (hb i),by dsimp [τ] at *; omega⟩⟩

/-- The functional degree on a genuine curve satisfies all axioms of the robust
height normalization, including exact quadratic growth for squares. -/
def degreeHeight : HeightFrame.DegreeHeight F where
  h := fun z ↦ (height hF z : ℝ)
  nonneg z := by exact_mod_cast height_nonneg hF z
  one := by simp
  neg z := by simp
  inv z := by simp
  add_le z w := by exact_mod_cast height_add hF z w
  mul_le z w := by exact_mod_cast height_mul hF z w
  sq z := by simp

end Budget

section Model
open PencilField HeightFrame
variable {c0 E ι V σ : Type} [Field c0] [Field E] [Algebra ℂ E] [Fintype σ]
    {c : c0 →+* ℂ} {T : E} {t : ι→E} (m : CurveModel c T t)

theorem isCurve : IsFunctionField ℂ m.M := ofRatFunc

/-- All monomial certificates and the original spanning set are used over the old field;
the scale, genus, divisor, and both scalar towers of the estimate are in the new model. -/
theorem curve_bank {S : Set E} (hs : Submodule.span (IntermediateField.adjoin ℂ (range (block T t))) S = ⊤)
    (y : σ → E) (W : σ → ℕ) (box : ∀ z ∈ S, ∃ d : σ → ℕ, (∀j, d j ≤ W j) ∧ (∏ j, y j ^ d j) = z) :
    Nonempty (Bank (isCurve m) (m.j T) (common (isCurve m) (m.j ∘ y) W)) := by
  rw [←m.parameter]
  refine bank_of_spans (isCurve m) (m.spans S hs) _ ?_
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨d,hd,rfl⟩ := box z hz
  simpa only [map_prod,map_pow,common,Function.comp_apply] using
    monomial_bound (isCurve m) (m.j ∘ y) W d hd

/-- Applying the model embedding to both split coordinates. -/
def curvePt (p : Pt E) : Pt m.M := (m.j p.1,m.j p.2)

lemma curvePt_chord (p q : Pt E) : chord (curvePt m p) (curvePt m q) = m.j (chord p q) := by
  simp [chord,curvePt]

/-- A named constant-coefficient affine functional of one site. The scalar variables
may be the two split coordinates, or ordinary Cartesian coordinates of the snapshot. -/
def SiteForm (c : c0 →+* ℂ) (x : V → Pt E) (u : E) : Prop :=
  ∃ i : V, ∃ a b l : c0, u = algebraMap ℂ E (c l) +
    algebraMap ℂ E (c a) * (x i).1 + algebraMap ℂ E (c b) * (x i).2

lemma fst_siteForm (x : V → Pt E) (i : V) : SiteForm c x (x i).1 :=
  ⟨i,1,0,0,by simp⟩

lemma snd_siteForm (x : V → Pt E) (i : V) : SiteForm c x (x i).2 :=
  ⟨i,0,1,0,by simp⟩

lemma siteForm_bound {x : V → Pt E} {u : E} (hu : SiteForm c x u) {H : ℝ}
    (hH : ∀i, pointHeight (degreeHeight (isCurve m)) (curvePt m (x i)) ≤ H) :
    (height (isCurve m) (m.j u) : ℝ) ≤ H := by
  obtain ⟨i,a,b,l,rfl⟩ := hu
  let hF := isCurve m
  let z := m.j (x i).1
  let w := m.j (x i).2
  let A := algebraMap ℂ m.M (c a)
  let B := algebraMap ℂ m.M (c b)
  let L := algebraMap ℂ m.M (c l)
  have hA := height_mul hF A z
  have hB := height_mul hF B w
  have hL := height_add hF L (A*z)
  have hb := height_add hF (L+A*z) (B*w)
  simp only [A,B,L,height_const,zero_add] at hA hB hL hb
  have le : height hF (L+A*z+B*w) ≤ height hF z + height hF w := by dsimp [L,A,B]; omega
  have le' : (height hF (L+A*z+B*w):ℝ) ≤ (height hF z:ℝ) + (height hF w:ℝ) := by exact_mod_cast le
  simpa only [map_mul,map_add,←m.coefficients] using (le'.trans (hH i))

/-- Quantities for the valuation, interpolation, and height-normalization arguments,
all at one intrinsic scale in the very same finite extension of `RatFunc ℂ`. -/
structure Controlled {F V σ : Type} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [Fintype σ]
    (hF : IsFunctionField ℂ F) (τ : F) (x : V → Pt F) (J : Finset (Finset V))
    (q : Finset V → Pt F) (y : σ → F) (W : σ → ℕ) (C : ℝ) where
  scale : ℝ
  pos : 0 < scale
  mean : scale * J.card = ∑ e∈J, edgeHeight (degreeHeight hF) x e
  one_le : 1 ≤ C * scale
  site_le : ∀ i, pointHeight (degreeHeight hF) (x i) ≤ C * scale
  center_le : ∀ e ∈ J, pointHeight (degreeHeight hF) (q e) ≤ C * scale
  chord_le : ∀ e ∈ J, ∀ f ∈ J, (height hF (chord (q e) (q f)):ℝ) ≤ C * scale
  seed_le : ∀ j, (height hF (y j):ℝ) ≤ C * scale
  parameter_le : (height hF τ:ℝ) ≤ C * scale
  bank : Bank hF τ (common hF y W)
  degree_le : (Divisor.degree (common hF y W):ℝ) ≤ (∑j,W j : ℕ) * (C * scale)
  genus_le : (genus ℂ F:ℝ) ≤ (∑j,W j : ℕ) * (C * scale)
  high : ∃ J' ⊆ J, (J.card:ℝ) ≤ C*J'.card ∧
    ∀e∈J',∃i∈e,∃j∈e,scale/18 < (height hF (chord (x i) (x j)):ℝ)

/-- The genus/scale and common-divisor-degree/scale quotients are both bounded by
`C` times a uniform upper bound on the *sum* (not the product) of all box widths. -/
theorem Controlled.complexity {F V σ : Type} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
    [Fintype σ] {hF : IsFunctionField ℂ F} {τ : F} {x : V → Pt F} {J : Finset (Finset V)}
    {q : Finset V → Pt F} {y : σ → F} {W : σ → ℕ} {C : ℝ}
    (p : Controlled hF τ x J q y W C) {r : ℝ} (hW : ((∑j,W j : ℕ):ℝ) ≤ r) :
    (genus ℂ F:ℝ)/p.scale ≤ r*C ∧
      (Divisor.degree (common hF y W):ℝ)/p.scale ≤ r*C := by
  have hCs : 0 ≤ C*p.scale := zero_le_one.trans p.one_le
  have hr := mul_le_mul_of_nonneg_right hW hCs
  constructor
  · exact (div_le_iff₀ p.pos).mpr ((p.genus_le.trans hr).trans_eq (mul_assoc _ _ _).symm)
  · exact (div_le_iff₀ p.pos).mpr ((p.degree_le.trans hr).trans_eq (mul_assoc _ _ _).symm)

set_option maxHeartbeats 700000 in
/-- A dense core in its original pre-pinned frame, a sparse bank, and a pencil model
produce simultaneous pole and genus budgets. One nonconstant original center-chord
suffices for positivity. Both the parameter and the bank variables only need to be
constant-coefficient affine functions of sites. -/
theorem pinned_curve_budget (d : ℕ) (hd : 0 < d) : ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {c0 E ι σ V : Type} [Field c0] [Field E] [Algebra ℂ E] [Fintype V] [DecidableEq V] [Fintype σ]
    {c : c0 →+* ℂ} {T : E} {t : ι→E} (m : CurveModel c T t)
    (x : V → Pt E) (J : Finset (Finset V)) (q : Finset V → Pt E) (y : σ → E) (W : σ → ℕ) (S : Set E),
    Submodule.span (IntermediateField.adjoin ℂ (range (block T t))) S = ⊤ →
    (∀z∈S, ∃ a : σ → ℕ, (∀j,a j ≤ W j) ∧ (∏j, y j ^ a j) = z) →
    SiteForm c x T → (∀j, SiteForm c x (y j)) →
    N ≤ Fintype.card V → Fintype.card V ^ 2 ≤ d * J.card → Pocket J → Linear J →
    Function.Injective (fun i ↦ (x i).1) → Function.Injective (fun i ↦ (x i).2) →
    Set.InjOn (fun e ↦ (q e).2) J → (∀e∈J, e.card = 3) → (∀e∈J, ∀i∈e, unit (x i) (q e)) →
    (∃r, x r = (0,0)) → (∃e∈J,∃i∈e, (x i).1 - (q e).1 = 1) →
    (∃e∈J,∃f∈J, Transcendental ℂ (chord (q e) (q f))) →
    Nonempty (Controlled (isCurve m) (m.j T) (curvePt m ∘ x) J (curvePt m ∘ q) (m.j ∘ y) W C) := by
  classical
  obtain ⟨N,C,hC,core⟩ := pinned_intrinsic_scale d hd
  refine ⟨N,C,hC,?_⟩
  intro c0 E ι σ V _ _ _ _ _ _ c T t m x J q y W S hs hbox hτ hy hn hden hp hl hx hw hq h3 hu
    ⟨root,hr⟩ ⟨e,he,i,hi,hpin⟩ ⟨a,ha,b,hb,htrans⟩
  let hF := isCurve m
  have hz := m.moves _ htrans
  have hZ : 0 < height hF (m.j (chord (q a) (q b))) :=
    lt_of_le_of_ne (height_nonneg hF _) (fun h ↦ hz ((height_eq_zero_iff_alg hF _).mp h.symm))
  obtain ⟨H,hH,hmean,hsites,hcent,hch,hhigh⟩ := core (degreeHeight hF) (curvePt m ∘ x) J (curvePt m ∘ q)
    hn hden hp hl (m.j.injective.comp hx) (m.j.injective.comp hw)
    (fun a ha b hb heq ↦ hq ha hb (m.j.injective heq)) h3
    (fun e he i hi ↦ by change chord (curvePt m _) (curvePt m _) = 1; rw [curvePt_chord,hu e he i hi,map_one])
    ⟨root,by simp [hr,curvePt]⟩
    ⟨e,he,i,hi,by change m.j _ - m.j _ = 1; rw [←map_sub,hpin,map_one]⟩
    ⟨a,ha,b,hb,by change (0:ℝ) < height hF (chord (curvePt m _) (curvePt m _)); rw [curvePt_chord]; exact_mod_cast hZ⟩
  have hseed j := siteForm_bound m (hy j) hsites
  have hpar := siteForm_bound m hτ hsites
  have hTc : Transcendental ℂ (m.j T) := by
    rw [←m.parameter]; exact (transcendental_algebraMap_iff (R:=ℂ) (algebraMap (RatFunc ℂ) m.M).injective).mpr RatFunc.transcendental_X
  have hparZ : 1 ≤ height hF (m.j T) := by
    have := height_nonneg hF (m.j T)
    have hn := mt (height_eq_zero_iff_alg hF (m.j T)).mp hTc
    omega
  obtain ⟨bank⟩ := curve_bank m hs y W hbox
  have hdeg := common_degree_le hF (m.j ∘ y) W hseed
  have hgen := bank.genus_le
  have hG : (genus ℂ m.M : ℤ) ≤ Divisor.degree (common hF (m.j ∘ y) W) := by
    change (genus ℂ m.M : ℤ) + height hF (m.j T) ≤ Divisor.degree (common hF (m.j ∘ y) W) + 1 at hgen
    omega
  have pone : (1:ℝ) ≤ height hF (m.j T) := by exact_mod_cast hparZ
  have pg : (genus ℂ m.M : ℝ) ≤ Divisor.degree (common hF (m.j ∘ y) W) := by exact_mod_cast hG
  exact ⟨⟨H,hH,hmean,pone.trans hpar,hsites,hcent,hch,hseed,hpar,bank,hdeg,pg.trans hdeg,hhigh⟩⟩

end Model
end Erdos104.CurveBank
