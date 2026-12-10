import Submission.Proof.Work.PolarFamily32
import Submission.Proof.Work.PolarCanonical5
import Submission.Proof.Work.SignedCoords

/-! # Nonsingular Witt root: true incidences in 32 independent-column charts

Stand-alone production closure of the surplus-Witt witness construction. In particular
there is only one signed-decomposition provider (`Work.SignedCoords`). The matrices
have exactly `a+b-1` parameters and `a` independent columns at every real parameter.
The degree budget and the cardinality of the menu are independent of the input.
-/

namespace Erdos1083.SurplusSphere

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A rational unit direction; `true` sends the zero parameter to the north pole. -/
noncomputable def dir (side : Bool) (u : F) : WithLp 2 (F × ℝ) :=
  let q := ‖u‖ ^ 2
  let z := (1 - q) / (1 + q)
  WithLp.toLp 2 ((2 / (1 + q)) • u, if side then z else -z)

@[simp] theorem dir_fst (side : Bool) (u : F) :
    (dir side u).fst = (2 / (1 + ‖u‖ ^ 2)) • u := rfl

@[simp] theorem dir_snd (side : Bool) (u : F) :
    (dir side u).snd = if side then (1 - ‖u‖ ^ 2) / (1 + ‖u‖ ^ 2)
      else -((1 - ‖u‖ ^ 2) / (1 + ‖u‖ ^ 2)) := rfl

/-- Both charts take values on the unit sphere. -/
@[simp] theorem dir_norm (side : Bool) (u : F) : ‖dir side u‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, one_pow]
  have hz : ‖(dir side u).snd‖ = ‖(1 - ‖u‖ ^ 2) / (1 + ‖u‖ ^ 2)‖ := by
    cases side <;> simp
  simp only [hz, dir_fst, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- Every unit vector in the L² product occurs in one of the charts. -/
theorem exists_dir (v : WithLp 2 (F × ℝ)) (hv : ‖v‖ = 1) :
    ∃ (side : Bool) (u : F), dir side u = v := by
  let t := ‖v.snd‖
  have ht : 0 < 1 + t := by dsimp [t]; positivity
  let u := (1 + t)⁻¹ • v.fst
  have hrecover : (1 + t) • u = v.fst := by simp [u, smul_smul, ht.ne']
  have hsphere : ((1 + t) * ‖u‖) ^ 2 + t ^ 2 = 1 := by
    rw [← norm_smul_of_nonneg ht.le, hrecover]
    change ‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2 = 1
    rw [← WithLp.prod_norm_sq_eq_of_L2, hv, one_pow]
  have hden : (1 + t) * (1 + ‖u‖ ^ 2) = 2 := by
    apply mul_left_cancel₀ ht.ne'
    linear_combination hsphere
  have hne : 1 + ‖u‖ ^ 2 ≠ 0 := by positivity
  have hfst : (2 / (1 + ‖u‖ ^ 2)) • u = v.fst := by
    rwa [(div_eq_iff hne).2 hden.symm]
  have hz : (1 - ‖u‖ ^ 2) / (1 + ‖u‖ ^ 2) = t := by
    apply (div_eq_iff hne).2
    linear_combination -hden
  by_cases h : 0 ≤ v.snd
  · refine ⟨true, u, WithLp.ofLp_injective 2 (Prod.ext hfst ?_)⟩
    exact hz.trans (Real.norm_of_nonneg h)
  · refine ⟨false, u, WithLp.ofLp_injective 2 (Prod.ext hfst ?_)⟩
    change -((1 - ‖u‖ ^ 2) / (1 + ‖u‖ ^ 2)) = v.snd
    rw [hz, show t = -v.snd from Real.norm_of_nonpos (le_of_not_ge h), neg_neg]

/-- Every vector is its norm times a chart direction, including the zero vector. -/
theorem exists_ray_norm (w : WithLp 2 (F × ℝ)) :
    ∃ (side : Bool) (u : F), ‖w‖ • dir side u = w := by
  by_cases hw : w = 0
  · subst w
    exact ⟨true, 0, by simp⟩
  · obtain ⟨side, u, hu⟩ := exists_dir (NormedSpace.normalize w) (NormedSpace.norm_normalize hw)
    exact ⟨side, u, by rw [hu, NormedSpace.norm_smul_normalize]⟩
end Erdos1083.SurplusSphere

noncomputable section

namespace Erdos1083.SurplusWitness

open SurplusSphere
open Module (finrank)
open Submodule
open scoped RealInnerProductSpace

/-- A block with one distinguished coordinate. -/
abbrev L (F : Type*) := WithLp 2 (F × ℝ)

/-- One entire definite block with a prescribed `U`-dimensional leading subspace. -/
abbrev Block (U F : Type*) := WithLp 2 (U × L F)

/-- The two definite blocks; the null test is equality of their norms. -/
abbrev Ambient (U P N : Type*) := Block U P × Block U N

/-- Coordinates for the positive and negative extra directions, the Householder normal,
and the cutting hyperplane normal. -/
abbrev Params (U P N : Type*) := P × N × U × U

/-- Only these discrete choices accompany the vector parameters. -/
structure Axes where
  positive : Bool
  negative : Bool
  reflect : Bool
  house : Bool
  cut : Bool
  deriving Fintype, DecidableEq

variable {U P N : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup N] [InnerProductSpace ℝ N]

/-- Embed the common `(A+1)`-space isometrically, using a chart direction as the
last component of the embedding. -/
def embed (b : Bool) (v : P) : L U →ₗᵢ[ℝ] Block U P :=
  LinearIsometry.withLpProdMap 2 LinearIsometry.id (LinearIsometry.toSpanSingleton ℝ _ (dir_norm b v))

@[simp] theorem embed_apply (b : Bool) (v : P) (e : L U) :
    embed b v e = WithLp.toLp 2 (e.fst, e.snd • dir b v) := rfl

/-- Compression to the common space is exact on the range of the embedding and is
linear for fixed chart parameters. -/
def compress (b : Bool) (v : P) (z : Block U P) : L U :=
  WithLp.toLp 2 (z.fst, ⟪dir b v, z.snd⟫)

@[simp] theorem compress_embed (b : Bool) (v : P) (e : L U) :
    compress b v (embed b v e) = e := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  · change ⟪dir b v, e.snd • dir b v⟫ = e.snd
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, dir_norm, one_pow, mul_one]

/-- A reflection, with the identity available as one extra discrete case. -/
def rot (use side : Bool) (u : U) : L U ≃ₗᵢ[ℝ] L U :=
  if use then (ℝ ∙ dir side u)ᗮ.reflection else LinearIsometryEquiv.refl ℝ (L U)

/-- An explicit formula for the reflection in unit normal coordinates. -/
theorem rot_apply (use side : Bool) (u : U) (x : L U) :
    rot use side u x = if use then x - (2 * ⟪dir side u, x⟫) • dir side u else x := by
  cases use with
  | false => rfl
  | true =>
    simp only [rot, if_true, reflection_orthogonal_apply, reflection_singleton_apply,
      dir_norm, RCLike.ofReal_one, one_pow, div_one, neg_sub, two_smul, two_mul, add_smul]

/-- Every equal-norm pair admits a match, including the coincident and zero cases. -/
theorem exists_rot (x z : L U) (h : ‖x‖ = ‖z‖) :
    ∃ (use side : Bool) (u : U), rot use side u x = z := by
  by_cases hdiff : x = z
  · exact ⟨false, false, 0, hdiff⟩
  obtain ⟨side, u, hu⟩ := exists_ray_norm (x - z)
  have hne := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hdiff)
  refine ⟨true, side, u, ?_⟩
  change (ℝ ∙ dir side u)ᗮ.reflection x = z
  have hs : ℝ ∙ (x - z) = ℝ ∙ dir side u := by
    conv_lhs => rw [← hu]
    exact span_singleton_smul_eq hne.isUnit _
  simpa only [hs] using reflection_sub h

/-- The full isometric graph before its hyperplane cut. -/
def graphMap (d : Axes) (v : Params U P N) : L U →ₗ[ℝ] Ambient U P N :=
  (embed d.positive v.1).toLinearMap.prod
    ((embed d.negative v.2.1).toLinearMap.comp (rot d.reflect d.house v.2.2.1).toLinearMap)

@[simp] theorem graphMap_fst (d : Axes) (v : Params U P N) (e : L U) :
    (graphMap d v e).1 = embed d.positive v.1 e := rfl

@[simp] theorem graphMap_snd (d : Axes) (v : Params U P N) (e : L U) :
    (graphMap d v e).2 = embed d.negative v.2.1 (rot d.reflect d.house v.2.2.1 e) := rfl

theorem graphMap_injective (d : Axes) (v : Params U P N) : Function.Injective (graphMap d v) :=
  fun _ _ h ↦ (embed d.positive v.1).injective (congrArg Prod.fst h)

/-- The rank-`A` witness space. -/
def carrier (d : Axes) (v : Params U P N) : Submodule ℝ (Ambient U P N) :=
  ((ℝ ∙ dir d.cut v.2.2.2)ᗮ).map (graphMap d v)

/-- Every individual witness is totally null for the split form. -/
theorem carrier_null (d : Axes) (v : Params U P N) {b : Ambient U P N} (hb : b ∈ carrier d v) :
    ‖b.1‖ = ‖b.2‖ := by
  rcases hb with ⟨e, _, rfl⟩
  change ‖embed d.positive v.1 e‖ = ‖embed d.negative v.2.1 (rot d.reflect d.house v.2.2.1 e)‖
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]

section Finrank

variable [FiniteDimensional ℝ U]

theorem finrank_L : finrank ℝ (L U) = finrank ℝ U + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (U × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- The blue fiber of every chart parameter is precisely `A`-dimensional before
projectivizing. -/
theorem carrier_finrank (d : Axes) (v : Params U P N) : finrank ℝ ↥(carrier d v) = finrank ℝ U := by
  let _ : Fact (finrank ℝ (L U) = finrank ℝ U + 1) := ⟨finrank_L⟩
  rw [carrier, ← (Submodule.equivMapOfInjective _ (graphMap_injective d v) _).finrank_eq]
  apply finrank_orthogonal_span_singleton
  exact norm_ne_zero_iff.mp (by rw [dir_norm]; exact one_ne_zero)

end Finrank

/-- Choose the normal of a hyperplane contained in a prescribed kernel, containing
a prescribed point of it. This only needs `A>0`, even when the functional vanishes. -/
theorem exists_cut [FiniteDimensional ℝ U] (hA : 0 < finrank ℝ U)
    (q : L U →ₗ[ℝ] ℝ) (e : L U) (he : q e = 0) :
    ∃ (side : Bool) (u : U), e ∈ (ℝ ∙ dir side u)ᗮ ∧ (ℝ ∙ dir side u)ᗮ ≤ q.ker := by
  let l := (InnerProductSpace.toDual ℝ (L U)).symm q.toContinuousLinearMap
  have hl (x : L U) : ⟪l, x⟫ = q x := InnerProductSpace.toDual_symm_apply
  suffices ∃ n : L U, n ≠ 0 ∧ e ∈ (ℝ ∙ n)ᗮ ∧ (ℝ ∙ n)ᗮ ≤ q.ker by
    obtain ⟨n, hn, hn₁, hn₂⟩ := this
    obtain ⟨b, u, hu⟩ := exists_ray_norm n
    have hspan : ℝ ∙ dir b u = ℝ ∙ n := by
      calc
        _ = ℝ ∙ ‖n‖ • dir b u := (span_singleton_smul_eq (norm_ne_zero_iff.mpr hn).isUnit _).symm
        _ = _ := by rw [hu]
    exact ⟨b, u, hspan ▸ hn₁, hspan ▸ hn₂⟩
  by_cases hf : l = 0
  · have hq : q = 0 := by ext x; simp [← hl, hf]
    have hh : (ℝ ∙ e)ᗮ ≠ ⊥ := by
      intro he0
      have hd := (ℝ ∙ e).finrank_add_finrank_orthogonal (𝕜 := ℝ)
      have he1 : finrank ℝ (ℝ ∙ e) ≤ 1 := by
        simpa using finrank_span_le_card (R := ℝ) ({e} : Set (L U))
      rw [he0, finrank_bot, add_zero, finrank_L] at hd
      omega
    obtain ⟨n, hn, hn0⟩ := exists_mem_ne_zero_of_ne_bot hh
    exact ⟨n, hn0, mem_orthogonal_singleton_iff_inner_right.mpr
      (mem_orthogonal_singleton_iff_inner_left.mp hn), by simp [hq]⟩
  · exact ⟨l, hf, mem_orthogonal_singleton_iff_inner_right.mpr ((hl e).trans he), fun x hx ↦
      (hl x).symm.trans (mem_orthogonal_singleton_iff_inner_right.mp hx)⟩

/-- Exact chart criterion for every covector and null point. -/
theorem incidence_iff [FiniteDimensional ℝ U] (hA : 0 < finrank ℝ U)
    (q : Ambient U P N →ₗ[ℝ] ℝ) (b : Ambient U P N) (hn : ‖b.1‖ = ‖b.2‖) :
    q b = 0 ↔ ∃ (d : Axes) (v : Params U P N), b ∈ carrier d v ∧ carrier d v ≤ q.ker := by
  constructor
  · intro h
    obtain ⟨ds, s, hs⟩ := exists_ray_norm b.1.snd
    obtain ⟨dt, t, ht⟩ := exists_ray_norm b.2.snd
    let x := WithLp.toLp 2 (b.1.fst, ‖b.1.snd‖)
    let y := WithLp.toLp 2 (b.2.fst, ‖b.2.snd‖)
    have hx : embed ds s x = b.1 := WithLp.ofLp_injective 2 (Prod.ext rfl hs)
    have hy : embed dt t y = b.2 := WithLp.ofLp_injective 2 (Prod.ext rfl ht)
    have heq : ‖x‖ = ‖y‖ := by
      rw [← hx, ← hy] at hn
      simpa only [LinearIsometry.norm_map] using hn
    obtain ⟨du, dn, n, hr⟩ := exists_rot x y heq
    let d0 : Axes := ⟨ds, dt, du, dn, false⟩
    let v0 : Params U P N := (s, t, n, 0)
    have he : graphMap d0 v0 x = b := Prod.ext hx (by change embed dt t (rot du dn n x) = b.2; rwa [hr])
    obtain ⟨da, a, ha₁, ha₂⟩ := exists_cut hA (q.comp (graphMap d0 v0)) x (by
      change q (graphMap d0 v0 x) = 0; rwa [he])
    refine ⟨⟨ds, dt, du, dn, da⟩, (s, t, n, a), ⟨x, ha₁, he⟩, ?_⟩
    rintro _ ⟨y', hy', rfl⟩
    exact ha₂ hy'
  · rintro ⟨d, v, h₁, h₂⟩
    exact h₂ h₁

end Erdos1083.SurplusWitness
end

namespace Erdos1083.RationalMaps

open MvPolynomial

variable {σ : Type*}

/-- A quotient of two real multivariate polynomials with nowhere-zero denominator. -/
def Regular (f : (σ → ℝ) → ℝ) : Prop :=
  ∃ p q : MvPolynomial σ ℝ, (∀ x, eval x q ≠ 0) ∧ ∀ x, eval x q * f x = eval x p

namespace Regular

variable {f g : (σ → ℝ) → ℝ}

theorem congr (hf : Regular f) (h : ∀ x, f x = g x) : Regular g := (funext h) ▸ hf

@[simp] theorem polynomial (p : MvPolynomial σ ℝ) : Regular (fun x ↦ eval x p) :=
  ⟨p, 1, by simp, by simp⟩

@[simp] theorem const (c : ℝ) : Regular (σ := σ) (fun _ ↦ c) := by
  simpa only [eval_C] using polynomial (C c : MvPolynomial σ ℝ)

@[simp] theorem proj (i : σ) : Regular (fun x : σ → ℝ ↦ x i) := by
  simpa only [eval_X] using polynomial (X i : MvPolynomial σ ℝ)

theorem neg (hf : Regular f) : Regular (fun x ↦ -f x) := by
  obtain ⟨p, q, hq, h⟩ := hf
  exact ⟨-p, q, hq, fun x ↦ by rw [map_neg, mul_neg, h]⟩

theorem add (hf : Regular f) (hg : Regular g) : Regular (fun x ↦ f x + g x) := by
  obtain ⟨p, q, hq, h⟩ := hf
  obtain ⟨r, s, hs, k⟩ := hg
  refine ⟨p * s + q * r, q * s, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [map_mul]; exact mul_ne_zero (hq x) (hs x)
  · simp only [map_mul, map_add, ← h x, ← k x]
    ring

theorem sub (hf : Regular f) (hg : Regular g) : Regular (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Regular f) (hg : Regular g) : Regular (fun x ↦ f x * g x) := by
  obtain ⟨p, q, hq, h⟩ := hf
  obtain ⟨r, s, hs, k⟩ := hg
  refine ⟨p * r, q * s, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [map_mul]; exact mul_ne_zero (hq x) (hs x)
  · simp only [map_mul, ← h x, ← k x]
    ring

theorem pow (hf : Regular f) (n : ℕ) : Regular (fun x ↦ f x ^ n) := by
  obtain ⟨p, q, hq, h⟩ := hf
  exact ⟨p ^ n, q ^ n, fun x ↦ by rw [map_pow]; exact pow_ne_zero n (hq x),
    fun x ↦ by rw [map_pow, map_pow, ← mul_pow, h]⟩

/-- Inversion is allowed when the function itself is nowhere zero. -/
theorem inv (hf : Regular f) (hn : ∀ x, f x ≠ 0) : Regular (fun x ↦ (f x)⁻¹) := by
  obtain ⟨p, q, hq, h⟩ := hf
  refine ⟨q, p, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← h]; exact mul_ne_zero (hq x) (hn x)
  · rw [← h]; simp [hn x]

theorem div (hf : Regular f) (hg : Regular g) (hn : ∀ x, g x ≠ 0) :
    Regular (fun x ↦ f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)

theorem sum {ι : Type*} (s : Finset ι) {u : ι → (σ → ℝ) → ℝ}
    (hu : ∀ i ∈ s, Regular (u i)) : Regular (fun x ↦ ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (σ := σ) 0)
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hu i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))

alias finset_sum := sum

end Regular

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- Every linear functional of the given map is globally regular. -/
def Coord (f : (σ → ℝ) → E) : Prop :=
  ∀ l : E →ₗ[ℝ] ℝ, Regular (fun x ↦ l (f x))

namespace Coord

variable {f f' : (σ → ℝ) → E} {g : (σ → ℝ) → F}

theorem congr (hf : Coord f) (h : ∀ x, f x = f' x) : Coord f' := (funext h) ▸ hf

@[simp] theorem const (v : E) : Coord (σ := σ) (fun _ ↦ v) := fun l ↦ Regular.const (l v)

/-- Postcomposition with a fixed linear map needs no dimension hypothesis. -/
theorem map (hf : Coord f) (L : E →ₗ[ℝ] F) : Coord (fun x ↦ L (f x)) :=
  fun l ↦ hf (l.comp L)

theorem neg (hf : Coord f) : Coord (fun x ↦ -f x) := by
  intro l
  simpa only [map_neg] using (hf l).neg

theorem add (hf : Coord f) (hf' : Coord f') : Coord (fun x ↦ f x + f' x) := by
  intro l
  simpa only [map_add] using (hf l).add (hf' l)

theorem sub (hf : Coord f) (hf' : Coord f') : Coord (fun x ↦ f x - f' x) := by
  intro l
  simpa only [map_sub] using (hf l).sub (hf' l)

theorem smul {c : (σ → ℝ) → ℝ} (hc : Regular c) (hf : Coord f) :
    Coord (fun x ↦ c x • f x) := by
  intro l
  simpa only [map_smul, smul_eq_mul] using hc.mul (hf l)

theorem sum {ι : Type*} (s : Finset ι) {u : ι → (σ → ℝ) → E}
    (hu : ∀ i ∈ s, Coord (u i)) : Coord (fun x ↦ ∑ i ∈ s, u i x) := by
  intro l
  simpa only [map_sum] using Regular.sum s (fun i hi ↦ hu i hi l)

alias finset_sum := sum

theorem prod (hf : Coord f) (hg : Coord g) : Coord (fun x ↦ (f x, g x)) := by
  simpa only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
    (hf.map (LinearMap.inl ℝ E F)).add (hg.map (LinearMap.inr ℝ E F))

theorem regular {t : (σ → ℝ) → ℝ} (ht : Coord t) : Regular t := ht LinearMap.id

end Coord

/-- For real-valued maps the scalar and vector notions coincide. -/
theorem Regular.coord {t : (σ → ℝ) → ℝ} (ht : Regular t) : Coord t := by
  simpa only [smul_eq_mul, mul_one] using Coord.smul ht (Coord.const (σ := σ) (1 : ℝ))

@[simp] theorem coord_iff_regular {t : (σ → ℝ) → ℝ} : Coord t ↔ Regular t :=
  ⟨Coord.regular, Regular.coord⟩

namespace Coord

variable {f : (σ → ℝ) → E} {g : (σ → ℝ) → F}

/-- In a finite basis, checking its coordinate functionals suffices. -/
theorem of_basis {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ E)
    (h : ∀ i, Regular (fun x ↦ b.coord i (f x))) : Coord f := by
  let _ := Fintype.ofFinite ι
  refine (sum Finset.univ (u := fun i x ↦ b.coord i (f x) • b i)
    (fun i _ ↦ smul (h i) (const (b i)))).congr ?_
  exact fun x ↦ b.sum_repr (f x)

theorem iff_basis {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ E) :
    Coord f ↔ ∀ i, Regular (fun x ↦ b.coord i (f x)) :=
  ⟨fun hf i ↦ hf (b.coord i), of_basis b⟩

theorem entry {ι : Type*} {u : (σ → ℝ) → ι → ℝ} (hu : Coord u) (i : ι) :
    Regular (fun x ↦ u x i) := hu (LinearMap.proj i)

theorem pi {ι : Type*} [Finite ι] {u : (σ → ℝ) → ι → ℝ}
    (h : ∀ i, Regular (fun x ↦ u x i)) : Coord u := by
  apply of_basis (Pi.basisFun ℝ ι)
  simpa only [Module.Basis.coord_apply, Pi.basisFun_repr] using h

@[simp] theorem input_id [Finite σ] : Coord (fun x : σ → ℝ ↦ x) := pi Regular.proj

theorem linear [Finite σ] (L : (σ → ℝ) →ₗ[ℝ] E) : Coord (fun x ↦ L x) := input_id.map L

/-- Turn ordinary real parameters into a vector in the prescribed basis. -/
theorem basis_symm [Finite σ] (b : Module.Basis σ ℝ E) : Coord (fun x ↦ b.equivFun.symm x) :=
  linear b.equivFun.symm.toLinearMap

theorem fst {p : (σ → ℝ) → E × F} (hp : Coord p) : Coord (fun x ↦ (p x).1) :=
  hp.map (LinearMap.fst ℝ E F)

theorem snd {p : (σ → ℝ) → E × F} (hp : Coord p) : Coord (fun x ↦ (p x).2) :=
  hp.map (LinearMap.snd ℝ E F)

/-- A fixed bilinear map preserves rational coordinates. Expanding just the first
argument in a finite basis avoids any dimension assumptions on the other spaces. -/
theorem bilinear [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] F →ₗ[ℝ] G)
    (hf : Coord f) (hg : Coord g) : Coord (fun x ↦ B (f x) (g x)) := by
  let b := Module.finBasis ℝ E
  refine (sum Finset.univ (u := fun i x ↦ b.coord i (f x) • B (b i) (g x))
    (fun i _ ↦ smul (hf (b.coord i)) (hg.map (B (b i))))).congr ?_
  intro x
  simpa only [map_sum, map_smul, LinearMap.flip_apply, Module.Basis.coord_apply] using
    congrArg (B.flip (g x)) (b.sum_repr (f x))

section InnerProduct

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {v w : (σ → ℝ) → V}

theorem inner (hv : Coord v) (hw : Coord w) : Regular (fun x ↦ Inner.inner ℝ (v x) (w x)) :=
  (bilinear (innerₗ V) hv hw).regular

theorem norm_sq (hv : Coord v) : Regular (fun x ↦ ‖v x‖ ^ 2) :=
  (hv.inner hv).congr fun x ↦ real_inner_self_eq_norm_sq (v x)

end InnerProduct

end Coord

section Pullback

variable {τ : Type*} {u : (σ → ℝ) → τ → ℝ} {f : (τ → ℝ) → ℝ} {v : (τ → ℝ) → E}

/-- Substituting regular scalar maps into a polynomial preserves regularity. -/
theorem Regular.eval_comp (p : MvPolynomial τ ℝ) (hu : ∀ i, Regular (fun x ↦ u x i)) :
    Regular (fun x ↦ eval (u x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using const (σ := σ) c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, eval_X] using hp.mul (hu i)

/-- Pull back a regular function through a family of regular scalar entries. -/
theorem Regular.comp_entries (hf : Regular f) (hu : ∀ i, Regular (fun x ↦ u x i)) :
    Regular (fun x ↦ f (u x)) := by
  obtain ⟨p, q, hq, h⟩ := hf
  refine ((eval_comp p hu).div (eval_comp q hu) (fun x ↦ hq (u x))).congr ?_
  intro x
  apply (div_eq_iff (hq (u x))).2
  rw [mul_comm, h]

theorem Regular.comp (hf : Regular f) (hu : Coord u) : Regular (fun x ↦ f (u x)) :=
  hf.comp_entries hu.entry

/-- Composition, in particular pullback along a linear change of real coordinates. -/
theorem Coord.comp (hv : Coord v) (hu : Coord u) : Coord (fun x ↦ v (u x)) :=
  fun l ↦ (hv l).comp hu

end Pullback

end Erdos1083.RationalMaps


namespace Erdos1083.RationalMaps

open MvPolynomial

variable {σ ι : Type*}

/-- A finite family of regular functions admits a common nowhere-zero denominator
and a single degree bound on the numerators. For the empty family the product is
`1` and the supremum of the degrees is `0`. -/
theorem exists_common_numerators [Finite ι] (g : ι → (σ → ℝ) → ℝ)
    (hg : ∀ i, Regular (g i)) :
    ∃ (D : ℕ) (den : MvPolynomial σ ℝ) (num : ι → MvPolynomial σ ℝ),
      (∀ x, eval x den ≠ 0) ∧ (∀ i x, eval x den * g i x = eval x (num i)) ∧
      ∀ i, (num i).totalDegree ≤ D := by
  classical
  let _ := Fintype.ofFinite ι
  choose p q hq hp using hg
  let rest (i : ι) := ∏ j ∈ Finset.univ.erase i, q j
  let num (i : ι) := rest i * p i
  refine ⟨Finset.univ.sup (fun i ↦ (num i).totalDegree), ∏ i, q i, num, ?_, ?_, ?_⟩
  · intro x
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq i x
  · intro i x
    have hden : rest i * q i = ∏ j, q j := Finset.prod_erase_mul _ q (Finset.mem_univ i)
    rw [← hden, map_mul, mul_assoc, hp i x]
    exact (map_mul (eval x) (rest i) (p i)).symm
  · exact fun i ↦ Finset.le_sup (f := fun j ↦ (num j).totalDegree) (Finset.mem_univ i)
end Erdos1083.RationalMaps

noncomputable section

namespace Erdos1083.SurplusWitness

open SurplusSphere RationalMaps
open Module (finrank)
open Submodule
open scoped RealInnerProductSpace

variable {U P N : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup N] [InnerProductSpace ℝ N]
section Dimension

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ P] [FiniteDimensional ℝ N]

theorem finrank_block : finrank ℝ (Block U P) = finrank ℝ U + finrank ℝ P + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (U × L P)).finrank_eq, Module.finrank_prod, finrank_L, add_assoc]

/-- Two fewer real coordinates than the vector dimension of the original space. -/
theorem dimension_identity : finrank ℝ (Params U P N) + 2 = finrank ℝ (Ambient U P N) := by
  dsimp only [Params, Ambient]
  simp only [Module.finrank_prod, finrank_block]
  omega
end Dimension
section Coord

variable {σ : Type*}

private theorem lpPair {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (σ → ℝ) → E} {g : (σ → ℝ) → F}
    (hf : Coord f) (hg : Coord g) : Coord (fun x ↦ WithLp.toLp 2 (f x, g x)) :=
  (hf.prod hg).map (WithLp.linearEquiv 2 ℝ (E × F)).symm.toLinearMap

private theorem lpData {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (σ → ℝ) → WithLp 2 (E × F)}
    (hf : Coord f) : Coord (fun x ↦ ((f x).fst, (f x).snd)) :=
  hf.map (WithLp.linearEquiv 2 ℝ (E × F)).toLinearMap

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ P] [FiniteDimensional ℝ N]

theorem coord_dir (b : Bool) {p : (σ → ℝ) → P} (hp : Coord p) : Coord (fun x ↦ dir b (p x)) := by
  have hsq := hp.norm_sq
  have hone := Regular.const (σ := σ) 1
  have hden : ∀ x, 1 + ‖p x‖^2 ≠ 0 := fun x ↦ by positivity
  have hfst := Coord.smul ((Regular.const 2).div (hone.add hsq) hden) hp
  have hlast := (hone.sub hsq).div (hone.add hsq) hden
  cases b with
  | true => exact lpPair hfst hlast.coord
  | false => exact lpPair hfst hlast.neg.coord

theorem coord_rot (use side : Bool) {n : (σ → ℝ) → U} (hn : Coord n) {v : (σ → ℝ) → L U}
    (hv : Coord v) : Coord (fun x ↦ rot use side (n x) (v x)) := by
  simp only [rot_apply]
  cases use with
  | false => exact hv
  | true =>
    have hDir := coord_dir side hn
    exact hv.sub (Coord.smul ((Regular.const 2).mul (hDir.inner hv)) hDir)

omit [FiniteDimensional ℝ U] in
theorem coord_embed (side : Bool) {p : (σ → ℝ) → P} {e : (σ → ℝ) → L U}
    (hp : Coord p) (he : Coord e) : Coord (fun x ↦ embed side (p x) (e x)) := by
  have hd := lpData he
  exact lpPair hd.fst (Coord.smul hd.snd.regular (coord_dir side hp))
theorem coord_graph (d : Axes) {v : (σ → ℝ) → Params U P N} (hv : Coord v)
    {e : (σ → ℝ) → L U} (he : Coord e) : Coord (fun x ↦ graphMap d (v x) (e x)) :=
  (coord_embed d.positive hv.fst he).prod
    (coord_embed d.negative hv.snd.fst (coord_rot d.reflect d.house hv.snd.snd.fst he))

end Coord
end Erdos1083.SurplusWitness
end

noncomputable section

namespace Erdos1083.SurplusTransport

open SurplusWitness
open Module (finrank)
open Submodule
open scoped RealInnerProductSpace

/-- An individual Euclidean coordinate space (also for dimension zero). -/
abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- The surplus block after reserving `A` coordinates and a single chart axis. -/
abbrev Extra (A k : ℕ) := Euc (k - A - 1)

abbrev World (A p n : ℕ) := Ambient (Euc A) (Extra A p) (Extra A n)
abbrev Parameters (A p n : ℕ) := Params (Euc A) (Extra A p) (Extra A n)

private theorem block_rank {A k : ℕ} (h : A < k) :
    finrank ℝ (Block (Euc A) (Extra A k)) = k := by
  rw [finrank_block, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  omega

/-- Repackage ordinary orthonormal coordinates as a nested L² block. -/
private def blockIsometry {A k : ℕ} (h : A < k) : Euc k ≃ₗᵢ[ℝ] Block (Euc A) (Extra A k) :=
  ((stdOrthonormalBasis ℝ _).reindex (finCongr (block_rank h))).repr.symm

private def blockEquiv {A k : ℕ} (h : A < k) :
    SignedCoords.Coord k ≃ₗ[ℝ] Block (Euc A) (Extra A k) :=
  (WithLp.linearEquiv 2 ℝ _).symm.trans (blockIsometry h).toLinearEquiv

private theorem norm_blockEquiv_sq {A k : ℕ} (h : A < k) (x : SignedCoords.Coord k) :
    ‖blockEquiv h x‖ ^ 2 = ∑ i, x i ^ 2 := by
  change ‖blockIsometry h (WithLp.toLp 2 x)‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map]
  exact EuclideanSpace.real_norm_sq_eq _

/-- An equivalence, not just a map out of the signed coordinate model. -/
def modelEquiv {A p n : ℕ} (hs : A < min p n) : SignedCoords.Model p n 0 ≃ₗ[ℝ] World A p n :=
  (blockEquiv (lt_min_iff.mp hs).1).prodCongr
    (LinearEquiv.prodUnique.trans (blockEquiv (lt_min_iff.mp hs).2))

theorem form_modelEquiv {A p n : ℕ} (hs : A < min p n) (z : SignedCoords.Model p n 0) :
    SignedCoords.form p n 0 z = ‖(modelEquiv hs z).1‖ ^ 2 - ‖(modelEquiv hs z).2‖ ^ 2 := by
  rw [SignedCoords.form_apply]
  exact congrArg₂ (· - ·) (norm_blockEquiv_sq (lt_min_iff.mp hs).1 z.1).symm
    (norm_blockEquiv_sq (lt_min_iff.mp hs).2 z.2.1).symm

theorem world_finrank {A p n : ℕ} (hs : A < min p n) : finrank ℝ (World A p n) = p + n := by
  rw [Module.finrank_prod, block_rank (lt_min_iff.mp hs).1, block_rank (lt_min_iff.mp hs).2]

theorem parameters_finrank {A B p n : ℕ} (hs : A < min p n) (hd : p + n = A + B + 1) :
    finrank ℝ (Parameters A p n) = A + B - 1 := by
  have h : finrank ℝ (Parameters A p n) + 2 = finrank ℝ (World A p n) := dimension_identity
  rw [world_finrank hs] at h
  omega

/-- Synthesis from exactly `H=A+B-1` real parameters. This is independent of `V,Q`. -/
def parameterEquiv {A B p n : ℕ} (hs : A < min p n) (hd : p + n = A + B + 1) :
    (Fin (A + B - 1) → ℝ) ≃ₗ[ℝ] Parameters A p n :=
  (Module.finBasisOfFinrankEq ℝ _ (parameters_finrank hs hd)).equivFun.symm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A presentation in signed L² blocks. No norm or inner product is installed on `V`. -/
structure Chart (Q : QuadraticForm ℝ V) (A p n : ℕ) where
  equiv : V ≃ₗ[ℝ] World A p n
  form_eq : ∀ x, Q x = ‖(equiv x).1‖ ^ 2 - ‖(equiv x).2‖ ^ 2

variable {A B p n : ℕ}

section Construction

variable [FiniteDimensional ℝ V]

/-- Transport all of `V` by signed coordinates, then drop the trivial radical
block and regroup the remaining coordinates by block isometries. -/
def ofSignature (Q : QuadraticForm ℝ V) (hp : sigPos Q = p) (hn : sigNeg Q = n)
    (hr : Q.radical = ⊥) (hs : A < min p n) : Chart Q A p n :=
  let J := SignedCoords.coordinatesOf Q hp hn (r := 0) (by simp [hr])
  { equiv := J.toLinearEquiv.trans (modelEquiv hs)
    form_eq := fun x ↦ (J.map_app x).symm.trans (form_modelEquiv hs (J x)) }
end Construction

private theorem line_generator {M : Type*} [AddCommGroup M] [Module ℝ M]
    (T : Submodule ℝ M) (hT : finrank ℝ T = 1) : ∃ a, T = ℝ ∙ a := by
  have : FiniteDimensional ℝ T := .of_finrank_eq_succ hT
  exact (isPrincipal_iff T).mp ((T.finrank_le_one_iff_isPrincipal).mp hT.le)

private theorem mem_ann_iff {M : Type*} [AddCommGroup M] [Module ℝ M]
    (q : Module.Dual ℝ M) (T : Submodule ℝ M) : q ∈ T.dualAnnihilator ↔ T ≤ q.ker :=
  (mem_dualAnnihilator q).trans ⟨fun h _ hy ↦ h _ hy, fun h _ hy ↦ h hy⟩
namespace Chart

variable {Q : QuadraticForm ℝ V} (C : Chart Q A p n)

/-- The witness as an actual submodule in the original space. -/
def space (d : Axes) (v : Parameters A p n) : Submodule ℝ V :=
  (carrier d v).comap C.equiv.toLinearMap

theorem mem_space_iff (d : Axes) (v : Parameters A p n) (x : V) :
    x ∈ C.space d v ↔ C.equiv x ∈ carrier d v := Iff.rfl
theorem null_iff (x : V) : Q x = 0 ↔ ‖(C.equiv x).1‖ = ‖(C.equiv x).2‖ := by
  rw [C.form_eq, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem space_null (d : Axes) (v : Parameters A p n) {x : V} (hx : x ∈ C.space d v) : Q x = 0 :=
  (C.null_iff x).2 (carrier_null d v ((C.mem_space_iff d v x).1 hx))
theorem space_finrank (d : Axes) (v : Parameters A p n) : finrank ℝ (C.space d v) = A :=
  (C.equiv.ofSubmodule' (carrier d v)).finrank_eq.trans
    ((carrier_finrank d v).trans finrank_euclideanSpace_fin)

/-- The blue point is pushed forward by `I`; the red covector is pushed forward by composing
with `I.symm`, not with `I`. -/
theorem space_le_ker_iff (d : Axes) (v : Parameters A p n) (q : Module.Dual ℝ V) :
    C.space d v ≤ q.ker ↔ carrier d v ≤ (q.comp C.equiv.symm.toLinearMap).ker := by
  constructor
  · intro h z hz
    have hx : C.equiv.symm z ∈ C.space d v := (C.mem_space_iff ..).2 (by simpa using hz)
    exact h hx
  · intro h x hx
    have he : q (C.equiv.symm (C.equiv x)) = 0 := h ((C.mem_space_iff ..).1 hx)
    exact (C.equiv.symm_apply_apply x) ▸ he
theorem dual_fiber_finrank [FiniteDimensional ℝ V] (d : Axes) (v : Parameters A p n) :
    finrank ℝ (C.space d v).dualAnnihilator + A = finrank ℝ V := by
  rw [add_comm]
  simpa only [C.space_finrank] using Subspace.finrank_add_finrank_dualAnnihilator_eq (C.space d v)

/-- For `dim V=A+B+1`, each red fiber has vector rank `B+1`, not `B`. -/
theorem dual_fiber_finrank_eq [FiniteDimensional ℝ V] (hd : finrank ℝ V = A + B + 1)
    (d : Axes) (v : Parameters A p n) : finrank ℝ (C.space d v).dualAnnihilator = B + 1 := by
  have h := C.dual_fiber_finrank d v
  omega

/-- Original covector and original null vector, with the witness in `V`. -/
theorem incidence_iff (hA : 0 < A) (q : Module.Dual ℝ V) (b : V) (hb : Q b = 0) :
    q b = 0 ↔ ∃ (d : Axes) (v : Parameters A p n), b ∈ C.space d v ∧ C.space d v ≤ q.ker := by
  have ha : 0 < finrank ℝ (Euc A) := by rwa [finrank_euclideanSpace_fin]
  have h := SurplusWitness.incidence_iff ha (q.comp C.equiv.symm.toLinearMap)
    (C.equiv b) ((C.null_iff b).1 hb)
  simpa only [C.mem_space_iff, C.space_le_ker_iff, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] using h

/-- The bare red/blue labels are whole rank-one submodules. The left side is exactly
`PolarClaims5.Annihilates R L` by definition, without a dependency on that interface. -/
theorem line_incidence_iff (hA : 0 < A) (R : Submodule ℝ (Module.Dual ℝ V)) (L : Submodule ℝ V)
    (hR : finrank ℝ R = 1) (hL : finrank ℝ L = 1) (hnull : ∀ x ∈ L, Q x = 0) :
    R ≤ L.dualAnnihilator ↔ ∃ (d : Axes) (v : Parameters A p n),
      L ≤ C.space d v ∧ R ≤ (C.space d v).dualAnnihilator := by
  obtain ⟨q, rfl⟩ := line_generator R hR
  obtain ⟨b, rfl⟩ := line_generator L hL
  simp only [span_singleton_le_iff_mem, mem_ann_iff, LinearMap.mem_ker]
  exact C.incidence_iff hA q b (hnull b (mem_span_singleton_self b))

/-- The same actual flag diagram, now indexed by `H=A+B-1` scalars. -/
theorem line_incidence_iff_coords (hs : A < min p n) (hd : p + n = A + B + 1) (hA : 0 < A)
    (R : Submodule ℝ (Module.Dual ℝ V)) (L : Submodule ℝ V)
    (hR : finrank ℝ R = 1) (hL : finrank ℝ L = 1) (hnull : ∀ x ∈ L, Q x = 0) :
    R ≤ L.dualAnnihilator ↔ ∃ (d : Axes) (w : Fin (A + B - 1) → ℝ),
      let S := C.space d (parameterEquiv hs hd w)
      L ≤ S ∧ R ≤ S.dualAnnihilator := by
  rw [C.line_incidence_iff hA R L hR hL hnull]
  exact exists_congr fun _ ↦ (parameterEquiv hs hd).surjective.exists

end Chart

end Erdos1083.SurplusTransport
end

noncomputable section
namespace Erdos1083.SurplusJoint

open Submodule Module

section Names

variable {V I : Type*} [AddCommGroup V] [Module ℝ V]

/-- A name consists of the entire old line's actual generator, scaled so that at least one
of the coordinates is one. This excludes zero even if the chosen line family is empty. -/
structure Name (x : V ≃ₗ[ℝ] (I → ℝ)) (S : Submodule ℝ V) where
  rep : V
  span_eq : ℝ ∙ rep = S
  normalized : ∃ i, x rep i = 1

/-- Any rank-one space has a name in any coordinate isomorphism. -/
def nameOf (x : V ≃ₗ[ℝ] (I → ℝ)) (S : Submodule ℝ V) (hS : finrank ℝ S = 1) : Name x S := by
  have : FiniteDimensional ℝ S := .of_finrank_eq_succ hS
  let p := (isPrincipal_iff S).mp ((S.finrank_le_one_iff_isPrincipal).mp hS.le)
  let v := p.choose
  have hv : S = ℝ ∙ v := p.choose_spec
  have hn : x v ≠ 0 := by
    intro he
    have hz : v = 0 := x.injective (he.trans x.map_zero.symm)
    have heq : S = ⊥ := by rw [hv, hz, span_zero_singleton]
    have hdim := congrArg (fun T : Submodule ℝ V ↦ finrank ℝ T) heq
    rw [hS, finrank_bot] at hdim
    omega
  have hi : ∃ i, x v i ≠ 0 := by by_contra! h; exact hn (funext h)
  let i := hi.choose
  let c := (x v i)⁻¹
  have hnz : x v i ≠ 0 := hi.choose_spec
  refine ⟨c • v, (span_singleton_smul_eq (inv_ne_zero hnz).isUnit v).trans hv.symm, i, ?_⟩
  simp [c,hnz]

/-- Equality of the chosen coordinate points implies equality of their original lines. -/
theorem name_injective (x : V ≃ₗ[ℝ] (I → ℝ)) {S T : Submodule ℝ V}
    (s : Name x S) (t : Name x T) (he : x s.rep = x t.rep) : S = T := by
  rw [← s.span_eq, ← t.span_eq, x.injective he]

end Names
end Erdos1083.SurplusJoint
end

noncomputable section
namespace Erdos1083.SurplusColumns
open Submodule Module MvPolynomial RationalMaps SurplusWitness SurplusSphere SurplusTransport
open scoped RealInnerProductSpace

section Basis
variable {U P N : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup N] [InnerProductSpace ℝ N]

/-- A single polynomial injection onto the normal hyperplane on each sphere chart. -/
def tangent (b : Bool) (u : U) : U →ₗ[ℝ] L U :=
  let l := (innerSL ℝ u).toLinearMap
  let s : ℝ := if b then -2 else 2
  ((WithLp.linearEquiv 2 ℝ (U × ℝ)).symm.toLinearMap).comp <|
    ((1 + ‖u‖ ^ 2) • (LinearMap.id : U →ₗ[ℝ] U) - (2 : ℝ) • l.smulRight u).prod (s • l)

@[simp] theorem tangent_fst (b : Bool) (u x : U) :
    (tangent b u x).fst = (1+‖u‖^2) • x - (2 * ⟪u,x⟫) • u := by
  change (1+‖u‖^2) • x - (2 : ℝ) • (⟪u,x⟫ • u) = _
  rw [smul_smul]

@[simp] theorem tangent_snd (b : Bool) (u x : U) :
    (tangent b u x).snd = (if b then -2 else 2 : ℝ) * ⟪u,x⟫ := rfl

theorem tangent_injective (b : Bool) (u : U) : Function.Injective (tangent b u) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hy := congrArg WithLp.snd hx
  have hz : ⟪u,x⟫ = 0 := by
    cases b <;> simpa [tangent_snd] using hy
  have hfst := congrArg WithLp.fst hx
  simp only [tangent_fst, hz, mul_zero, zero_smul, sub_zero] at hfst
  exact (smul_eq_zero.mp hfst).resolve_left (by positivity)

theorem tangent_mem (b : Bool) (u x : U) : tangent b u x ∈ (ℝ ∙ dir b u)ᗮ := by
  apply mem_orthogonal_singleton_iff_inner_right.mpr
  rw [WithLp.prod_inner_apply]
  change ⟪(dir b u).fst,(tangent b u x).fst⟫ + ⟪(dir b u).snd,(tangent b u x).snd⟫ = 0
  simp only [dir_fst, dir_snd, tangent_fst, tangent_snd, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, Real.inner_apply]
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> field_simp <;> ring

def basisMap (d : Axes) (v : Params U P N) : U →ₗ[ℝ] Ambient U P N :=
  (graphMap d v).comp (tangent d.cut v.2.2.2)

theorem basisMap_injective (d : Axes) (v : Params U P N) : Function.Injective (basisMap d v) :=
  (graphMap_injective d v).comp (tangent_injective ..)

theorem range_basisMap [FiniteDimensional ℝ U] [FiniteDimensional ℝ P] [FiniteDimensional ℝ N] (d : Axes) (v : Params U P N) :
    LinearMap.range (basisMap d v) = carrier d v := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    exact ⟨_, tangent_mem d.cut v.2.2.2 x, rfl⟩
  · rw [carrier_finrank, LinearMap.finrank_range_of_inj (basisMap_injective ..)]

variable [FiniteDimensional ℝ U] {σ : Type*}

theorem coord_tangent (b : Bool) {f g : (σ → ℝ) → U} (hf : Coord f) (hg : Coord g) :
    Coord (fun w ↦ tangent b (f w) (g w)) := by
  have h₀ := (Coord.smul ((Regular.const 1).add hf.norm_sq) hg).sub
    (Coord.smul ((Regular.const 2).mul (hf.inner hg)) hf)
  have h₁ := (((Regular.const (if b then -2 else 2 : ℝ)).mul (hf.inner hg))).coord
  exact (((h₀.prod h₁).map (WithLp.linearEquiv 2 ℝ (U × ℝ)).symm.toLinearMap)).congr
    fun x ↦ WithLp.ofLp_injective 2 (Prod.ext (tangent_fst b (f x) (g x)).symm (tangent_snd b (f x) (g x)).symm)

theorem coord_basisMap [FiniteDimensional ℝ P] [FiniteDimensional ℝ N]
    (d : Axes) {v : (σ → ℝ) → Params U P N} (hv : Coord v) (x : U) :
    Coord (fun w ↦ basisMap d (v w) x) := coord_graph d hv (coord_tangent d.cut hv.snd.snd.snd (Coord.const x))

end Basis
end Erdos1083.SurplusColumns

namespace Erdos1083.SurplusColumns
open Submodule Module MvPolynomial RationalMaps SurplusWitness SurplusTransport
open scoped Matrix

abbrev Slots (A B : ℕ) := Fin (A+B+1)
abbrev Ticks (A B : ℕ) := Fin (A+B-1)
abbrev Cols (A B : ℕ) := Matrix (Slots A B) (Fin A) (MvPolynomial (Ticks A B) ℝ)

variable {A B p n : ℕ}

/-- Neither basis depends on the original quadratic space or any occurrence. -/
def worldBasis (hs : A < min p n) (hd : p+n = A+B+1) : Basis (Slots A B) ℝ (World A p n) :=
  finBasisOfFinrankEq ℝ _ ((world_finrank hs).trans hd)

def sourceBasis (A : ℕ) : Basis (Fin A) ℝ (Euc A) := finBasisOfFinrankEq ℝ _ finrank_euclideanSpace_fin

/-- Common polynomial scaling of full bases: matrix shape is `n` by `A` at EVERY parameter. -/
structure Table (hs : A < min p n) (hd : p+n = A+B+1) where
  D : ℕ
  den : MvPolynomial (Ticks A B) ℝ
  M : Axes → Cols A B
  degree : ∀ d i j, ((M d) i j).totalDegree ≤ D
  nz : ∀ w, eval w den ≠ 0
  eq_entry : ∀ d w i j, eval w ((M d) i j) = eval w den *
    (worldBasis hs hd).repr (basisMap d (parameterEquiv hs hd w) (sourceBasis A j)) i

private theorem table_exists (hs : A < min p n) (hd : p+n = A+B+1) : Nonempty (Table hs hd) := by
  let s (k : Axes × Slots A B × Fin A) (w : Ticks A B → ℝ) :=
    (worldBasis hs hd).coord k.2.1 (basisMap k.1 (parameterEquiv hs hd w) (sourceBasis A k.2.2))
  have h (k : Axes × Slots A B × Fin A) : Regular (s k) :=
    coord_basisMap k.1 (Coord.linear (parameterEquiv hs hd).toLinearMap) (sourceBasis A k.2.2) ((worldBasis hs hd).coord k.2.1)
  obtain ⟨D,den,num,hn,hv,hD⟩ := exists_common_numerators s h
  exact ⟨⟨D,den,fun d ↦ Matrix.of fun i j ↦ num (d,i,j),fun d i j ↦ hD (d,i,j),hn,
    fun d w i j ↦ (hv (d,i,j) w).symm⟩⟩

def table (hs : A < min p n) (hd : p+n = A+B+1) : Table hs hd := (table_exists hs hd).some

/-- The number of polynomials and the degree bound precede the realization and its two signature counts. -/
def degreeBudget (A B : ℕ) : ℕ := Finset.univ.sup fun k : Fin (A+B+2) × Fin (A+B+2) ↦
  if h : A < min k.1.val k.2.val ∧ k.1.val+k.2.val=A+B+1 then (table h.1 h.2).D else 0

theorem degree_bound (hs : A < min p n) (hd : p+n = A+B+1) (d : Axes) (i : Slots A B) (j : Fin A) :
    (((table hs hd).M d) i j).totalDegree ≤ degreeBudget A B := by
  classical
  apply ((table hs hd).degree d i j).trans
  let k : Fin (A+B+2) × Fin (A+B+2) := (⟨p, by omega⟩,⟨n, by omega⟩)
  unfold degreeBudget
  convert (Finset.le_sup (f := fun k : Fin (A+B+2) × Fin (A+B+2) ↦
    if h : A < min k.1.val k.2.val ∧ k.1.val+k.2.val=A+B+1 then (table h.1 h.2).D else 0)
    (Finset.mem_univ k)) using 1
  simp [k, hs, hd]

namespace Table
variable {hs : A < min p n} {hd : p+n = A+B+1} (T : Table hs hd)

/-- The ordinary rectangular matrix used by the real-rank and witness-cut screens. -/
def atPoint (d : Axes) (w : Ticks A B → ℝ) : Matrix (Slots A B) (Fin A) ℝ :=
  (T.M d).map (eval w)

private def synthesis (d : Axes) (w : Ticks A B → ℝ) : (Fin A → ℝ) →ₗ[ℝ] Slots A B → ℝ :=
  (((worldBasis hs hd).equivFun.toLinearMap.comp (basisMap d (parameterEquiv hs hd w))).comp
    (sourceBasis A).equivFun.symm.toLinearMap)

private theorem matrix_at (d : Axes) (w : Ticks A B → ℝ) :
    T.atPoint d w = eval w T.den • LinearMap.toMatrix (sourceBasis A) (worldBasis hs hd)
      (basisMap d (parameterEquiv hs hd w)) := by
  ext i j
  simpa only [atPoint, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, LinearMap.toMatrix_apply] using T.eq_entry d w i j

theorem mulVecLin_eq (d : Axes) (w : Ticks A B → ℝ) :
    (T.atPoint d w).mulVecLin = eval w T.den • synthesis (hs:=hs) (hd:=hd) d w := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (sourceBasis A).equivFun.surjective z
  change (T.atPoint d w) *ᵥ _ = _
  rw [T.matrix_at, Matrix.smul_mulVec]
  apply congrArg (eval w T.den • ·)
  rw [synthesis, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact LinearMap.toMatrix_mulVec_repr ..

/-- The column span is the *exact* old carrier in the fixed world coordinates. -/
theorem span_columns (d : Axes) (w : Ticks A B → ℝ) :
    span ℝ (Set.range (T.atPoint d w).col) = (carrier d (parameterEquiv hs hd w)).map (worldBasis hs hd).equivFun.toLinearMap := by
  rw [← Matrix.range_mulVecLin, T.mulVecLin_eq, LinearMap.range_smul _ _ (T.nz w), synthesis,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (sourceBasis A).equivFun.symm.surjective),
    LinearMap.range_comp, range_basisMap]

/-- Exactly `A` independent generators for every parameter, without stratifying by minors. -/
theorem independent (d : Axes) (w : Ticks A B → ℝ) : LinearIndependent ℝ (T.atPoint d w).col := by
  let κ := ((worldBasis hs hd).equivFun.toLinearMap.comp (basisMap d (parameterEquiv hs hd w)))
  have hk : Function.Injective κ := (worldBasis hs hd).equivFun.injective.comp (basisMap_injective ..)
  have h₀ := (sourceBasis A).linearIndependent.map' κ (LinearMap.ker_eq_bot.mpr hk)
  let D := Units.mk0 _ (T.nz w)
  have h₁ := h₀.units_smul fun _ ↦ D
  convert! h₁ using 1
  funext j i
  exact T.eq_entry d w i j

end Table
end Erdos1083.SurplusColumns

namespace Erdos1083.SurplusColumns
open Module Submodule MvPolynomial SurplusWitness SurplusTransport
open scoped Matrix

variable {A B p n : ℕ} {hs : A < min p n} {hd : p+n = A+B+1}
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}

/-- Exact independent-column tests, with the same order of factors as MatrixQE5. -/
def RedAt (M : Cols A B) (q : Slots A B → ℝ) (w : Ticks A B → ℝ) : Prop :=
  ∀ j, ∑ i, q i * eval w (M i j) = 0

def BlueAt (M : Cols A B) (b : Slots A B → ℝ) (w : Ticks A B → ℝ) : Prop :=
  ∃ c : Fin A → ℝ, ∀ i, b i = ∑ j, eval w (M i j) * c j

/-- Coordinates in the prescribed `a+b+1` slots, with genuinely dual readout. -/
def blueE (hs : A < min p n) (hd : p+n = A+B+1) (C : Chart Q A p n) : V ≃ₗ[ℝ] (Slots A B → ℝ) :=
  C.equiv.trans (worldBasis hs hd).equivFun

def redE (hs : A < min p n) (hd : p+n = A+B+1) (C : Chart Q A p n) : Dual ℝ V ≃ₗ[ℝ] (Slots A B → ℝ) :=
  C.equiv.symm.dualMap.trans ((worldBasis hs hd).constr ℝ).symm

theorem dot_coords (hs : A < min p n) (hd : p+n = A+B+1) (C : Chart Q A p n) (q : Dual ℝ V) (b : V) :
    dotProduct (redE hs hd C q) (blueE hs hd C b) = q b := by
  let e := worldBasis hs hd
  let f := q.comp C.equiv.symm.toLinearMap
  have hr (i : Slots A B) : redE hs hd C q i = f (e i) := Basis.constr_symm_apply ..
  have hv (i : Slots A B) : blueE hs hd C b i = e.repr (C.equiv b) i := rfl
  change ∑ i, redE hs hd C q i * blueE hs hd C b i = _
  simp only [hr, hv, mul_comm (f _) _]
  calc
    _ = f (C.equiv b) := by simpa only [map_sum, map_smul, smul_eq_mul] using congrArg f (e.sum_repr (C.equiv b))
    _ = q b := congrArg q (C.equiv.symm_apply_apply b)

namespace Table
variable (T : Table hs hd) (C : Chart Q A p n)

theorem mem_col_span (d : Axes) (w : Ticks A B → ℝ) (b : V) :
    blueE hs hd C b ∈ span ℝ (Set.range (T.atPoint d w).col) ↔ b ∈ C.space d (parameterEquiv hs hd w) := by
  rw [T.span_columns]
  rw [C.mem_space_iff]
  exact ⟨fun ⟨s,hm,he⟩ ↦ (worldBasis hs hd).equivFun.injective he ▸ hm,
    fun hb ↦ ⟨_, hb, rfl⟩⟩

theorem blueAt_iff (d : Axes) (w : Ticks A B → ℝ) (b : V) :
    BlueAt (T.M d) (blueE hs hd C b) w ↔ b ∈ C.space d (parameterEquiv hs hd w) := by
  rw [← T.mem_col_span, ← Matrix.range_mulVecLin]
  exact ⟨fun ⟨v,hv⟩ ↦ ⟨v,(funext hv).symm⟩, fun ⟨v,hv⟩ ↦ ⟨v,congrFun hv.symm⟩⟩

theorem redAt_iff (d : Axes) (w : Ticks A B → ℝ) (q : Dual ℝ V) :
    RedAt (T.M d) (redE hs hd C q) w ↔ C.space d (parameterEquiv hs hd w) ≤ q.ker := by
  let cols := (T.atPoint d w).col
  let g := q.comp (blueE hs hd C).symm.toLinearMap
  have hg (z : Slots A B → ℝ) : dotProduct (redE hs hd C q) z = g z := by
    change _ = q ((blueE hs hd C).symm z)
    simpa only [LinearEquiv.apply_symm_apply] using dot_coords hs hd C q ((blueE hs hd C).symm z)
  have hg₁ (b : V) : g (blueE hs hd C b) = q b := congrArg q ((blueE hs hd C).symm_apply_apply b)
  have hr : RedAt (T.M d) (redE hs hd C q) w ↔ ∀ j, g (cols j) = 0 := by
    apply forall_congr'; intro j
    change (dotProduct (redE hs hd C q) (cols j) = 0) ↔ _
    rw [hg]
  rw [hr]
  constructor
  · intro h b hb
    have hz : span ℝ (Set.range cols) ≤ g.ker := span_le.mpr (by rintro _ ⟨j,rfl⟩; exact h j)
    exact (hg₁ b).symm.trans (hz ((T.mem_col_span C d w b).2 hb))
  · intro h j
    let b := (blueE hs hd C).symm (cols j)
    have he : blueE hs hd C b = cols j := (blueE hs hd C).apply_symm_apply _
    have hb : b ∈ C.space d (parameterEquiv hs hd w) := (T.mem_col_span C d w b).1
      (he ▸ (subset_span (Set.mem_range_self j)))
    exact h hb

/-- The actual original submodule on each shore is presented by one normalized name.
The same finite axis and parameter work on both sides; both tests are iff's. -/
theorem flags (ha : 0 < A) {R : Submodule ℝ (Dual ℝ V)} {S : Submodule ℝ V}
    (hR : finrank ℝ R = 1) (hS : finrank ℝ S = 1) (hn : ∀ b∈S, Q b = 0)
    (q : SurplusJoint.Name (redE hs hd C) R) (z : SurplusJoint.Name (blueE hs hd C) S) :
    R ≤ S.dualAnnihilator ↔ ∃ d w, RedAt (T.M d) (redE hs hd C q.rep) w ∧
      BlueAt (T.M d) (blueE hs hd C z.rep) w := by
  rw [C.line_incidence_iff_coords hs hd ha R S hR hS hn]
  refine exists_congr fun d ↦ exists_congr fun w ↦ ?_
  let J := C.space d (parameterEquiv hs hd w)
  have hz : S ≤ J ↔ z.rep ∈ J := by conv_lhs => rw [← z.span_eq, span_singleton_le_iff_mem]
  have hq : R ≤ J.dualAnnihilator ↔ J ≤ q.rep.ker := by
    conv_lhs => rw [← q.span_eq, span_singleton_le_iff_mem, mem_dualAnnihilator]
    exact ⟨fun h x hx ↦ h x hx, fun h x hx ↦ h hx⟩
  rw [T.blueAt_iff, T.redAt_iff]
  exact (hz.and hq).trans and_comm

end Table
end Erdos1083.SurplusColumns
end

noncomputable section
namespace Erdos1083.SurplusInput
open PolarForest32 PolarClaims5 SurplusColumns SurplusTransport SurplusWitness
open QuadraticMap Submodule
open Module (finrank)

abbrev Input (a b : ℕ) := TermInput RealCanon .witt a b 0 0
abbrev Fam (a b : ℕ) : Family a b := termFamily RealCanon .witt a b 0 0
abbrev Edge {a b : ℕ} (i : Input a b) := (Fam a b).Pair i
abbrev eligible {a b : ℕ} (i : Input a b) := (Fam a b).flags i
abbrev Label (a b : ℕ) := Slots a b → ℝ
abbrev Site (a b : ℕ) := Ticks a b → ℝ

variable {a b : ℕ}

theorem red_rank (i : Input a b) {U} (hu : U ∈ i.X) : finrank ℝ U = 1 :=
  i.hX.mem_carrier _ hu

/-- The nonflat disjunct of `RealCanon` would give a rank-three restriction
in vector dimension two. Thus this holds for *every* original blue label. -/
theorem blue_line (i : Input a b) {S} (hs : S ∈ i.Y) :
    finrank ℝ S = 1 ∧ ∀ v ∈ S, i.A.Q v = 0 := by
  let B : LinearMap.BilinForm ℝ i.A.V := associated i.A.Q
  have h : QuadricCore.Carrier B 0 S := i.hY.mem_carrier S hs
  rcases h with ⟨hn,hd⟩ | ⟨⟨g⟩,hd⟩
  · exact ⟨hd, fun v hv ↦ (associated_eq_self_apply ℝ i.A.Q v).symm.trans (hn v hv v hv)⟩
  · have hb : B.IsSymm := ⟨associated_isSymm ℝ i.A.Q⟩
    have := (g.finrank_range_ge (QuadricCore.restrict_symm B hb S)).trans (B.restrict S).finrank_range_le
    omega

theorem surplus_of_nonempty (i : Input a b) (hr : i.A.Q.radical = ⊥) (hx : i.X.Nonempty) :
    a < min (sigPos i.A.Q) (sigNeg i.A.Q) := by
  obtain h | h := i.hadm.2
  · exact h
  · obtain ⟨U,hu⟩ := hx
    exact False.elim (h U hu (by simp [hr]))

theorem signature_sum (i : Input a b) (hr : i.A.Q.radical = ⊥) :
    sigPos i.A.Q + sigNeg i.A.Q = a+b+1 := by
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := i.A.Q)
  have h0 : finrank ℝ i.A.Q.radical = 0 := Submodule.finrank_eq_zero.mpr hr
  rw [h0, add_zero] at h
  exact h.trans i.hdim

theorem flags_empty (i : Input a b) (h : i.X = ∅ ∨ i.Y = ∅) : eligible i = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro z hz
  obtain ⟨hx,hy,_⟩ := mem_flags.mp hz
  rcases h with he | he <;> simp_all

/-- Total generator function: on a rank-one submodule this is exactly `nameOf`,
else zero. No re-choice of a representative when the same label occurs elsewhere. -/
private def rep {V I : Type*} [AddCommGroup V] [Module ℝ V] (e : V ≃ₗ[ℝ] (I → ℝ))
    (U : Submodule ℝ V) : V := if h : finrank ℝ U = 1 then (SurplusJoint.nameOf e U h).rep else 0

private theorem rep_eq {V I : Type*} [AddCommGroup V] [Module ℝ V] (e : V ≃ₗ[ℝ] (I → ℝ))
    (U : Submodule ℝ V) (h : finrank ℝ U = 1) : rep e U = (SurplusJoint.nameOf e U h).rep := dif_pos h

/-- Genuinely dual linear coordinate systems for the original two spaces. -/
structure Readout (i : Input a b) where
  red : Dual i.A.V ≃ₗ[ℝ] Label a b
  blue : i.A.V ≃ₗ[ℝ] Label a b
  paired : ∀ q v, dotProduct (red q) (blue v) = q v

namespace Readout
variable {i : Input a b} (r : Readout i)

def redRep (U : Space (Dual i.A.V)) := rep r.red U
def blueRep (S : Space i.A.V) := rep r.blue S

def x (U : Space (Dual i.A.V)) : Label a b := r.red (r.redRep U)
def y (S : Space i.A.V) : Label a b := r.blue (r.blueRep S)

theorem red_span {U} (hu : U ∈ i.X) : ℝ ∙ r.redRep U = U := by
  rw [redRep, rep_eq _ _ (red_rank i hu)]
  exact (SurplusJoint.nameOf ..).span_eq

theorem blue_span {S} (hs : S ∈ i.Y) : ℝ ∙ r.blueRep S = S := by
  rw [blueRep, rep_eq _ _ (blue_line i hs).1]
  exact (SurplusJoint.nameOf ..).span_eq

theorem x_norm (U) (hu : U ∈ i.X) : (1 : ℝ) ∈ Set.range (r.x U) := by
  rw [x, redRep, rep_eq _ _ (red_rank i hu)]
  exact (SurplusJoint.nameOf ..).normalized

theorem y_norm (S) (hs : S ∈ i.Y) : (1 : ℝ) ∈ Set.range (r.y S) := by
  rw [y, blueRep, rep_eq _ _ (blue_line i hs).1]
  exact (SurplusJoint.nameOf ..).normalized

theorem x_inj : Set.InjOn r.x (i.X : Set _) := by
  intro U hu U' hu' he
  exact (r.red_span hu).symm.trans ((congrArg (fun v ↦ ℝ ∙ v) (r.red.injective he)).trans (r.red_span hu'))

theorem y_inj : Set.InjOn r.y (i.Y : Set _) := by
  intro S hs S' hs' he
  exact (r.blue_span hs).symm.trans ((congrArg (fun v ↦ ℝ ∙ v) (r.blue.injective he)).trans (r.blue_span hs'))

/-- The native quadratic form is the original form in these precise primal coordinates. -/
def nativeQ : QuadraticForm ℝ (Label a b) := i.A.Q.comp r.blue.symm.toLinearMap

@[simp] theorem nativeQ_apply (v : i.A.V) : r.nativeQ (r.blue v) = i.A.Q v :=
  congrArg i.A.Q (r.blue.symm_apply_apply v)

theorem y_null (S) (hs : S ∈ i.Y) : r.nativeQ (r.y S) = 0 := by
  rw [y, nativeQ_apply]
  exact (blue_line i hs).2 _ ((r.blue_span hs).le (mem_span_singleton_self _))

theorem nativeQ_ne (hr : i.A.Q.radical = ⊥) : r.nativeQ ≠ 0 := by
  intro h
  have hz (v : i.A.V) : i.A.Q v = 0 := by rw [← r.nativeQ_apply, h]; rfl
  have ht : i.A.Q.radical = ⊤ := eq_top_iff'.mpr fun v ↦ mem_radical_iff'.mpr ⟨hz v, fun z ↦ (hz _).trans (hz z).symm⟩
  have hd := congrArg (fun U : Space i.A.V ↦ finrank ℝ U) (ht.symm.trans hr)
  simp [i.hdim] at hd

theorem exact_iff (U) (hu : U ∈ i.X) (S) (hs : S ∈ i.Y) :
    dotProduct (r.x U) (r.y S) = 0 ↔ (U,S) ∈ eligible i := by
  change dotProduct (r.red _) (r.blue _) = 0 ↔ _
  rw [r.paired, mem_flags]
  simp only [hu, hs, true_and]
  unfold Annihilates
  conv_rhs => rw [← r.red_span hu, ← r.blue_span hs, span_singleton_le_iff_mem]
  change _ ↔ r.redRep U ∈ ((ℝ ∙ r.blueRep S).dualAnnihilator : Set (Dual i.A.V))
  simp

end Readout

/-- Matrices on a fixed menu. Names are inherited from one readout for the whole
menu. `joint` quantifies one axis and one site simultaneously for both tests. -/
structure Root (D : ℕ) (i : Input a b) extends Readout i where
  M : Axes → Cols a b
  degree : ∀ d t j, (M d t j).totalDegree ≤ D
  independent : ∀ d (w : Site a b), LinearIndependent ℝ (fun j t ↦ MvPolynomial.eval w (M d t j))
  joint : ∀ U ∈ i.X, ∀ S ∈ i.Y, (U,S) ∈ eligible i ↔ ∃ d w,
    RedAt (M d) (toReadout.x U) w ∧ BlueAt (M d) (toReadout.y S) w

/-- Surplus construction: the signature counts here are the counts of `i.A.Q`,
not an arbitrary larger model. -/
def chart (i : Input a b) (hr : i.A.Q.radical = ⊥) (hs : a < min (sigPos i.A.Q) (sigNeg i.A.Q)) :=
  ofSignature (A := a) i.A.Q rfl rfl hr hs

def chartReadout (i : Input a b) (hr : i.A.Q.radical = ⊥) (hs : a < min (sigPos i.A.Q) (sigNeg i.A.Q)) :
    Readout i :=
  ⟨redE hs (signature_sum i hr) (chart i hr hs), blueE hs (signature_sum i hr) (chart i hr hs),
    dot_coords hs (signature_sum i hr) (chart i hr hs)⟩

def surplusRoot (ha : 0 < a) (i : Input a b) (hr : i.A.Q.radical = ⊥)
    (hs : a < min (sigPos i.A.Q) (sigNeg i.A.Q)) : Root (degreeBudget a b) i where
  toReadout := chartReadout i hr hs
  M := (table hs (signature_sum i hr)).M
  degree := degree_bound hs (signature_sum i hr)
  independent := (table hs (signature_sum i hr)).independent
  joint U hu S hS := by
    have hU := red_rank i hu
    obtain ⟨hrS,hnS⟩ := blue_line i hS
    rw [mem_flags]
    simp only [hu, hS, true_and, Readout.x, Readout.y, Readout.redRep, Readout.blueRep,
      rep_eq _ _ hU, rep_eq _ _ hrS]
    exact (table hs (signature_sum i hr)).flags (chart i hr hs) ha hU hrS hnS
      (SurplusJoint.nameOf _ _ hU) (SurplusJoint.nameOf _ _ hrS)

/-- Ranks in the original realization for exactly the parameters of `surplusRoot`. -/
theorem space_ranks (i : Input a b) (hr : i.A.Q.radical = ⊥) (hs : a < min (sigPos i.A.Q) (sigNeg i.A.Q))
    (d : Axes) (w : Site a b) :
    let J := (chart i hr hs).space d (parameterEquiv hs (signature_sum i hr) w)
    finrank ℝ J = a ∧ finrank ℝ J.dualAnnihilator = b+1 ∧ ∀ v ∈ J, i.A.Q v = 0 :=
  ⟨(chart i hr hs).space_finrank .., (chart i hr hs).dual_fiber_finrank_eq i.hdim ..,
    fun _ hv ↦ (chart i hr hs).space_null d _ hv⟩

/-- Padding has genuine dual basis coordinates, even when only one shore is empty. -/
private def basisReadout (i : Input a b) : Readout i := by
  let e := Module.finBasisOfFinrankEq ℝ i.A.V i.hdim
  refine ⟨(e.constr ℝ).symm, e.equivFun, fun q v ↦ ?_⟩
  change ∑ t, (e.constr ℝ).symm q t * e.equivFun v t = _
  simp only [Module.Basis.constr_symm_apply, Module.Basis.equivFun_apply, mul_comm (q _)]
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg q (e.sum_repr v)

private def padding (a b : ℕ) : Cols a b := Matrix.of fun t j ↦
  MvPolynomial.C (Pi.single (M := fun _ : Slots a b ↦ ℝ) (Fin.castLE (by omega : a ≤ a+b+1) j) (1:ℝ) t)

private def emptyRoot (i : Input a b) (he : i.X = ∅ ∨ i.Y = ∅) : Root (degreeBudget a b) i where
  toReadout := basisReadout i
  M := fun _ ↦ padding a b
  degree _ _ _ := by simp [padding]
  independent _ w := by
    simp only [padding, Matrix.of_apply, MvPolynomial.eval_C]
    have hab : a ≤ a+b+1 := by omega
    have h := (Pi.linearIndependent_single_one (Slots a b) ℝ).comp (Fin.castLE hab) (Fin.castLE_injective hab)
    convert! h using 1
  joint U hu S hv := by
    rcases he with h | h
    · rw [h] at hu; exact (Finset.notMem_empty U hu).elim
    · rw [h] at hv; exact (Finset.notMem_empty S hv).elim

/-- A fixed matrix budget and fixed menu for *every* zero-radical parent. At the
boundary the absence of surplus forces `X=∅`; no surplus signature is invented. -/
def root (ha : 2 ≤ a) (i : Input a b) (hr : i.A.Q.radical = ⊥) : Root (degreeBudget a b) i :=
  if hs : a < min (sigPos i.A.Q) (sigNeg i.A.Q) then surplusRoot (by omega) i hr hs
  else emptyRoot i (Or.inl (Finset.not_nonempty_iff_eq_empty.mp (fun hx ↦ hs (surplus_of_nonempty i hr hx))))

theorem root_eq_surplus (ha : 2 ≤ a) (i : Input a b) (hr : i.A.Q.radical = ⊥)
    (hs : a < min (sigPos i.A.Q) (sigNeg i.A.Q)) :
    root ha i hr = surplusRoot (by omega) i hr hs := dif_pos hs

theorem root_M_of_nonempty (ha : 2 ≤ a) (i : Input a b) (hr : i.A.Q.radical = ⊥) (hx : i.X.Nonempty) :
    (root ha i hr).M = (table (surplus_of_nonempty i hr hx) (signature_sum i hr)).M := by
  rw [root_eq_surplus ha i hr (surplus_of_nonempty i hr hx)]; rfl

/-- The dichotomy on the *original* families, without requiring either to have a label. -/
theorem empty_or_table (ha : 2 ≤ a) (i : Input a b) (hr : i.A.Q.radical = ⊥) :
    ((i.X = ∅ ∨ i.Y = ∅) ∧ eligible i = ∅) ∨
      ∃ hs : a < min (sigPos i.A.Q) (sigNeg i.A.Q),
        (root ha i hr).M = (table hs (signature_sum i hr)).M := by
  by_cases h : i.X = ∅ ∨ i.Y = ∅
  · exact Or.inl ⟨h, flags_empty i h⟩
  · have hx := Finset.nonempty_iff_ne_empty.mpr (fun he ↦ h (Or.inl he))
    exact Or.inr ⟨surplus_of_nonempty i hr hx, root_M_of_nonempty ha i hr hx⟩

theorem axes_card : Fintype.card Axes = 32 := by decide

def axisIndex : Axes ≃ Fin 32 := Fintype.equivFinOfCardEq axes_card

namespace Root
variable {D : ℕ} {i : Input a b} (r : Root D i)

theorem rank (d : Axes) (w : Site a b) : ((r.M d).map (MvPolynomial.eval w)).rank = a := by
  rw [Matrix.rank_eq_finrank_span_cols]
  exact (finrank_span_eq_card (r.independent d w)).trans (Fintype.card_fin _)

private theorem exists_pick {z : Edge i} (hz : z ∈ eligible i) : ∃ s : Axes × Site a b,
    RedAt (r.M s.1) (r.x z.1) s.2 ∧ BlueAt (r.M s.1) (r.y z.2) s.2 := by
  obtain ⟨hu, hv, _⟩ := mem_flags.mp hz
  obtain ⟨d, w, hp⟩ := (r.joint z.1 hu z.2 hv).mp hz
  exact ⟨(d,w), hp⟩

open Classical in
/-- The selection is made on all parent edges, *before* a submask is specified.
Off the original flags its value is arbitrary. -/
def pick (z : Edge i) : Axes × Site a b :=
  if hz : z ∈ eligible i then (r.exists_pick hz).choose else (⟨false,false,false,false,false⟩, 0)

theorem pick_spec {z : Edge i} (hz : z ∈ eligible i) :
    RedAt (r.M (r.pick z).1) (r.x z.1) (r.pick z).2 ∧ BlueAt (r.M (r.pick z).1) (r.y z.2) (r.pick z).2 := by
  simpa only [pick, dif_pos hz] using (r.exists_pick hz).choose_spec

/-- The chart at index `k` is literally the corresponding member of the parent table. -/
def mask (E : Finset (Edge i)) (k : Fin 32) : Finset (Edge i) :=
  E.filter fun z ↦ axisIndex (r.pick z).1 = k

theorem mask_sub (E : Finset (Edge i)) (k : Fin 32) : r.mask E k ⊆ E := Finset.filter_subset ..

theorem mask_spec {E : Finset (Edge i)} (hE : E ⊆ eligible i) {k : Fin 32} {z : Edge i}
    (hz : z ∈ r.mask E k) :
    RedAt (r.M (axisIndex.symm k)) (r.x z.1) (r.pick z).2 ∧
      BlueAt (r.M (axisIndex.symm k)) (r.y z.2) (r.pick z).2 := by
  obtain ⟨hz',hk⟩ := Finset.mem_filter.mp hz
  rw [← hk, axisIndex.symm_apply_apply]
  exact r.pick_spec (hE hz')

open Classical in
/-- Exact disjoint cover, not a cover of an enlarged graph or of freshly chosen witnesses. -/
theorem mask_cover (E : Finset (Edge i)) : Finset.univ.biUnion (r.mask E) = E :=
  Finset.biUnion_filter_eq_of_maps_to fun _ _ ↦ Finset.mem_univ _

theorem mask_disjoint (E : Finset (Edge i)) {k k' : Fin 32} (h : k ≠ k') :
    Disjoint (r.mask E k) (r.mask E k') :=
  Finset.disjoint_left.mpr fun _ hz hz' ↦ h ((Finset.mem_filter.mp hz).2.symm.trans (Finset.mem_filter.mp hz').2)

end Root

/-- Uniform budget before the original parent, including empty/boundary parents. -/
theorem uniform (a b : ℕ) (ha : 2 ≤ a) : ∃ D : ℕ, D = degreeBudget a b ∧
    ∀ (i : Input a b), i.A.Q.radical = ⊥ → Nonempty (Root D i) :=
  ⟨degreeBudget a b, rfl, fun i hr ↦ ⟨root ha i hr⟩⟩

end Erdos1083.SurplusInput
end
