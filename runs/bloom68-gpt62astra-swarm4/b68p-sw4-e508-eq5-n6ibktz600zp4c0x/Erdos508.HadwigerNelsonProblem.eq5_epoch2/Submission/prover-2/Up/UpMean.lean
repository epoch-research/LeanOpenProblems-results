import Mathlib

/-!
# Invariant upper means of plane color coincidences

The means here act on **all** bounded real functions. No topology or σ-algebra
on the domain of a mean is used. In particular, the coloring need not be
measurable. The main theorem is `UpMean.exists_upMean`.
-/

namespace UpMean

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The real vector space of bounded functions, with no regularity requirement. -/
def boundedSpace (X : Type*) : Submodule ℝ (X → ℝ) where
  carrier := {f | ∃ C : ℝ, ∀ x, |f x| ≤ C}
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' := by
    rintro f h ⟨A, hA⟩ ⟨B, hB⟩
    exact ⟨A + B, fun x ↦ (abs_add_le _ _).trans (add_le_add (hA x) (hB x))⟩
  smul_mem' := by
    rintro a f ⟨A, hA⟩
    refine ⟨|a| * A, fun x ↦ ?_⟩
    change |a * f x| ≤ _
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA x) (abs_nonneg _)

abbrev B (X : Type*) := ↥(boundedSpace X)

variable {X Y I : Type*}

def bconst (r : ℝ) : B X := ⟨fun _ ↦ r, |r|, fun _ ↦ le_rfl⟩

/-- Pullback of bounded functions along an arbitrary map. -/
def pull (q : X → Y) : B Y →ₗ[ℝ] B X where
  toFun f := ⟨fun x ↦ f.1 (q x), by obtain ⟨C, h⟩ := f.2; exact ⟨C, fun x ↦ h (q x)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A normalized monotone real-linear functional on bounded functions. -/
structure Mean (X : Type*) where
  L : B X →ₗ[ℝ] ℝ
  onConst : ∀ r : ℝ, L (bconst r) = r
  mono : ∀ {f h : B X}, (∀ x, f.1 x ≤ h.1 x) → L f ≤ L h

namespace Mean

protected def dirac (x : X) : Mean X where
  L := (LinearMap.proj x).comp (boundedSpace X).subtype
  onConst _ := rfl
  mono h := h x

protected def map (M : Mean X) (q : X → Y) : Mean Y where
  L := M.L.comp (pull q)
  onConst := M.onConst
  mono h := M.mono fun x ↦ h (q x)

lemma abs_bound (M : Mean X) (f : B X) {C : ℝ} (h : ∀ x, |f.1 x| ≤ C) : |M.L f| ≤ C := by
  apply abs_le.mpr
  constructor
  · rw [← M.onConst (-C)]; exact M.mono fun x ↦ (abs_le.mp (h x)).1
  · rw [← M.onConst C]; exact M.mono fun x ↦ (abs_le.mp (h x)).2

/-- Evaluate an indexed family of means on one common function. -/
def readings (Ms : I → Mean X) : B X →ₗ[ℝ] B I where
  toFun f := ⟨fun i ↦ (Ms i).L f, by
    obtain ⟨C, h⟩ := f.2
    exact ⟨C, fun i ↦ (Ms i).abs_bound f h⟩⟩
  map_add' f h := Subtype.ext (funext fun i ↦ (Ms i).L.map_add f h)
  map_smul' a f := Subtype.ext (funext fun i ↦ (Ms i).L.map_smul a f)

/-- Take a mean of means, including when the indexing set is infinite. -/
def mix (P : Mean I) (Ms : I → Mean X) : Mean X where
  L := P.L.comp (readings Ms)
  onConst r := by
    change P.L (readings Ms (bconst r)) = r
    exact (congrArg P.L (show readings Ms (bconst r) = bconst r from
      Subtype.ext (funext fun i ↦ (Ms i).onConst r))).trans (P.onConst r)
  mono h := P.mono fun i ↦ (Ms i).mono h

private theorem ultra_conv (U : Ultrafilter X) (f : B X) :
    Tendsto f.1 (U : Filter X) (𝓝 ((U : Filter X).limUnder f.1)) := by
  obtain ⟨C, hC⟩ := f.2
  have hmem : ∀ᶠ x in (U : Filter X), f.1 x ∈ Set.Icc (-C) C :=
    Eventually.of_forall fun x ↦ abs_le.mp (hC x)
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map f.1) (mem_map.2 hmem)
  exact tendsto_nhds_limUnder ⟨a, ha⟩

/-- Ultralimit, as a mean on all bounded real functions. -/
private def ultra (U : Ultrafilter X) : Mean X where
  L := {
    toFun := fun f ↦ (U : Filter X).limUnder f.1
    map_add' := fun f g ↦ ((ultra_conv U f).add (ultra_conv U g)).limUnder_eq
    map_smul' := fun r f ↦ (tendsto_const_nhds.mul (ultra_conv U f) (a := r)).limUnder_eq }
  onConst _ := tendsto_const_nhds.limUnder_eq
  mono h := le_of_tendsto_of_tendsto' (ultra_conv U _) (ultra_conv U _) h

/-- A uniform mean on the initial segment `{0, …, n}`. -/
private def window (n : ℕ) : Mean ℕ where
  L := {
    toFun := fun f ↦ (Finset.range (n+1)).expect f.1
    map_add' := fun f g ↦ Finset.expect_add_distrib _ f.1 g.1
    map_smul' := fun a f ↦ by
      change (Finset.range (n+1)).expect (fun k ↦ a * f.1 k) = a * _
      rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← Finset.mul_sum, mul_div_assoc] }
  onConst r := Finset.expect_const (Finset.nonempty_range_iff.mpr (by omega)) r
  mono h := Finset.expect_le_expect fun k _ ↦ h k

private def cesaro : Mean ℕ := (ultra (Ultrafilter.of atTop)).mix window

/-- Shifting a finite interval changes just its two endpoints. -/
private theorem cesaro_succ (f : B ℕ) : cesaro.L (pull Nat.succ f) = cesaro.L f := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have conv (h : B ℕ) : Tendsto (fun n ↦ (window n).L h) (U : Filter ℕ) (𝓝 (cesaro.L h)) :=
    ultra_conv U (readings window h)
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ((conv (pull Nat.succ f)).sub (conv f))
  apply Tendsto.mono_left _ (Ultrafilter.of_le atTop)
  have heq (n : ℕ) : (window n).L (pull Nat.succ f) - (window n).L f =
      (f.1 (n+1) - f.1 0) / ((n+1 : ℕ) : ℝ) := by
    change (Finset.range (n+1)).expect (fun k ↦ f.1 (k+1)) - (Finset.range (n+1)).expect f.1 = _
    simp only [Finset.expect_eq_sum_div_card, Finset.card_range, ← sub_div,
      ← Finset.sum_sub_distrib, Finset.sum_range_sub]
  simp only [heq]
  obtain ⟨C, hC⟩ := f.2
  exact tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall fun n ↦ sub_le_sub_right (abs_le.mp (hC (n+1))).1 (f.1 0))
    (Eventually.of_forall fun n ↦ sub_le_sub_right (abs_le.mp (hC (n+1))).2 (f.1 0))
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

end Mean

section Invariance

variable {G : Type*} [AddCommMonoid G]

/-- Pullback by a translation. -/
def shift (g : G) : B G →ₗ[ℝ] B G := pull (fun x ↦ x + g)

/-- Invariance under one specified shift. -/
def Fixed (M : Mean G) (g : G) : Prop := ∀ f : B G, M.L (shift g f) = M.L f

namespace Mean

private def orbit (M : Mean G) (g : G) (n : ℕ) : Mean G := M.map fun x ↦ x + n • g

private theorem fix_one (M : Mean G) (g : G) : Fixed (cesaro.mix (orbit M g)) g := by
  intro f
  refine (congrArg cesaro.L ?_).trans (cesaro_succ (readings (orbit M g) f))
  apply Subtype.ext; funext n
  apply congrArg M.L
  apply Subtype.ext; funext x
  change f.1 (x + n • g + g) = f.1 (x + (n+1) • g)
  rw [succ_nsmul, add_assoc]

private theorem keep_fixed (M : Mean G) (g h : G) (hh : Fixed M h) :
    Fixed (cesaro.mix (orbit M g)) h := by
  intro f
  apply congrArg cesaro.L
  apply Subtype.ext; funext n
  refine (congrArg M.L ?_).trans (hh (shift (n • g) f))
  apply Subtype.ext; funext x
  change f.1 (x + n • g + h) = f.1 (x + h + n • g)
  rw [add_right_comm]

private theorem finite_fixed (s : Finset G) : ∃ M : Mean G, ∀ g ∈ s, Fixed M g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Mean.dirac 0, by simp⟩
  | insert g s _ ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨cesaro.mix (orbit M g), ?_⟩
    intro h hh
    rcases Finset.mem_insert.mp hh with rfl | hs
    · exact fix_one M h
    · exact keep_fixed M g h (hM h hs)

end Mean

/-- Every additive abelian monoid admits a positive normalized mean on all
bounded functions invariant under *every* translation. -/
theorem exists_invariantMean (G : Type*) [AddCommMonoid G] : ∃ M : Mean G, ∀ g, Fixed M g := by
  classical
  choose Ms hMs using (Mean.finite_fixed (G := G))
  let U : Ultrafilter (Finset G) := Ultrafilter.of atTop
  refine ⟨(Mean.ultra U).mix Ms, fun g f ↦ ?_⟩
  apply tendsto_nhds_unique_of_eventuallyEq
    (Mean.ultra_conv U (Mean.readings Ms (shift g f))) (Mean.ultra_conv U (Mean.readings Ms f))
  apply EventuallyEq.filter_mono _ (Ultrafilter.of_le atTop)
  filter_upwards [eventually_ge_atTop ({g} : Finset G)] with s hs
  exact hMs s g (Finset.singleton_subset_iff.mp hs) f

end Invariance

/-! ## Frames and the radial two-point kernel -/

private abbrev Frame := Circle × ℂ

private def point (q : Frame) (z : ℂ) : ℂ := q.2 + (q.1 : ℂ) * z

private theorem point_dist (q : Frame) (x y : ℂ) : dist (point q x) (point q y) = dist x y := by
  simp only [point, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Circle.norm_coe,
    one_mul]

private def corr (c : ℂ → Fin 5) (x y : ℂ) : B Frame :=
  ⟨fun q ↦ if c (point q x) = c (point q y) then 1 else 0, 1, fun q ↦ by dsimp only; split <;> norm_num⟩

private def RotFixed (R : Mean Circle) :=
  ∀ (u : Circle) (f : B Circle), R.L (pull (fun v : Circle ↦ v * u) f) = R.L f

private theorem exists_rotationMean : ∃ R : Mean Circle, RotFixed R := by
  obtain ⟨R, hR⟩ := exists_invariantMean (Additive Circle)
  exact ⟨R, fun u f ↦ hR (Additive.ofMul u) f⟩

private def fiber (T : Mean ℂ) (u : Circle) : Mean Frame := T.map (fun b ↦ (u, b))

/-- First average the translation in each fixed orientation, then average the orientation. -/
private def frameMean (T : Mean ℂ) (R : Mean Circle) : Mean Frame := R.mix (fiber T)

private def kernel (c : ℂ → Fin 5) (T : Mean ℂ) (R : Mean Circle) (x y : ℂ) : ℝ :=
  (frameMean T R).L (corr c x y)

private theorem kernel_translate (c : ℂ → Fin 5) (T : Mean ℂ) (R : Mean Circle)
    (hT : ∀ g, Fixed T g) (s x y : ℂ) :
    kernel c T R (s + x) (s + y) = kernel c T R x y := by
  apply congrArg R.L
  apply Subtype.ext; funext v
  let f := pull (fun b : ℂ ↦ (v, b)) (corr c x y)
  refine (congrArg T.L ?_).trans (hT ((v : ℂ) * s) f)
  apply Subtype.ext; funext b
  change (if c (b + v * (s + x)) = c (b + v * (s + y)) then (1 : ℝ) else 0) =
    (if c (b + v * s + v * x) = c (b + v * s + v * y) then 1 else 0)
  simp only [mul_add, add_assoc]

private theorem kernel_rotate (c : ℂ → Fin 5) (T : Mean ℂ) (R : Mean Circle)
    (hR : RotFixed R) (u : Circle) (x y : ℂ) :
    kernel c T R ((u : ℂ) * x) ((u : ℂ) * y) = kernel c T R x y := by
  refine (congrArg R.L ?_).trans (hR u (Mean.readings (fiber T) (corr c x y)))
  apply Subtype.ext; funext v
  apply congrArg T.L
  apply Subtype.ext; funext b
  change (if c (b + v * ((u : ℂ) * x)) = c (b + v * ((u : ℂ) * y)) then (1 : ℝ) else 0) =
    (if c (b + ((v * u : Circle) : ℂ) * x) = c (b + ((v * u : Circle) : ℂ) * y) then 1 else 0)
  simp only [Circle.coe_mul, mul_assoc]

private theorem direction (z : ℂ) : ∃ u : Circle, (u : ℂ) * (‖z‖ : ℂ) = z := by
  by_cases hz : z = 0
  · exact ⟨1, by simp [hz]⟩
  have hr := norm_ne_zero_iff.mpr hz
  have hn : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self hr]
  exact ⟨⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr hn⟩,
    div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hr)⟩

private theorem kernel_radial (c : ℂ → Fin 5) (T : Mean ℂ) (R : Mean Circle)
    (hT : ∀ g, Fixed T g) (hR : RotFixed R) (x y : ℂ) :
    kernel c T R x y = kernel c T R 0 (dist x y : ℂ) := by
  obtain ⟨u, hu⟩ := direction (y - x)
  rw [dist_eq_norm']
  calc
    kernel c T R x y = kernel c T R (x + 0) (x + (y - x)) := by rw [add_zero, add_sub_cancel]
    _ = kernel c T R 0 (y - x) := kernel_translate c T R hT x 0 (y - x)
    _ = kernel c T R ((u : ℂ) * 0) ((u : ℂ) * (‖y - x‖ : ℂ)) := by rw [mul_zero, hu]
    _ = _ := kernel_rotate c T R hR u 0 _

/-! ## Finite tests -/

private theorem Mean.lower (M : Mean X) {r : ℝ} {f : B X} (h : ∀ x, r ≤ f.1 x) : r ≤ M.L f :=
  (M.onConst r).symm.le.trans (M.mono (f := bconst r) h)

private theorem Mean.upper (M : Mean X) {r : ℝ} {f : B X} (h : ∀ x, f.1 x ≤ r) : M.L f ≤ r :=
  (M.mono (h := bconst r) h).trans (M.onConst r).le

private theorem Mean.exists_le_add (M : Mean X) (f : B X) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, f.1 x ≤ M.L f + ε := by
  by_contra! h
  have := M.lower (f := f) (r := M.L f + ε) fun x ↦ (h x).le
  linarith

private theorem corr_unit (c : ℂ → Fin 5) (hc : ∀ x y : ℂ, dist x y = 1 → c x ≠ c y)
    (x y : ℂ) (h : dist x y = 1) : corr c x y = bconst 0 := by
  apply Subtype.ext; funext q
  exact if_neg (hc _ _ ((point_dist q x y).trans h))

/-- The Gram form in one word is the sum of the squares of its color-class totals. -/
private theorem word_gram {m : ℕ} (d : Fin m → Fin 5) (a : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * (if d i = d j then (1 : ℝ) else 0) := by
  classical
  let v (k : Fin 5) (i : Fin m) : ℝ := if d i = k then a i else 0
  have hv (i j : Fin m) : a i * a j * (if d i = d j then (1 : ℝ) else 0) =
      ∑ k, v k i * v k j := by
    simp only [v, ite_mul, zero_mul, Fintype.sum_ite_eq, mul_ite, mul_one, mul_zero]
  simp_rw [hv]
  calc
    0 ≤ ∑ k, (∑ i, v k i)^2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    _ = ∑ k, ∑ i, ∑ j, v k i * v k j := by
      simp only [pow_two, Finset.sum_mul]; simp only [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ k, v k i * v k j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- The radial color-coincidence mean of a proper five-coloring has positive
semidefinite finite Gram matrices. Every weighted finite pair test has a
single witness in the rigid-motion orbit of the original coloring. -/
theorem exists_upMean (c : ℂ → Fin 5) (hc : ∀ x y : ℂ, dist x y = 1 → c x ≠ c y) :
    ∃ p : ℝ → ℝ,
      p 1 = 0 ∧
      (∀ r : ℝ, 0 ≤ r → 0 ≤ p r ∧ p r ≤ 1) ∧
      (∀ (m : ℕ) (x : Fin m → ℂ) (a : Fin m → ℝ),
        0 ≤ ∑ i, ∑ j, a i * a j * p (dist (x i) (x j))) ∧
      (∀ (m : ℕ) (x y : Fin m → ℂ) (W : Fin m → ℝ), (∀ i, 0 ≤ W i) →
        ∀ ε : ℝ, 0 < ε → ∃ t : ℂ → Fin 5,
          (∃ b u : ℂ, ‖u‖ = 1 ∧ ∀ z, t z = c (b + u * z)) ∧
          (∀ z w : ℂ, dist z w = 1 → t z ≠ t w) ∧
          (∑ i, W i * (if t (x i) = t (y i) then (1 : ℝ) else 0)) ≤
            (∑ i, W i * p (dist (x i) (y i))) + ε) := by
  classical
  obtain ⟨T, hT⟩ := exists_invariantMean ℂ
  obtain ⟨R, hR⟩ := exists_rotationMean
  let A := frameMean T R
  let p (r : ℝ) := A.L (corr c 0 (r : ℂ))
  have hdist (x y : ℂ) : A.L (corr c x y) = p (dist x y) := kernel_radial c T R hT hR x y
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · change A.L (corr c 0 ((1 : ℝ) : ℂ)) = 0
    rw [corr_unit c hc _ _ (by simp), A.onConst]
  · intro r _
    have h (q : Frame) : (corr c 0 (r : ℂ)).1 q ∈ Set.Icc (0 : ℝ) 1 := by
      change (if _ then (1 : ℝ) else 0) ∈ Set.Icc 0 1
      split <;> constructor <;> norm_num
    exact ⟨A.lower (fun q ↦ (h q).1), A.upper (fun q ↦ (h q).2)⟩
  · intro m x a
    let S : B Frame := ∑ i, ∑ j, (a i * a j) • corr c (x i) (x j)
    have hS : A.L S = ∑ i, ∑ j, a i * a j * p (dist (x i) (x j)) := by
      simp only [S, map_sum, map_smul, smul_eq_mul, hdist]
    rw [← hS]; apply A.lower
    intro q
    simpa only [S, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, corr] using word_gram (fun i ↦ c (point q (x i))) a
  · intro m x y W _ ε hε
    let S : B Frame := ∑ i, W i • corr c (x i) (y i)
    have hS : A.L S = ∑ i, W i * p (dist (x i) (y i)) := by
      simp only [S, map_sum, map_smul, smul_eq_mul, hdist]
    obtain ⟨q, hq⟩ := A.exists_le_add S hε
    refine ⟨fun z ↦ c (point q z), ⟨q.2, q.1, q.1.norm_coe, fun _ ↦ rfl⟩,
      fun z w h ↦ hc _ _ ((point_dist q z w).trans h), ?_⟩
    rw [hS] at hq
    simpa only [S, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, corr] using hq

end

end UpMean

