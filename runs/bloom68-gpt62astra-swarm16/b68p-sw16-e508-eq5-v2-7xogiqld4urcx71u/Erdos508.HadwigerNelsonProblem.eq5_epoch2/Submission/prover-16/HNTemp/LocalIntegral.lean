import Mathlib
import Submission.HN12.AngularCore

/-!
# A positive local integral without measurability

`HNLocalIntegral.invariantMean` is a translation-invariant mean on **all** bounded
real functions on a discrete additive commutative monoid. `HNLocalIntegral.B`
applies this mean on `ℝ` to the integer periodization of a compactly supported
bounded function. No continuity or measurability enters the domains of these maps.
-/

noncomputable section
namespace HNLocalIntegral
open Set Function Filter Topology

/-- Bounded real functions, with no regularity hypothesis. -/
def bounded (X : Type*) : Submodule ℝ (X → ℝ) where
  carrier := {f | ∃ C : ℝ, ∀ x, |f x| ≤ C}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨C, hf⟩ ⟨D, hg⟩
    exact ⟨C + D, fun x ↦ (abs_add_le _ _).trans (add_le_add (hf x) (hg x))⟩
  smul_mem' := by
    rintro c f ⟨C, hf⟩
    exact ⟨|c| * C, fun x ↦ (abs_mul c (f x)).le.trans
      (mul_le_mul_of_nonneg_left (hf x) (abs_nonneg c))⟩

abbrev BoundedFun (X : Type*) := ↥(bounded X)

namespace BoundedFun
variable {X Y : Type*}
instance : CoeFun (BoundedFun X) (fun _ ↦ X → ℝ) := ⟨Subtype.val⟩

@[ext] theorem ext {f g : BoundedFun X} (h : ∀ x, f x = g x) : f = g := Subtype.ext (funext h)

@[simp] theorem add_apply (f g : BoundedFun X) (x : X) : (f + g) x = f x + g x := rfl
@[simp] theorem smul_apply (c : ℝ) (f : BoundedFun X) (x : X) : (c • f) x = c * f x := rfl

theorem exists_bound (f : BoundedFun X) : ∃ C : ℝ, ∀ x, |f x| ≤ C := f.property

/-- The constant bounded function. -/
def const (X : Type*) (c : ℝ) : BoundedFun X := ⟨fun _ ↦ c, |c|, fun _ ↦ le_rfl⟩

@[simp] theorem const_apply (c : ℝ) (x : X) : const X c x = c := rfl

/-- Pullback of bounded functions along an arbitrary map. -/
def pull (p : Y → X) : BoundedFun X →ₗ[ℝ] BoundedFun Y where
  toFun f := ⟨fun y ↦ f (p y), by obtain ⟨C, h⟩ := f.exists_bound; exact ⟨C, fun y ↦ h (p y)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Translation convention: `translate g f x = f (x + g)`. -/
def translate [Add X] (g : X) : BoundedFun X →ₗ[ℝ] BoundedFun X := pull (· + g)

@[simp] theorem translate_apply [Add X] (g : X) (f : BoundedFun X) (x : X) :
    translate g f x = f (x + g) := rfl
end BoundedFun

/-- A normalized positive real-linear functional on all bounded functions. -/
structure Mean (X : Type*) where
  L : BoundedFun X →ₗ[ℝ] ℝ
  map_const (c : ℝ) : L (BoundedFun.const X c) = c
  nonneg (f : BoundedFun X) : (∀ x, 0 ≤ f x) → 0 ≤ L f

namespace Mean
variable {X I : Type*}

theorem mono (m : Mean X) {f g : BoundedFun X} (h : ∀ x, f x ≤ g x) : m.L f ≤ m.L g := by
  have ht := m.nonneg (g - f) (fun x ↦ sub_nonneg.mpr (h x))
  rwa [map_sub, sub_nonneg] at ht

theorem abs_le (m : Mean X) {f : BoundedFun X} {C : ℝ} (h : ∀ x, |f x| ≤ C) : |m.L f| ≤ C := by
  apply _root_.abs_le.mpr
  constructor
  · rw [← m.map_const (-C)]
    exact m.mono (fun x ↦ (_root_.abs_le.mp (h x)).1)
  · rw [← m.map_const C]
    exact m.mono (fun x ↦ (_root_.abs_le.mp (h x)).2)

private def sample (k : I → Mean X) : BoundedFun X →ₗ[ℝ] BoundedFun I where
  toFun f := ⟨fun i ↦ (k i).L f, by obtain ⟨C, h⟩ := f.exists_bound; exact ⟨C, fun i ↦ (k i).abs_le h⟩⟩
  map_add' f g := BoundedFun.ext fun i ↦ (k i).L.map_add f g
  map_smul' c f := BoundedFun.ext fun i ↦ (k i).L.map_smul c f

/-- Take a mean of a family of means. -/
private def bind (m : Mean I) (k : I → Mean X) : Mean X where
  L := m.L.comp (sample k)
  map_const c := by
    change m.L (sample k (BoundedFun.const X c)) = c
    rw [show sample k (BoundedFun.const X c) = BoundedFun.const I c from
      BoundedFun.ext (fun i ↦ (k i).map_const c), m.map_const]
  nonneg f h := m.nonneg _ (fun i ↦ (k i).nonneg f h)

private theorem ultra_tendsto (U : Ultrafilter X) (f : BoundedFun X) :
    Tendsto f U (𝓝 ((U : Filter X).limUnder f)) := by
  obtain ⟨C, h⟩ := f.exists_bound
  apply tendsto_nhds_limUnder
  have hm : Icc (-C) C ∈ U.map f := by
    change ∀ᶠ x in (U : Filter X), f x ∈ Icc (-C) C
    exact Eventually.of_forall fun x ↦ _root_.abs_le.mp (h x)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨x, by simpa only [Tendsto, Ultrafilter.coe_map] using hx⟩

/-- Every ultrafilter gives a mean by taking limits in bounded closed intervals. -/
private def ultra (U : Ultrafilter X) : Mean X where
  L := {
    toFun := fun f ↦ (U : Filter X).limUnder f
    map_add' := fun f g ↦ ((ultra_tendsto U f).add (ultra_tendsto U g)).limUnder_eq
    map_smul' := fun c f ↦ ((ultra_tendsto U f).const_mul c).limUnder_eq }
  map_const _ := tendsto_const_nhds.limUnder_eq
  nonneg f h := ge_of_tendsto' (ultra_tendsto U f) h

private def blockMean (n : ℕ) : Mean ℕ where
  L := {
    toFun := fun f ↦ (∑ i ∈ Finset.range (n+1), f i) / ((n+1 : ℕ) : ℝ)
    map_add' := fun f g ↦ by
      change (∑ i ∈ _, (f i + g i)) / _ = _
      rw [Finset.sum_add_distrib, add_div]
    map_smul' := fun c f ↦ by
      change (∑ i ∈ _, c * f i) / _ = c * _
      rw [← Finset.mul_sum, mul_div_assoc] }
  map_const c := by
    change (∑ _i ∈ Finset.range (n+1), c) / _ = c
    simp [mul_div_cancel_left₀, ne_of_gt (show 0 < (n : ℝ) + 1 by positivity)]
  nonneg f h := div_nonneg (Finset.sum_nonneg (fun i _ ↦ h i)) (by positivity)

private def natU : Ultrafilter ℕ := Ultrafilter.of atTop
private def cesaro : Mean ℕ := (ultra natU).bind blockMean

private theorem cesaro_tendsto (f : BoundedFun ℕ) :
    Tendsto (fun n ↦ (blockMean n).L f) natU (𝓝 (cesaro.L f)) := ultra_tendsto _ (sample blockMean f)

/-- The two Cesàro averages after a unit shift differ by just the two end terms divided
by the length. Consequently their ultralimits coincide for every bounded sequence. -/
private theorem cesaro_shift (f : BoundedFun ℕ) :
    cesaro.L (BoundedFun.translate 1 f) = cesaro.L f := by
  set g := BoundedFun.translate 1 f
  have he (n : ℕ) : (blockMean n).L g - (blockMean n).L f = (f (n+1) - f 0) / ((n+1 : ℕ) : ℝ) := by
    change (∑ i ∈ Finset.range (n+1), f (i+1)) / _ - (∑ i ∈ Finset.range (n+1), f i) / _ = _
    rw [← sub_div]
    congr 1
    linarith only [Finset.sum_range_succ f (n+1), Finset.sum_range_succ' f (n+1)]
  obtain ⟨C, hC⟩ := f.exists_bound
  have hz : Tendsto (fun n ↦ (blockMean n).L g - (blockMean n).L f) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs, he, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    apply squeeze_zero (fun _ ↦ by positivity) (fun n ↦ div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add (hC (n+1)) (hC 0))) (by positivity))
    exact (tendsto_const_div_atTop_nhds_zero_nat (C+C)).comp (tendsto_add_atTop_nat 1)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((cesaro_tendsto g).sub (cesaro_tendsto f))
    (hz.mono_left (Ultrafilter.of_le _)))

variable {G : Type*} [AddCommMonoid G]

/-- Invariance of a mean under one specified translation. -/
def Invariant (m : Mean G) (g : G) : Prop := ∀ f, m.L (BoundedFun.translate g f) = m.L f

private def shifted (m : Mean G) (g : G) : Mean G where
  L := m.L.comp (BoundedFun.translate g)
  map_const := m.map_const
  nonneg _ h := m.nonneg _ (fun x ↦ h (x+g))

private def adjoin (m : Mean G) (g : G) : Mean G := cesaro.bind (fun n : ℕ ↦ m.shifted (n • g))

private theorem adjoin_self (m : Mean G) (g : G) : (adjoin m g).Invariant g := by
  intro f
  let k := fun n : ℕ ↦ m.shifted (n • g)
  change cesaro.L (sample k (BoundedFun.translate g f)) = cesaro.L (sample k f)
  rw [← cesaro_shift (sample k f)]
  apply congrArg cesaro.L
  apply BoundedFun.ext
  intro n
  apply congrArg m.L
  exact BoundedFun.ext fun x ↦ by simp [succ_nsmul, add_assoc]

private theorem adjoin_preserves (m : Mean G) (g h : G) (hh : m.Invariant h) :
    (adjoin m g).Invariant h := by
  intro f
  apply congrArg cesaro.L
  apply BoundedFun.ext
  intro n
  change m.L (BoundedFun.translate (n • g) (BoundedFun.translate h f)) = m.L (BoundedFun.translate (n • g) f)
  rw [← hh (BoundedFun.translate (n • g) f)]
  apply congrArg m.L
  exact BoundedFun.ext fun x ↦ by simp [add_right_comm]

private theorem finite_invariant (s : Finset G) : ∃ m : Mean G, ∀ g ∈ s, m.Invariant g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨ultra (pure 0), by simp⟩
  | @insert g s _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨adjoin m g, fun h hh ↦ (Finset.mem_insert.mp hh).elim
      (fun e ↦ e ▸ adjoin_self m g) (fun hs ↦ adjoin_preserves m g h (hm h hs))⟩

end Mean

/-- A normalized positive translation-invariant mean, on any additive commutative monoid. -/
def invariantMean (G : Type*) [AddCommMonoid G] : Mean G :=
  (Mean.ultra (Ultrafilter.of (atTop : Filter (Finset G)))).bind (fun s ↦ (Mean.finite_invariant s).choose)

theorem invariantMean_translate {G : Type*} [AddCommMonoid G] (g : G) (f : BoundedFun G) :
    (invariantMean G).L (BoundedFun.translate g f) = (invariantMean G).L f := by
  classical
  let U := Ultrafilter.of (atTop : Filter (Finset G))
  let k := fun s : Finset G ↦ (Mean.finite_invariant s).choose
  have h : (fun s ↦ (k s).L (BoundedFun.translate g f)) =ᶠ[(U : Filter (Finset G))] (fun s ↦ (k s).L f) := by
    apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop ({g} : Finset G)] with s hs
    exact (Mean.finite_invariant s).choose_spec g (hs (by simp)) f
  exact ((Mean.ultra_tendsto U (Mean.sample k f)).congr' h.symm).limUnder_eq

/-! ## The local integral on the real line -/

/-- The subspace of *all* bounded functions `ℝ → ℝ` with compact (closed) support. -/
def localSpace : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | f ∈ bounded ℝ ∧ HasCompactSupport f}
  zero_mem' := ⟨(bounded ℝ).zero_mem, .zero⟩
  add_mem' := fun hf hg ↦ ⟨(bounded ℝ).add_mem hf.1 hg.1, hf.2.add hg.2⟩
  smul_mem' := fun c _ hf ↦ ⟨(bounded ℝ).smul_mem c hf.1, HasCompactSupport.smul_left hf.2⟩

abbrev LocalFun := ↥localSpace

namespace LocalFun
instance : CoeFun LocalFun (fun _ ↦ ℝ → ℝ) := ⟨Subtype.val⟩

@[ext] theorem ext {f g : LocalFun} (h : ∀ x, f x = g x) : f = g := Subtype.ext (funext h)

@[simp] theorem add_apply (f g : LocalFun) (x : ℝ) : (f + g) x = f x + g x := rfl
@[simp] theorem smul_apply (c : ℝ) (f : LocalFun) (x : ℝ) : (c • f) x = c * f x := rfl

theorem exists_bound (f : LocalFun) : ∃ C : ℝ, ∀ x, |f x| ≤ C := f.property.1

theorem hasCompactSupport (f : LocalFun) : HasCompactSupport (fun x ↦ f x) := f.property.2

/-- Construct a local function from a bound and ordinary compact support. -/
def ofBounds (f : ℝ → ℝ) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hc : HasCompactSupport f) : LocalFun :=
  ⟨f, hb, hc⟩

/-- A convenient constructor for support specified by a closed interval. -/
def ofIcc (f : ℝ → ℝ) (a b C : ℝ) (hb : ∀ x, |f x| ≤ C) (hs : support f ⊆ Icc a b) : LocalFun :=
  ofBounds f ⟨C, hb⟩ (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs)

@[simp] theorem ofBounds_apply (f : ℝ → ℝ) (hb hc) (x : ℝ) : ofBounds f hb hc x = f x := rfl
@[simp] theorem ofIcc_apply (f : ℝ → ℝ) (a b C : ℝ) (hb hs) (x : ℝ) :
    ofIcc f a b C hb hs x = f x := rfl

theorem exists_Icc (f : LocalFun) : ∃ a b : ℝ, support f ⊆ Icc a b := by
  obtain ⟨a, ha⟩ := f.hasCompactSupport.isCompact.bddBelow
  obtain ⟨b, hb⟩ := f.hasCompactSupport.isCompact.bddAbove
  exact ⟨a, b, fun _ hx ↦ ⟨ha ((subset_tsupport f) hx), hb ((subset_tsupport f) hx)⟩⟩

/-- Translation on the domain of `B`. -/
def translate (t : ℝ) : LocalFun →ₗ[ℝ] LocalFun where
  toFun f := ofBounds (fun x ↦ f (x+t))
    (by obtain ⟨C, h⟩ := f.exists_bound; exact ⟨C, fun x ↦ h (x+t)⟩)
    (f.hasCompactSupport.comp_homeomorph (Homeomorph.addRight t))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem translate_apply (t : ℝ) (f : LocalFun) (x : ℝ) : translate t f x = f (x+t) := rfl

/-- Supremum of the absolute value (of the actual function, not an essential supremum). -/
def supAbs (f : LocalFun) : ℝ := ⨆ x, |f x|

theorem abs_le_supAbs (f : LocalFun) (x : ℝ) : |f x| ≤ f.supAbs := by
  obtain ⟨C, h⟩ := f.exists_bound
  exact le_ciSup (show BddAbove (range (fun y ↦ |f y|)) from ⟨C, by rintro _ ⟨y, rfl⟩; exact h y⟩) x
end LocalFun

/-- A uniform bound on the number of integers in any translate of `[a,b]`. -/
def localConstant (a b : ℝ) : ℝ := max (b-a+1) 0

private def window (a b x : ℝ) : Finset ℤ := Finset.Icc ⌈a-x⌉ ⌊b-x⌋

private theorem window_card (a b x : ℝ) : ((window a b x).card : ℝ) ≤ localConstant a b := by
  rw [window, Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_eq_max, Int.cast_max]
  push_cast
  apply max_le_max _ le_rfl
  linarith only [Int.floor_le (b-x), Int.le_ceil (a-x)]

private theorem window_support {f : LocalFun} {a b : ℝ} (hs : support f ⊆ Icc a b) (x : ℝ) :
    support (fun n : ℤ ↦ f (x+n)) ⊆ (window a b x : Set ℤ) := by
  intro n hn
  obtain ⟨ha, hb⟩ := hs (show x+n ∈ support f from hn)
  exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩

private theorem period_finite (f : LocalFun) (x : ℝ) : HasFiniteSupport (fun n : ℤ ↦ f (x+n)) := by
  obtain ⟨a, b, hs⟩ := f.exists_Icc
  exact (Finset.finite_toSet _).subset (window_support hs x)

private theorem period_bound {f : LocalFun} {a b C : ℝ} (hs : support f ⊆ Icc a b)
    (h : ∀ y, |f y| ≤ C) (x : ℝ) : |∑ᶠ n : ℤ, f (x+n)| ≤ localConstant a b * C := by
  rw [finsum_eq_sum_of_support_subset _ (window_support hs x)]
  calc
    _ ≤ ∑ n ∈ window a b x, |f (x+n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ window a b x, C := Finset.sum_le_sum fun n _ ↦ h (x+n)
    _ = ((window a b x).card : ℝ) * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (window_card a b x) ((abs_nonneg _).trans (h 0))

/-- Integer periodization; the sum at each point has finite support and the result is bounded. -/
def periodize : LocalFun →ₗ[ℝ] BoundedFun ℝ where
  toFun f := ⟨fun x ↦ ∑ᶠ n : ℤ, f (x+n), by
    obtain ⟨a, b, hs⟩ := f.exists_Icc
    obtain ⟨C, h⟩ := f.exists_bound
    exact ⟨localConstant a b * C, period_bound hs h⟩⟩
  map_add' f g := BoundedFun.ext fun x ↦ finsum_add_distrib (period_finite f x) (period_finite g x)
  map_smul' c f := BoundedFun.ext fun x ↦ (mul_finsum (fun n : ℤ ↦ f (x+n)) c).symm

@[simp] theorem periodize_apply (f : LocalFun) (x : ℝ) : periodize f x = ∑ᶠ n : ℤ, f (x+n) := rfl

theorem periodize_add_int (f : LocalFun) (x : ℝ) (k : ℤ) : periodize f (x+k) = periodize f x := by
  apply finsum_eq_of_bijective (Equiv.addLeft k) (Equiv.addLeft k).bijective
  intro n
  change f (x+k+n) = f (x+ ((k+n : ℤ) : ℝ))
  rw [Int.cast_add, add_assoc]

theorem periodize_translate (t : ℝ) (f : LocalFun) :
    periodize (LocalFun.translate t f) = BoundedFun.translate t (periodize f) := by
  exact BoundedFun.ext fun x ↦ finsum_congr fun n ↦ congrArg f (add_right_comm x (n : ℝ) t)

/-- The desired linear functional; in particular `B.map_add` and `B.map_smul` apply. -/
def B : LocalFun →ₗ[ℝ] ℝ := (invariantMean ℝ).L.comp periodize

theorem B_nonneg {f : LocalFun} (h : ∀ x, 0 ≤ f x) : 0 ≤ B f :=
  (invariantMean ℝ).nonneg _ fun x ↦ finsum_nonneg fun n : ℤ ↦ h (x+n)

theorem B_mono {f g : LocalFun} (h : ∀ x, f x ≤ g x) : B f ≤ B g := by
  have ht := B_nonneg (f := g - f) (fun x ↦ sub_nonneg.mpr (h x))
  rwa [map_sub, sub_nonneg] at ht

@[simp] theorem B_translate (t : ℝ) (f : LocalFun) : B (LocalFun.translate t f) = B f := by
  change (invariantMean ℝ).L (periodize (LocalFun.translate t f)) = _
  rw [periodize_translate, invariantMean_translate]
  rfl

theorem B_abs_le {f : LocalFun} {a b C : ℝ} (hs : support f ⊆ Icc a b) (h : ∀ x, |f x| ≤ C) :
    |B f| ≤ localConstant a b * C := (invariantMean ℝ).abs_le (f := periodize f) (period_bound hs h)

theorem B_abs_le_supAbs {f : LocalFun} {a b : ℝ} (hs : support f ⊆ Icc a b) :
    |B f| ≤ localConstant a b * f.supAbs := B_abs_le hs f.abs_le_supAbs

/-! ## An explicit positive test strictly inside `(-1,1)` -/

private theorem tent_support : support (fun x : ℝ ↦ max (3/4 - |x|) 0) ⊆ Icc (-(3/4)) (3/4) := by
  intro x hx
  change max (3/4 - |x|) 0 ≠ 0 at hx
  have hpos : 0 < 3/4 - |x| := lt_of_not_ge (fun h ↦ hx (max_eq_right h))
  exact abs_le.mp (by linarith)

/-- A tent on `[-3/4,3/4]`, positive on all points at distance at most `1/2` from the origin. -/
def weight : LocalFun := LocalFun.ofIcc (fun x ↦ max (3/4 - |x|) 0) (-(3/4)) (3/4) (3/4)
  (fun x ↦ by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (by linarith [abs_nonneg x]) (by norm_num))
  tent_support

@[simp] theorem weight_apply (x : ℝ) : weight x = max (3/4 - |x|) 0 := rfl

theorem weight_continuous : Continuous (fun x ↦ weight x) := by simp only [weight_apply]; fun_prop

theorem weight_nonneg (x : ℝ) : 0 ≤ weight x := le_max_right _ _

theorem weight_tsupport : tsupport weight ⊆ Icc (-(3/4)) (3/4) :=
  isClosed_Icc.closure_subset_iff.mpr tent_support

theorem weight_tsupport_subset : tsupport weight ⊆ Ioo (-1) 1 :=
  weight_tsupport.trans (Icc_subset_Ioo (by norm_num) (by norm_num))

/-- At each `x`, the term with index `-round x` is at least `1/4`. -/
theorem periodize_weight_ge (x : ℝ) : 1/4 ≤ periodize weight x := by
  refine le_trans ?_ (single_le_finsum (-(round x)) (period_finite weight x) (fun n ↦ weight_nonneg (x+n)))
  change 1/4 ≤ weight (x+ ((-(round x) : ℤ) : ℝ))
  rw [weight_apply, Int.cast_neg, ← sub_eq_add_neg]
  exact le_trans (by linarith only [abs_sub_round x]) (le_max_left _ _)

theorem B_weight_ge : 1/4 ≤ B weight := by
  rw [← (invariantMean ℝ).map_const (1/4)]
  exact (invariantMean ℝ).mono (g := periodize weight) periodize_weight_ge

theorem B_weight_pos : 0 < B weight := lt_of_lt_of_le (by norm_num) B_weight_ge

end HNLocalIntegral
