import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.UnitDistancePlaneGraph
import Mathlib

section

/-!
# Invariant pair-match laws of plane colorings

We use the product topology on real arrays, not a topology on the colorings.
In particular the input coloring is not required to be measurable.
-/

noncomputable section

namespace HNMean

open Set Filter Topology Function
open scoped BigOperators

namespace Averaging

variable {I J : Type*}

/-- Reindexing coordinates is continuous and linear for the product topology. -/
def pull (r : J → I) : (I → ℝ) →L[ℝ] (J → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (r j)

@[simp] theorem pull_apply (r : J → I) (f : I → ℝ) (j : J) : pull r f j = f (r j) := rfl

def fixed (r : I → I) : Set (I → ℝ) := {f | pull r f = f}

theorem mem_fixed {r : I → I} {f : I → ℝ} : f ∈ fixed r ↔ ∀ i, f (r i) = f i :=
  funext_iff

theorem closed_fixed (r : I → I) : IsClosed (fixed r) :=
  isClosed_eq (pull r).continuous continuous_id

theorem convex_fixed (r : I → I) : Convex ℝ (fixed r) := by
  intro f hf g hg a b _ _ _
  change pull r (a • f + b • g) = a • f + b • g
  rw [map_add, map_smul, map_smul, (show pull r f = f from hf), (show pull r g = g from hg)]

/-- In a compact convex set of `[0,1]`-valued arrays stable under a reindexing,
any cluster limit along a free ultrafilter of the Cesàro orbit is fixed. -/
theorem exists_fixed {s : Set (I → ℝ)} (hs : IsCompact s) (hv : Convex ℝ s)
    (hne : s.Nonempty) (hb : ∀ f ∈ s, ∀ i, f i ∈ Icc 0 1)
    (r : I → I) (hr : MapsTo (pull r) s s) : (s ∩ fixed r).Nonempty := by
  obtain ⟨f, hf⟩ := hne
  let B (m : ℕ) : I → ℝ := fun i ↦ f (r^[m] i)
  have hB (m : ℕ) : B m ∈ s := by
    induction m with
    | zero => exact hf
    | succ m hm => exact hr hm
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 ≤ d n := by dsimp [d]; positivity
  let M (n : ℕ) : I → ℝ := ∑ m ∈ Finset.range (n + 1), d n • B m
  have hM (n : ℕ) : M n ∈ s := by
    apply hv.sum_mem (fun _ _ ↦ hd n) _ (fun m _ ↦ hB m)
    simp [d, nsmul_eq_mul, show (n : ℝ) + 1 ≠ 0 by positivity]
  have htel (n : ℕ) (i : I) : M n (r i) - M n i = d n * (B (n + 1) i - B 0 i) := by
    have hstep (m : ℕ) : B m (r i) = B (m + 1) i := rfl
    simp only [M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hstep, ← Finset.mul_sum,
      ← mul_sub, ← Finset.sum_sub_distrib]
    rw [Finset.sum_range_sub (fun m ↦ B m i)]
  have hdiff (i : I) : Tendsto (fun n ↦ M n (r i) - M n i) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := d) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [htel, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd n)]
    have h₁ := hb (B (n + 1)) (hB _) i
    have h₂ := hb (B 0) (hB 0) i
    exact mul_le_of_le_one_right (hd n) (abs_le.mpr ⟨by linarith [h₁.1, h₂.2],
      by linarith [h₁.2, h₂.1]⟩)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨g, hg, hlim⟩ := hs.ultrafilter_le_nhds' (U.map M)
    (Ultrafilter.mem_map.mpr (show ∀ᶠ n in (U : Filter ℕ), M n ∈ s from .of_forall hM))
  have hlim' : Tendsto M (U : Filter ℕ) (𝓝 g) := hlim
  refine ⟨g, hg, mem_fixed.mpr fun i ↦ sub_eq_zero.mp ?_⟩
  exact tendsto_nhds_unique ((tendsto_pi_nhds.mp hlim' (r i)).sub (tendsto_pi_nhds.mp hlim' i))
    ((hdiff i).mono_left (Ultrafilter.of_le atTop))

/-- Common fixed point for any (possibly uncountable) commuting family, by the
finite intersection property. No topology on the parameter type is used. -/
theorem commuting_fixed {s : Set (I → ℝ)} (hs : IsCompact s) (hv : Convex ℝ s)
    (hne : s.Nonempty) (hb : ∀ f ∈ s, ∀ i, f i ∈ Icc 0 1)
    (r : J → I → I) (hr : ∀ j, MapsTo (pull (r j)) s s)
    (hc : ∀ j k, Function.Commute (r j) (r k)) : (s ∩ ⋂ j, fixed (r j)).Nonempty := by
  classical
  apply hs.inter_iInter_nonempty _ (fun j ↦ closed_fixed (r j))
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using hne
  | @insert j u _ ihu =>
    let t := s ∩ ⋂ k ∈ u, fixed (r k)
    have ht : IsCompact t := hs.inter_right (isClosed_iInter fun k ↦
      isClosed_iInter fun _ ↦ closed_fixed (r k))
    have hvt : Convex ℝ t := hv.inter (convex_iInter₂ fun k _ ↦ convex_fixed (r k))
    have hmap : MapsTo (pull (r j)) t t := by
      intro f hf
      refine ⟨hr j hf.1, ?_⟩
      have hfu : f ∈ ⋂ k ∈ u, fixed (r k) := hf.2
      simp only [mem_iInter] at hfu ⊢
      intro k hk
      apply mem_fixed.mpr
      intro i
      change f (r j (r k i)) = f (r j i)
      rw [hc j k i]
      exact mem_fixed.mp (hfu k hk) (r j i)
    obtain ⟨f, ⟨hfs, hfu⟩, hfj⟩ := exists_fixed ht hvt ihu (fun f hf ↦ hb f hf.1) (r j) hmap
    refine ⟨f, hfs, ?_⟩
    simpa only [Finset.set_biInter_insert, mem_inter_iff] using And.intro hfj hfu

end Averaging

open Averaging

/-- The match indicator, with values in the reals for taking convex combinations. -/
def same {k : ℕ} (a b : Fin k) : ℝ := if a = b then 1 else 0

/-- This also denotes the finite match array when `d` is a finite word. -/
def matchArray {I : Type*} {k : ℕ} (d : I → Fin k) (p : I × I) : ℝ := same (d p.1) (d p.2)

abbrev PairArray := ℂ × ℂ → ℝ
abbrev Turn := {u : ℂ // ‖u‖ = 1}
abbrev Motion := Turn × ℂ

def rigid (g : Motion) (z : ℂ) : ℂ := g.1.1 * z + g.2

theorem rigid_norm_sub (g : Motion) (x y : ℂ) : ‖rigid g x - rigid g y‖ = ‖x - y‖ := by
  simp [rigid, ← mul_sub, g.1.2]

/-- Match arrays of *actual* translated and rotated copies of the input. -/
def rigidCopies {k : ℕ} (c : ℂ → Fin k) : Set PairArray :=
  range fun g : Motion ↦ matchArray (c ∘ rigid g)

/-- The difference kernel lifted to pairs of sites. -/
def pairOf (F : ℂ → ℝ) (p : ℂ × ℂ) : ℝ := F (p.1 - p.2)

/-- Membership in the pointwise closure of the finite convex combinations of
rigid copies. The closure is not a claim of convergence of a *sequence*. -/
def OrbitLimit {k : ℕ} (c : ℂ → Fin k) (F : ℂ → ℝ) : Prop :=
  pairOf F ∈ closure (convexHull ℝ (rigidCopies c))

abbrev Proper {k : ℕ} (c : ℂ → Fin k) := ∀ x y, ‖x - y‖ = 1 → c x ≠ c y

section Hull

variable {I J : Type*} {k : ℕ}

/-- Carry a closed convex constraint through the product-space hull. -/
private theorem hull_maps {s : Set (I → ℝ)} {t : Set (J → ℝ)} (r : J → I)
    (hm : MapsTo (pull r) s t) (hv : Convex ℝ t) (hc : IsClosed t) :
    MapsTo (pull r) (closedConvexHull ℝ s) t :=
  closedConvexHull_min (t := pull r ⁻¹' t) hm (hv.linear_preimage (pull r).toLinearMap)
    (hc.preimage (pull r).continuous)

private theorem hull_preserves {s : Set (I → ℝ)} (r : I → I) (hm : MapsTo (pull r) s s) :
    MapsTo (pull r) (closedConvexHull ℝ s) (closedConvexHull ℝ s) :=
  hull_maps r (fun _ hf ↦ subset_closedConvexHull (hm hf)) convex_closedConvexHull
    isClosed_closedConvexHull

private theorem hull_coord {s : Set (I → ℝ)} (i : I) {t : Set ℝ}
    (h : ∀ f ∈ s, f i ∈ t) (hv : Convex ℝ t) (hc : IsClosed t) :
    ∀ f ∈ closedConvexHull ℝ s, f i ∈ t := by
  intro f hf
  exact closedConvexHull_min (t := (fun x : I → ℝ ↦ x i) ⁻¹' t) (fun x hx ↦ h x hx)
    (hv.linear_preimage (LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ)) (hc.preimage (continuous_apply i)) hf

private theorem pair_bound (c : ℂ → Fin k) (K : PairArray) (hK : K ∈ closedConvexHull ℝ (rigidCopies c))
    (p : ℂ × ℂ) : K p ∈ Icc 0 1 := by
  apply hull_coord p _ (convex_Icc 0 1) isClosed_Icc K hK
  rintro _ ⟨g, rfl⟩
  simp only [matchArray, same]; split <;> norm_num

private def transPair (t : ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (p.1 + t, p.2 + t)
private def rotPair (u : Turn) (p : ℂ × ℂ) : ℂ × ℂ := (u.1 * p.1, u.1 * p.2)

private theorem trans_copies (c : ℂ → Fin k) (t : ℂ) :
    MapsTo (pull (transPair t)) (rigidCopies c) (rigidCopies c) := by
  rintro _ ⟨⟨u, b⟩, rfl⟩
  refine ⟨(u, u.1 * t + b), ?_⟩
  funext p
  simp [matchArray, rigid, transPair, mul_add, add_assoc]

private theorem rot_copies (c : ℂ → Fin k) (v : Turn) :
    MapsTo (pull (rotPair v)) (rigidCopies c) (rigidCopies c) := by
  rintro _ ⟨⟨u, b⟩, rfl⟩
  refine ⟨(⟨u.1 * v.1, by simp [u.2, v.2]⟩, b), ?_⟩
  funext p
  simp [matchArray, rigid, rotPair, mul_assoc]

/-- Average translations first; rotations act on the resulting compact convex
set of stationary kernels, since they conjugate translations to translations. -/
private theorem invariant_array (c : ℂ → Fin k) :
    ∃ K ∈ closedConvexHull ℝ (rigidCopies c),
      (∀ t p, K (transPair t p) = K p) ∧ (∀ u p, K (rotPair u p) = K p) := by
  let s := closedConvexHull ℝ (rigidCopies c)
  have hv : Convex ℝ s := convex_closedConvexHull
  have hs : IsCompact s := (isCompact_pi_infinite (fun _ : ℂ × ℂ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    isClosed_closedConvexHull (fun K hK ↦ pair_bound c K hK)
  let e : Motion := (⟨1, norm_one⟩, 0)
  have hne : s.Nonempty := ⟨_, subset_closedConvexHull (s := rigidCopies c) (mem_range_self e)⟩
  let t := s ∩ ⋂ a, fixed (transPair a)
  have ht : t.Nonempty := commuting_fixed hs hv hne (pair_bound c) transPair
    (fun a ↦ hull_preserves _ (trans_copies c a)) (by
      intro a b p
      apply Prod.ext <;> dsimp [transPair] <;> ring)
  have hrot (u : Turn) : MapsTo (pull (rotPair u)) t t := by
    intro K hK
    refine ⟨hull_preserves _ (rot_copies c u) hK.1, mem_iInter.mpr fun a ↦ mem_fixed.mpr fun p ↦ ?_⟩
    have he : rotPair u (transPair a p) = transPair (u.1 * a) (rotPair u p) := by
      simp [rotPair, transPair, mul_add]
    change K (rotPair u (transPair a p)) = K (rotPair u p)
    rw [he]
    exact mem_fixed.mp ((mem_iInter.mp hK.2) (u.1 * a)) (rotPair u p)
  obtain ⟨K, ⟨hKs, hKt⟩, hKr⟩ := commuting_fixed
    (s := t) (hs.inter_right (isClosed_iInter fun a ↦ closed_fixed (transPair a)))
    (hv.inter (convex_iInter fun a ↦ convex_fixed (transPair a))) ht
    (fun K hK ↦ pair_bound c K hK.1) rotPair hrot (by
      intro u v p
      apply Prod.ext <;> dsimp [rotPair] <;> ring)
  exact ⟨K, hKs, fun a ↦ mem_fixed.mp (mem_iInter.mp hKt a),
    fun u ↦ mem_fixed.mp (mem_iInter.mp hKr u)⟩

/-- Finite match patterns coming specifically from copies of `c`. -/
def copyPatterns (c : ℂ → Fin k) {n : ℕ} (v : Fin n → ℂ) : Set (Fin n × Fin n → ℝ) :=
  range fun g : Motion ↦ matchArray (c ∘ rigid g ∘ v)

theorem copyPatterns_subset (c : ℂ → Fin k) {n : ℕ} (v : Fin n → ℂ) :
    copyPatterns c v ⊆ range (matchArray : (Fin n → Fin k) → _) := by
  rintro _ ⟨g, rfl⟩; exact mem_range_self _

/-- On each finite list of sites the closure disappears: the array is *in*
the convex hull of the patterns of rigid copies of the original coloring. -/
theorem OrbitLimit.finite_copy_hull {c : ℂ → Fin k} {F : ℂ → ℝ} (h : OrbitLimit c F)
    {n : ℕ} (v : Fin n → ℂ) :
    (fun p : Fin n × Fin n ↦ F (v p.1 - v p.2)) ∈ convexHull ℝ (copyPatterns c v) := by
  have hK : pairOf F ∈ closedConvexHull ℝ (rigidCopies c) := by
    rw [closedConvexHull_eq_closure_convexHull]; exact h
  have hfin := (finite_range (matchArray : (Fin n → Fin k) → _)).subset (copyPatterns_subset c v)
  apply hull_maps (Prod.map v v) _ (convex_convexHull ℝ _) (hfin.isClosed_convexHull ℝ) hK
  rintro _ ⟨g, rfl⟩
  exact subset_convexHull ℝ _ (mem_range_self (f := fun g : Motion ↦ matchArray (c ∘ rigid g ∘ v)) g)

end Hull

/-- A radial, stationary law for the matches of `k` colors. The finite-hull
field retains joint constraints on all pairs of an entire list of sites. -/
structure Law (k : ℕ) where
  F : ℂ → ℝ
  zero : F 0 = 1
  nonneg : ∀ z, 0 ≤ F z
  le_one : ∀ z, F z ≤ 1
  unit : ∀ z, ‖z‖ = 1 → F z = 0
  radial : ∀ x y, ‖x‖ = ‖y‖ → F x = F y
  finite_hull : ∀ {n : ℕ} (v : Fin n → ℂ),
    (fun p : Fin n × Fin n ↦ F (v p.1 - v p.2)) ∈
      convexHull ℝ (range (matchArray : (Fin n → Fin k) → _))

variable {k n : ℕ}

/-- No regularity assumption on `c`, and no lower bound on `k`. -/
theorem exists_law (c : ℂ → Fin k) (hc : Proper c) : ∃ L : Law k, OrbitLimit c L.F := by
  obtain ⟨K, hK, ht, hr⟩ := invariant_array c
  let F (z : ℂ) := K (z, 0)
  have hp : pairOf F = K := by
    funext p
    simpa only [pairOf, F, transPair, sub_eq_add_neg, add_neg_cancel] using ht (-p.2) p
  have hlim : OrbitLimit c F := by
    rw [OrbitLimit, hp, ← closedConvexHull_eq_closure_convexHull]; exact hK
  refine ⟨⟨F, ?_, fun z ↦ (pair_bound c K hK (z, 0)).1, fun z ↦ (pair_bound c K hK (z, 0)).2,
    ?_, ?_, ?_⟩, hlim⟩
  · change K (0, 0) ∈ ({1} : Set ℝ)
    apply hull_coord _ _ (convex_singleton _) isClosed_singleton K hK
    rintro _ ⟨g, rfl⟩
    simp [matchArray, same]
  · intro z hz
    change K (z, 0) ∈ ({0} : Set ℝ)
    apply hull_coord _ _ (convex_singleton _) isClosed_singleton K hK
    rintro _ ⟨g, rfl⟩
    have he := hc (rigid g z) (rigid g 0) (by rwa [rigid_norm_sub, sub_zero])
    simp [matchArray, same, he]
  · intro x y hxy
    by_cases hx : x = 0
    · have hy : y = 0 := norm_eq_zero.mp (by simpa [hx] using hxy.symm)
      rw [hx, hy]
    · let u : Turn := ⟨y / x, by rw [norm_div, ← hxy, div_self (norm_ne_zero_iff.mpr hx)]⟩
      simpa [rotPair, u, F, div_mul_cancel₀ y hx] using (hr u (x, 0)).symm
  · intro n v
    exact (convexHull ℝ).monotone (copyPatterns_subset c v) (hlim.finite_copy_hull v)

/-- A chosen law from the given coloring. -/
def lawOfProper (c : ℂ → Fin k) (hc : Proper c) : Law k := (exists_law c hc).choose

theorem lawOfProper_orbitLimit (c : ℂ → Fin k) (hc : Proper c) :
    OrbitLimit c (lawOfProper c hc).F := (exists_law c hc).choose_spec

/-- Every finite restriction is realized *exactly* by finite convex averaging
of actual copies. The same motions and weights work for all pairs in the list. -/
theorem OrbitLimit.realize {c : ℂ → Fin k} {F : ℂ → ℝ} (h : OrbitLimit c F) (v : Fin n → ℂ) :
    ∃ (s : Finset Motion) (w : Motion → ℝ), (∀ g ∈ s, 0 ≤ w g) ∧ (∑ g ∈ s, w g) = 1 ∧
      ∀ i j, (∑ g ∈ s, w g * same (c (rigid g (v i))) (c (rigid g (v j)))) = F (v i - v j) := by
  have hv := h.finite_copy_hull v
  rw [copyPatterns, convexHull_range_eq_exists_affineCombination] at hv
  obtain ⟨s, w, hw, hsum, he⟩ := hv
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at he
  refine ⟨s, w, hw, hsum, fun i j ↦ ?_⟩
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matchArray, Function.comp_apply] using
    congrFun he (i, j)

/-- Finite subsets of sites, without a choice of enumeration in the interface. -/
theorem OrbitLimit.realize_finset {c : ℂ → Fin k} {F : ℂ → ℝ} (h : OrbitLimit c F) (D : Finset ℂ) :
    ∃ (s : Finset Motion) (w : Motion → ℝ), (∀ g ∈ s, 0 ≤ w g) ∧ (∑ g ∈ s, w g) = 1 ∧
      ∀ x ∈ D, ∀ y ∈ D, (∑ g ∈ s, w g * same (c (rigid g x)) (c (rigid g y))) = F (x - y) := by
  classical
  let e := Fintype.equivFin ↥D
  obtain ⟨s, w, hw, h1, hp⟩ := h.realize (fun i ↦ (e.symm i).val)
  refine ⟨s, w, hw, h1, fun x hx y hy ↦ ?_⟩
  simpa using hp (e ⟨x, hx⟩) (e ⟨y, hy⟩)

/-- A genuine convergent net of finite convex averages, indexed by finite
subsets of the plane ordered by inclusion. In fact each coordinate is
eventually exactly equal to its limit. -/
theorem OrbitLimit.tendsto_averages {c : ℂ → Fin k} {F : ℂ → ℝ} (h : OrbitLimit c F) :
    ∃ (s : Finset ℂ → Finset Motion) (w : Finset ℂ → Motion → ℝ),
      (∀ D g, g ∈ s D → 0 ≤ w D g) ∧ (∀ D, (∑ g ∈ s D, w D g) = 1) ∧
      Tendsto (fun D ↦ ∑ g ∈ s D, w D g • matchArray (c ∘ rigid g)) atTop (𝓝 (pairOf F)) := by
  choose s w hw h1 hp using h.realize_finset
  refine ⟨s, w, hw, h1, tendsto_pi_nhds.mpr ?_⟩
  rintro ⟨x, y⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_finset_mem_atTop x, eventually_finset_mem_atTop y] with D hx hy
  simpa only [pairOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matchArray,
    Function.comp_apply] using (hp D x hx y hy).symm

private def score (w : Fin n → Fin n → ℝ) : (Fin n × Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, ∑ j, (w i j) • (LinearMap.proj (i, j) : (Fin n × Fin n → ℝ) →ₗ[ℝ] ℝ)

private theorem score_apply (w : Fin n → Fin n → ℝ) (A : Fin n × Fin n → ℝ) :
    score w A = ∑ i, ∑ j, w i j * A (i, j) := by
  simp [score, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply]

/-- The scalar rounding works even for signed, nonsymmetric costs. -/
theorem Law.round_signed (L : Law k) (v : Fin n → ℂ) (w : Fin n → Fin n → ℝ) :
    ∃ d : Fin n → Fin k, (∑ i, ∑ j, w i j * (if d i = d j then 1 else 0)) ≤
      ∑ i, ∑ j, w i j * L.F (v i - v j) := by
  obtain ⟨_, ⟨d, rfl⟩, hd⟩ := ((score w).concaveOn convex_univ).exists_le_of_mem_convexHull
    (subset_univ _) (L.finite_hull v)
  exact ⟨d, by simpa only [score_apply, matchArray, same] using hd⟩

/-- Nonnegative cost interface, with no support or symmetry conditions on `w`. -/
theorem Law.round (L : Law k) (v : Fin n → ℂ) (w : Fin n → Fin n → ℝ) (_hw : ∀ i j, 0 ≤ w i j) :
    ∃ d : Fin n → Fin k, (∑ i, ∑ j, w i j * (if d i = d j then 1 else 0)) ≤
      ∑ i, ∑ j, w i j * L.F (v i - v j) := L.round_signed v w

/-- For the law constructed from `c`, the rounding word can itself be read off
one rigid copy of `c`. In particular it respects all unit edges on the sites. -/
theorem OrbitLimit.round_copy {c : ℂ → Fin k} {F : ℂ → ℝ} (h : OrbitLimit c F)
    (v : Fin n → ℂ) (w : Fin n → Fin n → ℝ) :
    ∃ g : Motion, (∑ i, ∑ j, w i j * same (c (rigid g (v i))) (c (rigid g (v j)))) ≤
      ∑ i, ∑ j, w i j * F (v i - v j) := by
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := ((score w).concaveOn convex_univ).exists_le_of_mem_convexHull
    (subset_univ _) (h.finite_copy_hull v)
  exact ⟨g, by simpa only [score_apply, matchArray, Function.comp_apply] using hg⟩

/-- Each word Gram form is a sum of squares, one square per color. -/
private theorem word_psd (d : Fin n → Fin k) (a : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * (if d i = d j then 1 else 0) := by
  let b (l : Fin k) (i : Fin n) := if d i = l then a i else 0
  have h (i j) : a i * a j * (if d i = d j then 1 else 0) = ∑ l, b l i * b l j := by
    by_cases he : d i = d j <;> simp [b, ite_mul, he]
  calc
    0 ≤ ∑ l : Fin k, (∑ i, b l i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    _ = _ := by
      simp_rw [h, pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- Positive semidefiniteness with arbitrary signed real coefficients (GNS). -/
theorem Law.psd (L : Law k) (v : Fin n → ℂ) (a : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * L.F (v i - v j) := by
  obtain ⟨d, hd⟩ := L.round_signed v (fun i j ↦ a i * a j)
  exact (word_psd d a).trans hd

/-- Finite type version, with no prescribed enumeration. -/
theorem Law.psd_fintype {ι : Type*} [Fintype ι] (L : Law k) (v : ι → ℂ) (a : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * L.F (v i - v j) := by
  let e := (Fintype.equivFin ι).symm
  let Q (i j : ι) := a i * a j * L.F (v i - v j)
  calc
    0 ≤ ∑ i, ∑ j, Q (e i) (e j) := L.psd (v ∘ e) (a ∘ e)
    _ = _ := by
      simp_rw [e.sum_comp (Q _), e.sum_comp (fun i ↦ ∑ j, Q i j)]
      rfl

theorem Law.psd_finset {ι : Type*} (L : Law k) (s : Finset ι) (v : ι → ℂ) (a : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * L.F (v i - v j) := by
  let Q (i j : ι) := a i * a j * L.F (v i - v j)
  calc
    0 ≤ ∑ i : s, ∑ j : s, Q i j := L.psd_fintype (fun i : s ↦ v i) (fun i : s ↦ a i)
    _ = _ := by
      simp_rw [Finset.sum_coe_sort s (Q _), Finset.sum_coe_sort s (fun i ↦ ∑ j ∈ s, Q i j)]
      rfl

/-- Ready to apply to finitely supported vectors on the discrete plane. -/
theorem Law.psd_finsupp (L : Law k) (a : ℂ →₀ ℝ) :
    0 ≤ a.sum (fun x b ↦ a.sum (fun y d ↦ b * d * L.F (x - y))) :=
  L.psd_finset a.support id a

/-- The pair array is unchanged under simultaneous rigid motion of both sites. -/
theorem Law.rigid_invariant (L : Law k) (g : Motion) (x y : ℂ) :
    L.F (rigid g x - rigid g y) = L.F (x - y) := L.radial _ _ (rigid_norm_sub g x y)

theorem Law.even (L : Law k) (z : ℂ) : L.F (-z) = L.F z := L.radial _ _ (norm_neg z)

/-- Matrix form of the GNS input, including symmetry. -/
theorem Law.gram_psd (L : Law k) (v : Fin n → ℂ) :
    (Matrix.of (fun i j ↦ L.F (v i - v j))).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simpa using L.radial (v j - v i) (v i - v j) (norm_sub_rev _ _)
  · intro a
    simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc] using
      L.psd v a

end HNMean

end

section

/-! Finite kernel of the midpoint fourth-moment argument in REPORT.md.
The real Hilbert space in the application is the underlying real space of
complex `L²`; `w (i,j)` is the pointwise product `X_i X_j`.
No assertion on the chromatic number is used or made here. -/
namespace HNSpectral
open Finset
open scoped BigOperators RealInnerProductSpace

private theorem one_block {A H : Type*} [DecidableEq A]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : Finset A) (w : A → H) (mate : A → A) (e : ℝ) (he : 0 ≤ e)
    (h1 : ∀ i ∈ s, ‖w i‖ ≤ 1)
    (h : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → j ≠ mate i → inner ℝ (w i) (w j) ≤ e) :
    ‖∑ i ∈ s, w i‖ ^ 2 ≤ (s.card : ℝ) * (2 + s.card * e) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]
  have row (i) (hi : i ∈ s) :
      ∑ j ∈ s, inner ℝ (w i) (w j) ≤ 2 + s.card * e := by
    calc
      _ ≤ ∑ j ∈ s, (((if j = i then 1 else 0) + (if j = mate i then 1 else 0)) + e) := by
        apply sum_le_sum
        intro j hj
        have hn : inner ℝ (w i) (w j) ≤ 1 := calc
          _ ≤ ‖w i‖ * ‖w j‖ := real_inner_le_norm ..
          _ ≤ 1 * 1 := mul_le_mul (h1 _ hi) (h1 _ hj) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul _
        by_cases ha : j = i <;> by_cases hb : j = mate i
        · simp only [if_pos ha, if_pos hb]; linarith
        · simp only [if_pos ha, if_neg hb]; linarith
        · simp only [if_neg ha, if_pos hb]; linarith
        · simpa [ha,hb] using (h i hi j hj ha hb)
      _ ≤ _ := by
        by_cases hm : mate i ∈ s
        · norm_num [sum_add_distrib,hi,hm]
        · simp [sum_add_distrib,hi,hm]
  simpa [mul_add] using (sum_le_sum row)

/-- Norm-squared bound on the sum over all ordered pairs, requiring small
real inner products only for pairs with the same index sum and up to swap.
The harmless `2*N` instead of `2*N-1` includes an empty block. -/
theorem midpointGram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (w : Fin N × Fin N → H) (e : ℝ) (he : 0 ≤ e)
    (h1 : ∀ p, ‖w p‖ ≤ 1)
    (h : ∀ p q : Fin N × Fin N, p.1.val + p.2.val = q.1.val + q.2.val →
      q ≠ p → q ≠ p.swap → inner ℝ (w p) (w q) ≤ e) :
    ‖∑ p, w p‖ ^ 2 ≤ (2 * (N : ℝ)) * N ^ 2 * (2 + N * e) := by
  classical
  let tag (p : Fin N × Fin N) : Fin (2*N) := ⟨p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  let b (k : Fin (2*N)) := univ.filter (fun p => tag p = k)
  have bk (k : Fin (2*N)) : (b k).card ≤ N := by
    have hj : Set.InjOn Prod.fst (↑(b k) : Set (Fin N × Fin N)) := by
      intro p hp q hq hh
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      have hv := congrArg Fin.val (hp'.trans hq'.symm)
      change p.1.val + p.2.val = q.1.val + q.2.val at hv
      exact Prod.ext hh <| Fin.ext (by have := congrArg Fin.val hh; omega)
    simpa using (card_le_card_of_injOn (s := b k) (t := (univ : Finset (Fin N))) Prod.fst (by simp) hj)
  have hblock (k : Fin (2*N)) :
      ‖∑ p ∈ b k, w p‖ ^ 2 ≤ ((b k).card : ℝ) * (2 + N * e) := by
    apply (one_block (b k) w Prod.swap e he (fun i _ => h1 i) ?_).trans
    · gcongr; exact_mod_cast bk k
    · intro i hi j hj hne hns
      exact h i j (congrArg Fin.val ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)) hne hns
  have total : (∑ k, ((b k).card : ℝ)) = (N : ℝ)^2 := by
    have hn := sum_fiberwise (univ : Finset (Fin N × Fin N)) tag (fun _ => (1 : ℝ))
    simpa [b, pow_two] using hn
  let B (k : Fin (2*N)) := ∑ p ∈ b k, w p
  have hs : ∑ k, B k = ∑ p, w p := sum_fiberwise univ tag w
  rw [← hs]
  calc
    ‖∑ k, B k‖ ^ 2 ≤ (∑ k, ‖B k‖)^2 := by gcongr; exact norm_sum_le ..
    _ ≤ (Fintype.card (Fin (2*N)) : ℝ) * ∑ k, ‖B k‖^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (Fintype.card (Fin (2*N)) : ℝ) * ∑ k, (b k).card * (2 + (N : ℝ) * e) := by
      gcongr with k; exact hblock k
    _ = _ := by rw [← sum_mul,total]; simp [mul_assoc]

/-- Center and gap distinguish unordered index pairs. -/
theorem centerGap {i j p q : ℤ} (h : i+j=p+q) (h' : |i-j|=|p-q|) :
    (i=p ∧ j=q) ∨ (i=q ∧ j=p) := by
  rw [abs_eq_abs] at h'
  rcases h' with h'|h'
  · left; constructor <;> omega
  · right; constructor <;> omega

variable {K : Type*} [Field K] [CharZero K]

/-- Polynomial certificate for every symmetric power, no parity restriction. -/
theorem chebSymm (u : K) (hu : u ≠ 0) (n : ℕ) :
    2 * (Polynomial.Chebyshev.T K n).eval ((u+u⁻¹)/2) = u^n + (u⁻¹)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one => simp; ring
  | more n hn hm =>
    push_cast at *
    rw [Polynomial.Chebyshev.T_add_two]
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    calc
      _ = (u+u⁻¹) * (2 * (Polynomial.Chebyshev.T K ((n:ℤ)+1)).eval ((u+u⁻¹)/2)) -
          2 * (Polynomial.Chebyshev.T K n).eval ((u+u⁻¹)/2) := by ring
      _ = _ := by
        rw [hn,hm]; simp only [pow_succ]
        field_simp [hu]; ring

omit [CharZero K] in
/-- Powers from a common center index have exactly the common unit factor. -/
theorem midpointFactor (u : K) (hu : u ≠ 0) (i j : ℤ) :
    u^(2*i) + u^(2*j) = u^(i+j) * (u^(i-j) + u^(j-i)) := by
  simp only [mul_add, ← zpow_add₀ hu]
  congr 1 <;> congr 1 <;> ring

/-- All required Chebyshev differences are nonconstant, including a zero gap. -/
theorem gapDegree {n m : ℕ} (h : m < n) :
    (Polynomial.Chebyshev.T K n - Polynomial.Chebyshev.T K m).natDegree = n := by
  have hh : (Polynomial.Chebyshev.T K m).natDegree < (Polynomial.Chebyshev.T K n).natDegree := by
    simpa [Polynomial.Chebyshev.natDegree_T] using h
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hh,Polynomial.Chebyshev.natDegree_T]; rfl

/-- The fourth-moment form of Cauchy--Schwarz uses only a positive-definite
Gram model, not the measure space providing it. -/
theorem gramFourth {G H A : Type*} [AddCommGroup G] [Fintype A]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (w : G → H) (f : G → ℝ)
    (gram : ∀ x y, inner ℝ (w x) (w y) = f (x-y)) (h1 : ‖w 0‖ ≤ 1) (x : A → G) :
    (∑ i, f (x i))^4 ≤ ‖∑ p : A × A, w (x p.1 + x p.2)‖^2 := by
  classical
  rw [Fintype.sum_prod_type]; dsimp only
  have cs (v : H) : (inner ℝ v (w 0))^2 ≤ ‖v‖^2 := by
    have ha : |inner ℝ v (w 0)| ≤ ‖v‖ :=
      (abs_real_inner_le_norm ..).trans ((mul_le_mul_of_nonneg_left h1 (norm_nonneg v)).trans_eq (mul_one _))
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 ha
  have hfirst : (∑ i, f (x i))^2 ≤ ‖∑ i, w (x i)‖^2 := by simpa [sum_inner,gram] using cs (∑ i, w (x i))
  have hsecond : (‖∑ i, w (x i)‖^2)^2 ≤ ‖∑ i, ∑ j, w (x i-x j)‖^2 := by
    have hh : ‖∑ i, w (x i)‖^2 = ∑ i, ∑ j, f (x i-x j) := by
      rw [← real_inner_self_eq_norm_sq,sum_inner]; simp_rw [inner_sum,gram]
    rw [hh]
    simpa [sum_inner,gram] using cs (∑ i, ∑ j, w (x i-x j))
  have perm : ‖∑ i, ∑ j, w (x i-x j)‖^2 = ‖∑ i, ∑ j, w (x i+x j)‖^2 := by
    simp_rw [← real_inner_self_eq_norm_sq,sum_inner,inner_sum,gram]
    apply sum_congr rfl; intro i _
    have eqn (j k l : A) : x i-x j-(x k-x l) = x i+x l-(x j+x k) := by abel
    simp_rw [eqn]
    trans ∑ j, ∑ l, ∑ k, f (x i+x l-(x j+x k))
    · apply sum_congr rfl; intro j _; exact sum_comm
    · exact sum_comm
  calc
    _ = ((∑ i, f (x i))^2)^2 := by ring
    _ ≤ (‖∑ i, w (x i)‖^2)^2 := by gcongr
    _ ≤ _ := hsecond.trans_eq perm

private theorem chebInt (u : K) (hu : u ≠ 0) (n : ℤ) :
    2 * (Polynomial.Chebyshev.T K n).eval ((u+u⁻¹)/2) = u^n + u^(-n) := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · simpa [inv_pow] using chebSymm u hu n
  · simpa [inv_pow,Polynomial.Chebyshev.T_neg,add_comm] using chebSymm u hu n

/-- The full finite midpoint Fourier inequality. `u` is an exact rotation
in the application. Bounding signed polynomial gaps suffices since the Gram
kernel is real. This version uses ordered gaps in `small`. -/
theorem midpointFourier {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y : K → H) (f : K → ℝ) (hY : ∀ x, ‖Y x‖ ≤ 1)
    (gram : ∀ x y, inner ℝ (Y x) (Y y) = f (x-y))
    (r u : K) (hu : u ≠ 0) (rot : ∀ x, f (u*x) = f x)
    (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (small : ∀ a b : ℕ, a < N → b < N → a ≠ b →
      f (2*r*((Polynomial.Chebyshev.T K a).eval ((u+u⁻¹)/2) -
              (Polynomial.Chebyshev.T K b).eval ((u+u⁻¹)/2))) ≤ e) :
    ((N:ℝ)*f r)^4 ≤ (2*(N:ℝ))*N^2*(2+N*e) := by
  let x (j : Fin N) := r * u^(2*j.val)
  let sumidx (p : Fin N × Fin N) := p.1.val+p.2.val
  let diff (p : Fin N × Fin N) : ℤ := (p.1.val : ℤ)-p.2.val
  let ch (n : ℕ) := (Polynomial.Chebyshev.T K n).eval ((u+u⁻¹)/2)
  have rpt (n : ℕ) (a : K) : f (u^n * a) = f a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc,rot,ih]
  have fac (p : Fin N × Fin N) : x p.1 + x p.2 = u^(sumidx p)*(2*r*ch (diff p).natAbs) := by
    have hp := midpointFactor u hu (p.1.val:ℤ) (p.2.val:ℤ)
    have neg' : (p.2.val:ℤ)-p.1.val = -diff p := by dsimp [diff]; abel
    rw [neg'] at hp
    change _ = _ * (u^(diff p)+u^(-diff p)) at hp
    rw [← chebInt u hu (diff p)] at hp
    have co (a : ℕ) : (2:ℤ)*(a:ℤ) = ((2*a : ℕ):ℤ) := by push_cast; rfl
    simp only [co,zpow_natCast,← Nat.cast_add] at hp
    dsimp [x,ch,sumidx]; rw [← mul_add,hp,Polynomial.Chebyshev.T_natAbs]; ring
  have ltN (p : Fin N × Fin N) : (diff p).natAbs < N := by
    have h := Int.natCast_natAbs (diff p)
    have ha := p.1.isLt; have hb := p.2.isLt
    dsimp [diff] at *; omega
  have H := midpointGram N (fun p => Y (x p.1 + x p.2)) e he (fun _ => hY _) (by
    intro p q hk hne hns
    have hdeg : (diff p).natAbs ≠ (diff q).natAbs := by
      intro bad
      have hh : |diff p| = |diff q| := by simpa only [Int.natCast_natAbs] using congrArg (fun a : ℕ => (a:ℤ)) bad
      have hk' : (p.1.val:ℤ)+p.2.val = (q.1.val:ℤ)+q.2.val := by exact_mod_cast hk
      rcases centerGap hk' hh with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      · apply hns; apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
    change inner ℝ (Y (x p.1+x p.2)) (Y (x q.1+x q.2)) ≤ e
    rw [gram,fac p,fac q,show sumidx p = sumidx q from hk,← mul_sub,rpt,← mul_sub]
    exact small _ _ (ltN p) (ltN q) hdeg)
  have hfx (i : Fin N) : f (x i) = f r := by simpa [x,mul_comm] using rpt (2*i.val) r
  simpa only [hfx,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using (gramFourth Y f gram (hY 0) x).trans H

end HNSpectral

end

section
/-! Local linear escape implies simultaneous polynomial escape. The function
g in the spectral application is `t ↦ |σhat(r*t)|²`; W consists of the
character evaluations in the real Hilbert space underlying `L²(σ*σ̃)`.
The parameter field here is the real-closed subfield, with its usual norm. -/
namespace HNSpectral
open Polynomial Finset
open scoped BigOperators

section Algebra
variable {K : Type*} [Field K] [CharZero K]

/-- Exact degree of a difference of distinct shifts, including affine input. -/
theorem shiftDegree (p : K[X]) {n : ℕ} (hp : p.natDegree = n+1) {a b : K} (hab : a ≠ b) :
    (p.taylor a - p.taylor b).natDegree = n := by
  have hdeg : (hasseDeriv n p).natDegree = 1 := by simp [natDegree_hasseDeriv,hp]
  have hnz : (hasseDeriv n p).coeff 1 ≠ 0 := by
    rw [← hdeg,coeff_natDegree,leadingCoeff_ne_zero]
    intro hz; simp [hz] at hdeg
  have inj : Function.Injective (fun x => (hasseDeriv n p).eval x) := by
    intro x y hxy
    have heq := eq_X_add_C_of_natDegree_le_one hdeg.le
    conv at hxy => lhs; rw [heq]
    conv at hxy => rhs; rw [heq]
    simpa [hnz] using hxy
  have hn : (p.taylor a - p.taylor b).coeff n ≠ 0 := by
    rw [coeff_sub,taylor_coeff,taylor_coeff]; exact sub_ne_zero.mpr (inj.ne hab)
  have hl : n ≤ (p.taylor a - p.taylor b).natDegree := le_natDegree_of_ne_zero hn
  have p0 : p ≠ 0 := by rintro rfl; simp at hp
  have d0 : p.taylor a - p.taylor b ≠ 0 := by intro hz; simp [hz] at hn
  have hu := degree_sub_lt_left (p := p.taylor a) (q := p.taylor b) (by simp) (by simpa) (by simp)
  rw [degree_eq_natDegree d0,degree_taylor,degree_eq_natDegree p0,hp] at hu
  exact le_antisymm (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hu)) hl

omit [CharZero K] in
private theorem affineDiff (p : K[X]) (hp : p.natDegree = 1) (x a b h : K) :
    p.eval (x+a*h) - p.eval (x+b*h) = p.leadingCoeff*(a-b)*h := by
  have hl : p.leadingCoeff = p.coeff 1 := by rw [← hp, coeff_natDegree]
  nth_rw 1 [eq_X_add_C_of_natDegree_le_one hp.le]
  conv_lhs => rhs; rw [eq_X_add_C_of_natDegree_le_one hp.le]
  simp only [eval_add,eval_mul,eval_C,eval_X,hl]; ring
end Algebra

section Gram
variable {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In each row the Gram off-diagonal is at most `1/M`. A single column
makes all nonnegative test coefficients small. `L` is a chosen large
integer and the number of columns is `M = L^2`. -/
private theorem commonColumn (s : Finset A) (L : ℕ) (hL : 0 < L)
    (w : A → Fin (L^2) → H) (v : H) (hv : ‖v‖ ≤ 1) (ε : ℝ)
    (large : 2 * (s.card : ℝ) < L * ε)
    (h1 : ∀ a ∈ s, ∀ i, ‖w a i‖ ≤ 1)
    (h0 : ∀ a ∈ s, ∀ i, 0 ≤ inner ℝ (w a i) v)
    (h : ∀ a ∈ s, ∀ i j, i ≠ j → inner ℝ (w a i) (w a j) ≤ 1 / (L:ℝ)^2) :
    ∃ i, ∀ a ∈ s, inner ℝ (w a i) v < ε := by
  classical
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  have hL0 : (L:ℝ) ≠ 0 := hLr.ne'
  have row (a) (ha : a ∈ s) (i) : ∑ j, inner ℝ (w a i) (w a j) ≤ 2 := by
    calc
      _ ≤ ∑ j : Fin (L^2), ((if j=i then 1 else 0) + 1 / (L:ℝ)^2) := by
        apply sum_le_sum; intro j _
        by_cases heq : i = j
        · subst j; rw [if_pos rfl,real_inner_self_eq_norm_sq]; nlinarith [h1 a ha i,norm_nonneg (w a i),sq_nonneg (1-‖w a i‖),one_div_pos.mpr (sq_pos_of_pos hLr)]
        · simpa [Ne.symm heq] using h a ha i j heq
      _ = 2 := by simp [sum_add_distrib, hL0]; ring
  have row' (a) (ha : a ∈ s) : ∑ i, inner ℝ (w a i) v ≤ 2 * L := by
    rw [← sum_inner]
    have hn : ‖∑ i, w a i‖^2 ≤ 2 * (L:ℝ)^2 := by
      rw [← real_inner_self_eq_norm_sq,sum_inner]; simp_rw [inner_sum]
      simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => row a ha i)
    calc
      _ ≤ ‖∑ i, w a i‖ * ‖v‖ := real_inner_le_norm ..
      _ ≤ ‖∑ i, w a i‖ * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; nlinarith [sq_nonneg (L:ℝ)]
  by_contra! hf
  have col (i : Fin (L^2)) : ε ≤ ∑ a ∈ s, inner ℝ (w a i) v := by
    obtain ⟨a,ha,hge⟩ := hf i
    exact hge.trans (single_le_sum (fun b hb => h0 b hb i) ha)
  have hh := sum_le_sum (s := univ) (fun i _ => col i)
  rw [sum_comm] at hh
  have hh' := hh.trans (sum_le_sum row')
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at hh'
  nlinarith [mul_lt_mul_of_pos_left large hLr]
end Gram

/-- Simultaneous polynomial escape from a local linear escape hypothesis
and a Hilbert model for the *nonnegative* Fourier coefficients `g`.
No convergence theorem for polynomial ergodic averages is assumed. -/
theorem polynomialEscape {K H : Type*} [NormedField K] [CharZero K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : K → ℝ) (g0 : ∀ t, 0 ≤ g t) (W : K → H) (hW : ∀ x, ‖W x‖ ≤ 1)
    (gram : ∀ x y, inner ℝ (W x) (W y) = g (x-y))
    (line : ∀ (b : Finset K), (∀ a ∈ b, a ≠ 0) → ∀ δ > (0:ℝ), ∀ η > (0:ℝ),
       ∃ h : K, h ≠ 0 ∧ ‖h‖ < δ ∧ ∀ a ∈ b, g (a*h) < η)
    (P : Finset K[X]) (hP : ∀ p ∈ P, 0 < p.natDegree) (δ ε : ℝ) (hd : 0 < δ) (he : 0 < ε) :
    ∃ t : K, ‖t‖ < δ ∧ ∀ p ∈ P, g (p.eval t) < ε := by
  classical
  suffices ind : ∀ d : ℕ, ∀ s : Finset K[X], (∀ p ∈ s, 0 < p.natDegree ∧ p.natDegree ≤ d) →
      ∀ δ > (0:ℝ), ∀ ε > (0:ℝ), ∃ t : K, ‖t‖ < δ ∧ ∀ p ∈ s, g (p.eval t) < ε by
    exact ind (P.sup Polynomial.natDegree) P (fun p hp => ⟨hP p hp,le_sup hp⟩) δ hd ε he
  intro d
  induction d with
  | zero =>
    intro s hs δ hd ε _
    exact ⟨0,by simpa,fun p hp => by have := hs p hp; omega⟩
  | succ d ih =>
    intro s hs δ hd ε he
    obtain ⟨L,hLg⟩ := exists_nat_gt (max 0 (2 * (s.card:ℝ) / ε))
    have hLr : (0:ℝ) < L := (le_max_left ..).trans_lt hLg
    have hL : 0 < L := by exact_mod_cast hLr
    have large : 2*(s.card:ℝ) < L*ε := (div_lt_iff₀ he).1 ((le_max_right ..).trans_lt hLg)
    let A : Finset (Fin (L^2) × Fin (L^2)) := univ.filter (fun ij => ij.1 ≠ ij.2)
    let b (p : K[X]) (ij : Fin (L^2) × Fin (L^2)) : K := p.leadingCoeff * ((ij.1.val:K) - ij.2.val)
    let B := s.biUnion (fun p => A.image (b p))
    have hB : ∀ a ∈ B, a ≠ 0 := by
      intro a ha
      obtain ⟨p,hp,ha⟩ := mem_biUnion.mp ha
      obtain ⟨ij,hij,rfl⟩ := mem_image.mp ha
      have pp : p ≠ 0 := by intro hp0; simpa [hp0] using (hs p hp).1
      apply mul_ne_zero (leadingCoeff_ne_zero.mpr pp) (sub_ne_zero.mpr ?_)
      intro h'; exact (mem_filter.mp hij).2 (Fin.ext (Nat.cast_inj.mp h'))
    let η := 1 / (L:ℝ)^2
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨h,hnz,hh,hlin⟩ := line B hB ((δ/2)/((L:ℝ)^2+1)) (by positivity) η hη
    let shift (i : Fin (L^2)) : K := (i.val : K) * h
    have hsh (i : Fin (L^2)) : ‖shift i‖ < δ/2 := by
      have c : (i.val:ℝ) < (L:ℝ)^2 := by exact_mod_cast i.isLt
      calc
        ‖shift i‖ ≤ i.val * ‖h‖ := by simpa only [shift,nsmul_eq_mul] using (norm_nsmul_le (a := h) (n := i.val))
        _ ≤ ((L:ℝ)^2+1)*‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < _ := by simpa [mul_comm] using (lt_div_iff₀ (by positivity : (0:ℝ) < (L:ℝ)^2+1)).1 hh
    let diff (p : K[X]) (ij : Fin (L^2) × Fin (L^2)) := p.taylor (shift ij.1) - p.taylor (shift ij.2)
    let R := (s.filter fun p => 1 < p.natDegree).biUnion (fun p => A.image (diff p))
    have hR : ∀ q ∈ R, 0 < q.natDegree ∧ q.natDegree ≤ d := by
      intro q hq
      obtain ⟨p,hp,hq⟩ := mem_biUnion.mp hq
      obtain ⟨ij,hij,rfl⟩ := mem_image.mp hq
      obtain ⟨hps,hpd⟩ := mem_filter.mp hp
      have hneq : shift ij.1 ≠ shift ij.2 := by
        intro hh'; exact (mem_filter.mp hij).2 (Fin.ext (Nat.cast_inj.mp (mul_left_injective₀ hnz hh')))
      have heq := shiftDegree (n := p.natDegree - 1) p (by omega) hneq
      change 0 < (p.taylor (shift ij.1)-p.taylor (shift ij.2)).natDegree ∧ _
      simp only [diff,heq]; have := (hs p hps).2; omega
    obtain ⟨x,hx,hq⟩ := ih R hR (δ/2) (half_pos hd) η hη
    let w (p : K[X]) (i : Fin (L^2)) := W (p.eval (x+shift i))
    have hgr (p) (hp : p ∈ s) (i j : Fin (L^2)) (hij : i ≠ j) : inner ℝ (w p i) (w p j) ≤ η := by
      have ij : (i,j) ∈ A := mem_filter.mpr ⟨mem_univ _,hij⟩
      rw [show inner ℝ (w p i) (w p j) = _ from gram _ _]
      by_cases hpd : 1 < p.natDegree
      · have mem : diff p (i,j) ∈ R := mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,hpd⟩,mem_image_of_mem _ ij⟩
        simpa only [diff,eval_sub,taylor_eval] using (hq _ mem).le
      · have heq : p.natDegree = 1 := by have := (hs p hp).1; omega
        rw [show p.eval (x+shift i) - p.eval (x+shift j) = b p (i,j)*h from affineDiff p heq x _ _ h]
        exact (hlin _ (mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ ij⟩)).le
    obtain ⟨i,hi⟩ := commonColumn s L hL w (W 0) (hW 0) ε large (fun p _ i => hW _)
      (fun p _ i => by simp only [w,gram,sub_zero]; exact g0 _) hgr
    refine ⟨x+shift i,(norm_add_le ..).trans_lt (by linarith [hsh i]),?_⟩
    intro p hp; simpa only [w,gram,sub_zero] using hi p hp

end HNSpectral

end

section

/-! The entire entropy-replacing implication in one theorem, at a fixed
radius r. Its Hilbert models Y,W are respectively the character evaluations
for σ and σ*σ̃ (W restricted to the line rK). `circle` only asks for the
exact rotation with the prescribed real half-trace and invariance under it.
`line` is the local simultaneous linear escape statement, for squared
coefficients. No Haar-or-zero-entropy alternative is a hypothesis. -/
namespace HNSpectral
open Polynomial Finset
open scoped BigOperators

theorem escapeKills {K E H H' : Type*} [NormedField K] [CharZero K] [Field E] [CharZero E]
    [Algebra K E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (f : E → ℝ) (r : E) (Y : E → H) (W : K → H')
    (hY : ∀ x, ‖Y x‖ ≤ 1) (hW : ∀ t, ‖W t‖ ≤ 1)
    (gram : ∀ x y, inner ℝ (Y x) (Y y) = f (x-y))
    (gramSq : ∀ x y, inner ℝ (W x) (W y) = (f (r * algebraMap K E (x-y)))^2)
    (circle : ∀ h : K, ‖h‖ < 1 → ∃ u : E, u ≠ 0 ∧ (u+u⁻¹)/2 = algebraMap K E h ∧
      ∀ x, f (u*x) = f x)
    (line : ∀ b : Finset K, (∀ a ∈ b, a ≠ 0) → ∀ δ > (0:ℝ), ∀ η > (0:ℝ),
      ∃ h : K, h ≠ 0 ∧ ‖h‖ < δ ∧ ∀ a ∈ b, (f (r * algebraMap K E (a*h)))^2 < η) :
    f r = 0 := by
  classical
  by_contra hfr
  have hp : 0 < (f r)^4 := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (6/(f r)^4))
  have hNr : (0:ℝ) < N := (le_max_left ..).trans_lt hN
  have large : 6 < (N:ℝ)*(f r)^4 := (div_lt_iff₀ hp).1 ((le_max_right ..).trans_lt hN)
  let e := 1/(N:ℝ)
  have he : 0 < e := one_div_pos.mpr hNr
  let pair := ((range N) ×ˢ (range N)).filter (fun p : ℕ × ℕ => p.1 ≠ p.2)
  let P (p : ℕ × ℕ) : K[X] := C 2 * (Chebyshev.T K p.1 - Chebyshev.T K p.2)
  have deg : ∀ q ∈ pair.image P, 0 < q.natDegree := by
    rintro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    have hne := (mem_filter.mp hp).2
    change p.1 ≠ p.2 at hne
    change 0 < (C 2 * (Chebyshev.T K p.1 - Chebyshev.T K p.2)).natDegree
    rw [natDegree_C_mul (by norm_num : (2:K) ≠ 0)]
    rcases lt_or_gt_of_ne hne with hh|hh
    · rw [← neg_sub (Chebyshev.T K p.2) (Chebyshev.T K p.1),natDegree_neg,gapDegree hh]; omega
    · rw [gapDegree hh]; omega
  obtain ⟨h,hh,good⟩ := polynomialEscape (fun t => (f (r*algebraMap K E t))^2)
    (fun _ => sq_nonneg _) W hW gramSq line (pair.image P) deg 1 (e^2) zero_lt_one (sq_pos_of_pos he)
  obtain ⟨u,hu,hte,rot⟩ := circle h hh
  have sm (a b : ℕ) (ha : a < N) (hb : b < N) (hab : a ≠ b) :
      f (2*r*((Chebyshev.T E a).eval ((u+u⁻¹)/2)-(Chebyshev.T E b).eval ((u+u⁻¹)/2))) ≤ e := by
    have hv := good (P (a,b)) (mem_image_of_mem _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr hb⟩,hab⟩))
    simp only [P,eval_mul,eval_ofNat,eval_sub,map_mul,map_ofNat,map_sub,Chebyshev.algebraMap_eval_T] at hv
    rw [hte]
    rw [show ∀ z : E, r*(2*z) = 2*r*z by intro z; ring] at hv
    exact (le_abs_self _).trans ((sq_lt_sq₀ (abs_nonneg _) he.le).1 (by simpa only [sq_abs] using hv)).le
  have bound := midpointFourier Y f hY gram r u hu rot N e he.le sm
  have a3 : 2+(N:ℝ)*e = 3 := by simp [e,hNr.ne']; norm_num
  rw [a3,mul_pow] at bound
  nlinarith only [bound,mul_lt_mul_of_pos_left large (pow_pos hNr 3)]

end HNSpectral

end

section

/-!
# Norm-compact small shifts and a minimum weak cluster point

No continuity or measurability in the parameter of `A` is assumed.  Working with
one orbit (which can also be a finite Hilbert direct sum of orbits) avoids the
need to construct a whole compact semigroup of operators.
-/
namespace HNEscape
open Set Filter Topology
noncomputable section

structure EuclideanRep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  T : ℂ → H ≃ₗᵢ[ℝ] H
  T_zero : ∀ w, T 0 w = w
  T_add : ∀ x y w, T (x+y) w = T x (T y w)
  rot : Circle → H ≃ₗᵢ[ℝ] H
  intertwine : ∀ (u : Circle) z w, rot u (T z w) = T ((u:ℂ)*z) (rot u w)

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G]

/-- Vectors whose orbit along every infinitesimal ultrafilter has a norm limit. -/
def core (A : G → H ≃ₗᵢ[ℝ] H) : Submodule ℝ H where
  carrier := {v | ∀ U : Ultrafilter G, (U : Filter G) ≤ 𝓝 0 → ∃ w, Tendsto (fun g => A g v) U (𝓝 w)}
  zero_mem' := by intro U _; exact ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy U hU
    obtain ⟨a,ha⟩ := hx U hU
    obtain ⟨b,hb⟩ := hy U hU
    exact ⟨a+b, by simpa only [map_add] using ha.add hb⟩
  smul_mem' := by
    intro c x hx U hU
    obtain ⟨a,ha⟩ := hx U hU
    exact ⟨c • a, by simpa only [map_smul] using ha.const_smul c⟩

lemma core_limit {A : G → H ≃ₗᵢ[ℝ] H} {v : H} (hv : v ∈ core A)
    {J : Type*} (U : Ultrafilter J) {f : J → G} (hf : Tendsto f U (𝓝 0)) :
    ∃ w, Tendsto (fun j => A (f j) v) U (𝓝 w) := by
  obtain ⟨w,hw⟩ := hv (U.map f) hf
  exact ⟨w,hw.comp (show Tendsto f U (U.map f) from tendsto_map)⟩

lemma core_map {A : G → H ≃ₗᵢ[ℝ] H} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {J : Type*} [NormedAddCommGroup J] {D : J → K ≃ₗᵢ[ℝ] K} (F : H → K) (hF : Continuous F)
    (f : J → G) (hf : Tendsto f (𝓝 0) (𝓝 0)) (h : ∀ j w, D j (F w) = F (A (f j) w))
    {v : H} (hv : v ∈ core A) : F v ∈ core D := by
  intro U hU
  obtain ⟨w,hw⟩ := core_limit hv U (hf.mono_left hU)
  exact ⟨F w,by simpa only [h,Function.comp_def] using hF.continuousAt.tendsto.comp hw⟩

variable [CompleteSpace H]

instance core_isClosed (A : G → H ≃ₗᵢ[ℝ] H) : IsClosed (core A : Set H) := by
  apply closure_subset_iff_isClosed.mp
  intro x hx U hU
  apply cauchy_iff_exists_le_nhds.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx (ε/5) (by positivity)
  obtain ⟨w,hw⟩ := hy U hU
  let s := {t : G | dist (A t y) w < ε/5}
  have hs : s ∈ U := Metric.tendsto_nhds.mp hw _ (by positivity)
  refine ⟨(fun t => A t x) '' s, image_mem_map hs, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j,hj,rfl⟩
  change dist (A i y) w < _ at hi
  change dist (A j y) w < _ at hj
  have h1 := dist_triangle (A i x) (A i y) w
  have h2 := dist_triangle (A j x) (A j y) w
  rw [(A i).dist_map] at h1
  rw [(A j).dist_map] at h2
  linarith [dist_triangle_right (A i x) (A j x) w]

instance core_complete (A : G → H ≃ₗᵢ[ℝ] H) : CompleteSpace (core A) :=
  IsClosed.completeSpace_coe

/-- Weak coordinates of a vector, using real Riesz duality. -/
def weakVec (v : H) : WeakDual ℝ H := (InnerProductSpace.toDual ℝ H v).toWeakDual

lemma weakVec_apply (v w : H) : weakVec v w = inner ℝ v w := rfl

lemma weakVec_norm (v : H) : ‖(weakVec v).toStrongDual‖ = ‖v‖ :=
  (InnerProductSpace.toDual ℝ H).norm_map v

lemma weakVec_surj : Function.Surjective (weakVec : H → WeakDual ℝ H) :=
  StrongDual.toWeakDual.surjective.comp (InnerProductSpace.toDual ℝ H).surjective

private def weakIso (a : H ≃ₗᵢ[ℝ] H) (d : WeakDual ℝ H) : WeakDual ℝ H :=
  StrongDual.toWeakDual (d.toStrongDual.comp a.symm.toContinuousLinearEquiv.toContinuousLinearMap)

omit [CompleteSpace H] in
private lemma weakIso_cont (a : H ≃ₗᵢ[ℝ] H) : Continuous (weakIso a) :=
  WeakDual.continuous_of_continuous_eval fun y => WeakDual.eval_continuous (a.symm y)

private lemma weakIso_vec (a : H ≃ₗᵢ[ℝ] H) (v : H) : weakIso a (weakVec v) = weakVec (a v) := by
  apply DFunLike.ext
  intro y
  change inner ℝ v (a.symm y) = inner ℝ (a v) y
  simpa using (a.inner_map_map v (a.symm y)).symm

private def clust (A : G → H ≃ₗᵢ[ℝ] H) (v : H) : Set (WeakDual ℝ H) :=
  {d | MapClusterPt d (𝓝 0) (fun g => weakVec (A g v))}

private lemma clust_iff {A : G → H ≃ₗᵢ[ℝ] H} {v : H} {d : WeakDual ℝ H} :
    d ∈ clust A v ↔ ∀ r > (0:ℝ), d ∈ closure ((fun g => weakVec (A g v)) '' Metric.ball 0 r) :=
  ((Metric.nhds_basis_ball (x := (0:G))).map _).clusterPt_iff_forall_mem_closure

/-- The small weak cluster relation is transitive, by separate continuity of an
individual isometry and the half-radius argument. -/
private lemma clust_trans {A : G → H ≃ₗᵢ[ℝ] H} (hadd : ∀ g h w, A (g+h) w = A g (A h w))
    {v w : H} (hw : weakVec w ∈ clust A v) : clust A w ⊆ clust A v := by
  intro d hd
  apply clust_iff.mpr
  intro r hr
  apply closure_mono (t := closure ((fun g => weakVec (A g v)) '' Metric.ball 0 r)) _
      (clust_iff.mp hd (r/2) (half_pos hr)) |> (closure_closure.subset ·)
  rintro _ ⟨g,hg,rfl⟩
  change weakVec (A g w) ∈ _
  rw [← weakIso_vec]
  apply Set.MapsTo.closure _ (weakIso_cont (A g)) (clust_iff.mp hw (r/2) (half_pos hr))
  rintro _ ⟨h,hh,rfl⟩
  change weakIso (A g) (weakVec (A h v)) ∈ _
  rw [weakIso_vec, ← hadd]
  refine ⟨g+h,?_,rfl⟩
  simp only [Metric.mem_ball, dist_zero_right] at hg hh ⊢
  linarith [norm_add_le g h]

private lemma clust_ball {A : G → H ≃ₗᵢ[ℝ] H} (v : H) :
    clust A v ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ‖v‖ := by
  intro d hd
  apply closure_minimal _ (WeakDual.isClosed_closedBall 0 ‖v‖) (clust_iff.mp hd 1 zero_lt_one)
  rintro _ ⟨g,_,rfl⟩
  simp [Metric.mem_closedBall, weakVec_norm]

/-- Every vector admits a small-shift weak cluster vector in the norm-compact
core. In particular, it is a *single* ultrafilter, including for direct sums. -/
theorem exists_core_weak_limit (A : G → H ≃ₗᵢ[ℝ] H) (h0 : ∀ v, A 0 v = v)
    (hadd : ∀ g h w, A (g+h) w = A g (A h w)) (v : H) :
    ∃ w ∈ core A, ∃ U : Ultrafilter G, (U : Filter G) ≤ 𝓝 0 ∧
      ∀ y : H, Tendsto (fun g => inner ℝ (A g v) y) U (𝓝 (inner ℝ w y)) := by
  have hn : (clust A v).Nonempty := ⟨weakVec v, clust_iff.mpr fun r hr =>
    subset_closure ⟨0,Metric.mem_ball_self hr,by simp [h0]⟩⟩
  have hc : IsCompact (clust A v) := (WeakDual.isCompact_closedBall 0 ‖v‖).of_isClosed_subset
    isClosed_setOfPred_clusterPt (clust_ball v)
  have hl : LowerSemicontinuous (fun d : WeakDual ℝ H => ‖d.toStrongDual‖) := by
    apply lowerSemicontinuous_iff_isClosed_preimage.mpr
    intro r
    simpa only [Metric.closedBall, dist_zero_right,Set.preimage_ofPred_eq,Set.Iic] using
      (WeakDual.isClosed_closedBall (0 : StrongDual ℝ H) r)
  obtain ⟨d,hd,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hn hc (hl.lowerSemicontinuousOn _)
  obtain ⟨w,rfl⟩ := weakVec_surj d
  obtain ⟨U,hU,hlim⟩ := mapClusterPt_iff_ultrafilter.mp hd
  refine ⟨w,?_,U,hU,fun y => (WeakDual.eval_continuous y).continuousAt.tendsto.comp hlim⟩
  intro V hV
  let q := V.map (fun g => weakVec (A g w))
  obtain ⟨e,he,hel⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) ‖w‖).ultrafilter_le_nhds q
    (le_principal_iff.mpr (show ∀ᶠ g in V, weakVec (A g w) ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ‖w‖ from
      Eventually.of_forall fun g => by simp [Metric.mem_closedBall, weakVec_norm]))
  obtain ⟨y,rfl⟩ := weakVec_surj e
  have hym : weakVec y ∈ clust A w := mapClusterPt_iff_ultrafilter.mpr ⟨V,hV,hel⟩
  have h₁ : ‖w‖ ≤ ‖y‖ := by
    have hh : ‖(weakVec w).toStrongDual‖ ≤ ‖(weakVec y).toStrongDual‖ := hmin (clust_trans hadd hd hym)
    simpa only [weakVec_norm] using hh
  have h₂ : ‖y‖ ≤ ‖w‖ := by simpa [Metric.mem_closedBall, weakVec_norm] using he
  have heq : ‖w‖ = ‖y‖ := le_antisymm h₁ h₂
  have hi : Tendsto (fun g => inner ℝ (A g w) y) V (𝓝 (‖y‖^2)) := by
    rw [← real_inner_self_eq_norm_sq]
    exact (WeakDual.eval_continuous y).continuousAt.tendsto.comp (show Tendsto (fun g => weakVec (A g w)) (V : Filter G) (𝓝 (weakVec y)) from hel)
  refine ⟨y,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [hi.eventually_const_lt (show ‖y‖^2-ε^2/2 < ‖y‖^2 by nlinarith [sq_pos_of_pos hε])] with g hg
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, norm_sub_sq_real, (A g).norm_map, heq]
  linarith

end
end HNEscape

end

section

/-!
# The line cores of a rotation-fixed vector

Two independent line cores intersect in the whole-plane core. Their projections
commute with all translations, and hence preserve the other line core. A
rotation-fixed vector in the plane core is ordinary-continuous: a small return
gives a whole disc of small displacements. Rotating through arbitrarily many
line directions then removes every line core from a singular radial vector.
-/
namespace HNEscape
open Set Filter Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem core_iso {G J : Type*} [NormedAddCommGroup G] [NormedAddCommGroup J]
    {A : G → H ≃ₗᵢ[ℝ] H} {D : J → H ≃ₗᵢ[ℝ] H} (e : H ≃ₗᵢ[ℝ] H)
    (f : J → G) (g : G → J) (hf : Tendsto f (𝓝 0) (𝓝 0)) (hg : Tendsto g (𝓝 0) (𝓝 0))
    (hfg : ∀ i, f (g i) = i) (h : ∀ j w, D j (e w) = e (A (f j) w)) (w : H) :
    w ∈ core A ↔ e w ∈ core D := by
  refine ⟨core_map e e.continuous f hf h, fun hw => ?_⟩
  have h' (i : G) (y : H) : A i (e.symm y) = e.symm (D (g i) y) := by
    apply e.injective
    simpa [hfg] using (h (g i) (e.symm y)).symm
  simpa using core_map e.symm e.symm.continuous g hg h' hw

private theorem proj_iso {K L : Submodule ℝ H} [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    (e : H ≃ₗᵢ[ℝ] H) (h : ∀ w, w ∈ K ↔ e w ∈ L) (w : H) :
    L.starProjection (e w) = e (K.starProjection w) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (h _).mp (K.starProjection_apply_mem w)
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← e.map_sub, e.inner_map_map]
    exact K.starProjection_inner_eq_zero _ _ ((h _).mpr hy)

namespace EuclideanRep
variable (R : EuclideanRep H)

/-- Translation on the real line parametrized by `b`. -/
def line (b : ℂ) (t : ℝ) := R.T ((t:ℂ)*b)

private theorem trans_comm (z y : ℂ) (w : H) : R.T z (R.T y w) = R.T y (R.T z w) := by
  rw [← R.T_add, ← R.T_add, add_comm]

/-- The small-shift core of any parametrized family of translations is invariant. -/
theorem core_trans_mem {G : Type*} [NormedAddCommGroup G] (p : G → ℂ) (z : ℂ) {w : H}
    (hw : w ∈ core (fun g => R.T (p g))) : R.T z w ∈ core (fun g => R.T (p g)) :=
  core_map _ (R.T z).continuous id tendsto_id (fun i x => R.trans_comm (p i) z x) hw

variable [CompleteSpace H]

private theorem proj_trans {G : Type*} [NormedAddCommGroup G] (p : G → ℂ) (z : ℂ) (w : H) :
    (core (fun g => R.T (p g))).starProjection (R.T z w) =
      R.T z ((core (fun g => R.T (p g))).starProjection w) := by
  apply proj_iso
  intro x
  refine ⟨R.core_trans_mem p z, fun hx => ?_⟩
  simpa only [← R.T_add, neg_add_cancel, R.T_zero] using R.core_trans_mem p (-z) hx

/-- The whole-plane small-shift projection is equivariant under rotations. -/
theorem proj_plane_rot (u : Circle) (w : H) :
    (core R.T).starProjection (R.rot u w) = R.rot u ((core R.T).starProjection w) := by
  apply proj_iso
  apply core_iso (R.rot u) (fun z : ℂ => (u:ℂ)⁻¹*z) (fun z => (u:ℂ)*z)
  · simpa only [Pi.mul_def,id_eq,mul_zero] using (continuous_const.mul continuous_id).tendsto (0 : ℂ)
  · simpa only [Pi.mul_def,id_eq,mul_zero] using (continuous_const.mul continuous_id).tendsto (0 : ℂ)
  · intro i; simp
  · intro j w; rw [R.intertwine]; simp

omit [CompleteSpace H] in
private theorem dist_sub (x y : ℂ) (w : H) :
    dist (R.T x w) (R.T y w) = dist (R.T (x-y) w) w := by
  rw [← (R.T y).dist_map (R.T (x-y) w) w, ← R.T_add, add_sub_cancel]

omit [CompleteSpace H] in
private theorem dist_radial {w : H} (hw : ∀ u, R.rot u w = w) {z y : ℂ} (hy : y ≠ 0)
    (heq : ‖z‖ = ‖y‖) : dist (R.T z w) w = dist (R.T y w) w := by
  let u : Circle := ⟨z/y,mem_sphere_zero_iff_norm.mpr (by rw [norm_div,heq,div_self (norm_ne_zero_iff.mpr hy)])⟩
  rw [← (R.rot u).dist_map (R.T y w) w, R.intertwine,hw]
  have hu : (u:ℂ)*y = z := div_mul_cancel₀ _ hy
  rw [hu]

omit [CompleteSpace H] in
private theorem small_return {w : H} (hw : w ∈ core R.T) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℂ, z ≠ 0 ∧ dist (R.T z w) w < ε := by
  let U := Ultrafilter.of (𝓝[≠] (0 : ℂ))
  have hU : (U : Filter ℂ) ≤ 𝓝[≠] 0 := Ultrafilter.of_le _
  have hU0 := hU.trans nhdsWithin_le_nhds
  obtain ⟨y,hy⟩ := hw U hU0
  have good := Metric.tendsto_nhds.mp hy _ (half_pos hε)
  obtain ⟨a,ha,ha'⟩ := (good.and ((show ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin).filter_mono hU)).exists
  have hball := hU0 (Metric.ball_mem_nhds (0:ℂ) (norm_pos_iff.mpr ha'))
  obtain ⟨b,hb,hb'⟩ := (good.and hball).exists
  have hba : b ≠ a := by
    have : ‖b‖ < ‖a‖ := by simpa only [Metric.mem_ball,dist_zero_right] using hb'
    exact fun h => this.ne (congrArg norm h)
  refine ⟨b-a,sub_ne_zero.mpr hba,?_⟩
  rw [← R.dist_sub]
  linarith [dist_triangle_right (R.T b w) (R.T a w) y]

private theorem real_chord (a r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hle : a ≤ 2*r) :
    ∃ x y : ℂ, (a:ℂ) = x+y ∧ ‖x‖ = r ∧ ‖y‖ = r := by
  let c := a/2
  let s := Real.sqrt (r^2-c^2)
  have hh : s^2 = r^2-c^2 := Real.sq_sqrt (by dsimp [c]; nlinarith [mul_nonneg (by linarith : 0 ≤ r-a/2) (by linarith : 0 ≤ r+a/2)])
  refine ⟨⟨c,s⟩,⟨c,-s⟩,?_,?_,?_⟩
  · apply Complex.ext <;> simp [c]
  · apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
    rw [Complex.sq_norm,Complex.normSq_mk]; nlinarith
  · apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
    rw [Complex.sq_norm,Complex.normSq_mk]; nlinarith

omit [CompleteSpace H] in
/-- Whole-plane core membership upgrades to ordinary continuity on radial vectors. -/
theorem continuous_of_core_fixed {w : H} (hw : w ∈ core R.T) (hrot : ∀ u, R.rot u w = w) :
    Continuous (fun z : ℂ => R.T z w) := by
  apply Metric.continuous_iff.mpr
  intro y ε hε
  obtain ⟨a,ha,hda⟩ := R.small_return hw (half_pos hε)
  refine ⟨2*‖a‖,by positivity [norm_pos_iff.mpr ha],fun x hxy => ?_⟩
  rw [R.dist_sub]
  by_cases heq : x-y = 0
  · simpa [heq,R.T_zero] using hε
  have hpos := norm_pos_iff.mpr heq
  rw [dist_eq_norm] at hxy
  obtain ⟨p,q,hs,hp,hq⟩ := real_chord ‖x-y‖ ‖a‖ hpos.le (norm_nonneg _) hxy.le
  have hs' : dist (R.T (x-y) w) w = dist (R.T (‖x-y‖ : ℂ) w) w := by
    apply R.dist_radial hrot
    · exact_mod_cast hpos.ne'
    · simp
  rw [hs',hs,R.T_add]
  have h := dist_triangle (R.T p (R.T q w)) (R.T p w) w
  rw [(R.T p).dist_map,R.dist_radial hrot ha hq,R.dist_radial hrot ha hp] at h
  linarith

/-- Orthogonality to ordinary-continuous vectors of a radial vector implies
orthogonality to the whole-plane compact small-shift core. -/
theorem orthogonal_plane_core {v : H} (hrot : ∀ u, R.rot u v = v)
    (hperp : ∀ w : H, Continuous (fun z : ℂ => R.T z w) → inner ℝ v w = 0) :
    v ∈ (core R.T)ᗮ := by
  let K := core R.T
  let w := K.starProjection v
  have hw : w ∈ K := K.starProjection_apply_mem _
  have hwrot (u : Circle) : R.rot u w = w := by simpa only [hrot] using (R.proj_plane_rot u v).symm
  have hz := hperp w (R.continuous_of_core_fixed hw hwrot)
  have h := K.starProjection_inner_eq_zero v w hw
  change inner ℝ (v-w) w = 0 at h
  rw [inner_sub_left,hz,zero_sub,neg_eq_zero,inner_self_eq_zero] at h
  exact (K.starProjection_apply_eq_zero_iff).mp h

/-- If two parametrized line parts give continuous coordinates on the plane,
their two cores have intersection contained in the plane core. -/
private theorem core_split {a b : ℂ} (f g : ℂ → ℝ)
    (hf : Tendsto f (𝓝 0) (𝓝 0)) (hg : Tendsto g (𝓝 0) (𝓝 0))
    (hs : ∀ z, z = (f z : ℂ)*a + (g z : ℂ)*b) {w : H}
    (ha : w ∈ core (R.line a)) (hb : w ∈ core (R.line b)) : w ∈ core R.T := by
  intro U hU
  obtain ⟨y,hy⟩ := core_limit hb U (hg.mono_left hU)
  have hym : y ∈ core (R.line a) := (core_isClosed _).mem_of_tendsto hy (Eventually.of_forall fun z =>
    R.core_trans_mem (fun t : ℝ => (t:ℂ)*a) ((g z:ℂ)*b) ha)
  obtain ⟨x,hx⟩ := core_limit hym U (hf.mono_left hU)
  refine ⟨x,hx.congr_dist ?_⟩
  have he (z : ℂ) : dist (R.line a (f z) y) (R.T z w) = dist (R.line b (g z) w) y := by
    conv_lhs => rhs; rw [hs z,R.T_add]
    change dist (R.T _ y) (R.T _ (R.T _ w)) = _
    rw [LinearIsometryEquiv.dist_map,dist_comm]
    rfl
  simpa only [he,dist_self] using hy.dist (tendsto_const_nhds (x:=y))

private theorem line_proj_norm_mul (b : ℂ) {a : ℂ} (ha : a ≠ 0) {v : H} (hv : ∀ u, R.rot u v = v) :
    ‖(core (R.line (a*b))).starProjection v‖ = ‖(core (R.line b)).starProjection v‖ := by
  let d : ℝ := ‖a‖
  have hd : d ≠ 0 := norm_ne_zero_iff.mpr ha
  have hdC : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  let u : Circle := ⟨a/d,mem_sphere_zero_iff_norm.mpr (by simp [d,ha])⟩
  have hi (w : H) : w ∈ core (R.line b) ↔ R.rot u w ∈ core (R.line (a*b)) := by
    apply core_iso (R.rot u) (fun t : ℝ => d*t) (fun t => t/d)
    · simpa only [Pi.mul_def,id_eq,mul_zero] using (continuous_const.mul continuous_id).tendsto (0 : ℝ)
    · simpa using (continuous_id.div_const d).tendsto (0 : ℝ)
    · intro i; field_simp
    · intro j w
      simp only [line,R.intertwine,Complex.ofReal_mul]
      congr 2
      change (j:ℂ)*(a*b) = a/(d:ℂ)*((d:ℂ)*j*b)
      field_simp
  have h := proj_iso (R.rot u) hi v
  rw [hv] at h
  rw [h,LinearIsometryEquiv.norm_map]

private def slope (n : ℕ) : ℂ := ⟨1,n⟩

private lemma slope_ne_zero (n : ℕ) : slope n ≠ 0 := by
  intro h; have := congrArg Complex.re h; norm_num [slope] at this

private lemma core_slopes {b : ℂ} (hb : b ≠ 0) {m n : ℕ} (hmn : m ≠ n) {w : H}
    (hm : w ∈ core (R.line (slope m * b))) (hn : w ∈ core (R.line (slope n * b))) : w ∈ core R.T := by
  have hd : (m : ℝ)-(n : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
  let f (z : ℂ) := ((z/b).im - (n:ℝ)*(z/b).re) / ((m:ℝ)-n)
  let g (z : ℂ) := (z/b).re - f z
  apply R.core_split f g _ _ _ hm hn
  · have h : Continuous f := by dsimp [f]; fun_prop
    simpa [f] using h.tendsto 0
  · have h : Continuous g := by dsimp [g,f]; fun_prop
    simpa [g,f] using h.tendsto 0
  · intro z
    have hx : z/b = (f z:ℂ)*slope m + (g z:ℂ)*slope n := by
      apply Complex.ext
      · simp [slope,g,Complex.mul_re]
      · simp only [slope,Complex.add_im,Complex.mul_im,Complex.ofReal_re, Complex.ofReal_im,
          zero_mul,add_zero,g,f]
        field_simp; ring
    calc
      z = (z/b)*b := (div_mul_cancel₀ _ hb).symm
      _ = _ := by rw [hx,add_mul,mul_assoc,mul_assoc]

omit [CompleteSpace H] in
/-- A finite Bessel estimate for equally long projections; no separability needed. -/
private lemma mass_eq_zero (v : H) (p : ℕ → H) (d : ℝ) (hd : 0 ≤ d)
    (hg : ∀ i j, inner ℝ (p i) (p j) = if i=j then d else 0)
    (hv : ∀ i, inner ℝ v (p i) = d) : d = 0 := by
  by_contra hne
  have hpos := lt_of_le_of_ne hd (Ne.symm hne)
  obtain ⟨N,hN⟩ := exists_nat_gt (‖v‖^2/d)
  have hbig := (div_lt_iff₀ hpos).mp hN
  let s := Finset.range N
  let x := ∑ i ∈ s, p i
  have he : ‖x‖^2 = (N:ℝ)*d := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [x,sum_inner,inner_sum,hg]
    calc
      _ = ∑ _i ∈ s, d := Finset.sum_congr rfl fun i hi => by simp [hi]
      _ = _ := by simp [s]
  have hev : inner ℝ v x = (N:ℝ)*d := by simp [x,inner_sum,hv,s]
  have bound := sq_nonneg ‖v-x‖
  rw [norm_sub_sq_real,hev,he] at bound
  linarith

/-- A singular rotation-fixed vector is orthogonal to each nonzero line core. -/
theorem orthogonal_line_core (v : H) (hrot : ∀ u, R.rot u v = v)
    (hperp : ∀ w : H, Continuous (fun z : ℂ => R.T z w) → inner ℝ v w = 0) {b : ℂ} (hb : b ≠ 0) :
    v ∈ (core (R.line b))ᗮ := by
  let d := ‖(core (R.line b)).starProjection v‖^2
  let K (i : ℕ) := core (R.line (slope i*b))
  let p (i : ℕ) := (K i).starProjection v
  have hn (i : ℕ) : ‖p i‖^2 = d := congrArg (·^2) (R.line_proj_norm_mul b (slope_ne_zero i) hrot)
  have hv (i : ℕ) : inner ℝ v (p i) = d := by
    have h := (K i).starProjection_inner_eq_zero v (p i) ((K i).starProjection_apply_mem _)
    rw [inner_sub_left] at h
    change inner ℝ v (p i) - inner ℝ (p i) (p i) = 0 at h
    rw [real_inner_self_eq_norm_sq,hn] at h; linarith
  have hd := mass_eq_zero v p d (sq_nonneg _) (fun i j => by
    split_ifs with hij
    · subst j; rw [real_inner_self_eq_norm_sq,hn]
    · have hpi : (K i).starProjection (p j) ∈ K i := (K i).starProjection_apply_mem _
      have hpj : (K i).starProjection (p j) ∈ K j := by
        apply core_map _ (K i).starProjection.continuous id tendsto_id _ ((K j).starProjection_apply_mem v)
        intro t x
        exact (R.proj_trans (fun t : ℝ => (t:ℂ)*(slope i*b)) _ x).symm
      have hp := R.core_slopes hb hij hpi hpj
      rw [show inner ℝ (p i) (p j) = inner ℝ v ((K i).starProjection (p j)) from
        (K i).inner_starProjection_left_eq_right _ _]
      exact ((core R.T).mem_orthogonal' v).mp (R.orthogonal_plane_core hrot hperp) _ hp) hv
  apply (core (R.line b)).starProjection_apply_eq_zero_iff.mp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hd)

end EuclideanRep
end
end HNEscape

end

section

/-!
# Simultaneous infinitesimal escape of a singular radial vector

A finite Hilbert direct sum makes the parameter common to every site. There is
no separability, parameter measurability, or strong continuity assumption on
the representation.
-/
namespace HNEscape.EuclideanRep
open Set Filter Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a rotation-fixed vector orthogonal to all ordinary-continuous vectors,
any finite list of nonzero matrix coefficients escapes along one small scalar. -/
theorem common_escape (R : EuclideanRep H) (v : H) (hrot : ∀ u, R.rot u v = v)
    (hperp : ∀ w : H, Continuous (fun z : ℂ => R.T z w) → inner ℝ v w = 0)
    (B : Finset ℂ) (hB : ∀ b ∈ B, b ≠ 0) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ t : ℝ, t ≠ 0 ∧ ‖t‖ < δ ∧ ∀ b ∈ B, |inner ℝ (R.T ((t:ℂ)*b) v) v| < η := by
  classical
  have small : δ/2 ≠ 0 ∧ ‖δ/2‖ < δ := by
    rw [Real.norm_eq_abs,abs_of_pos (half_pos hδ)]
    exact ⟨(half_pos hδ).ne',half_lt_self hδ⟩
  rcases B.eq_empty_or_nonempty with rfl|⟨b₀,hb₀⟩
  · exact ⟨δ/2,small.1,small.2,by simp⟩
  by_cases hv : v = 0
  · subst v; exact ⟨δ/2,small.1,small.2,by simpa using fun (_ : ℂ) _ => hη⟩
  let K := PiLp 2 (fun _ : B => H)
  let A (t : ℝ) : K ≃ₗᵢ[ℝ] K := .piLpCongrRight 2 (fun b : B => R.line b t)
  let x : K := WithLp.toLp 2 fun _ : B => v
  have h0 (y : K) : A 0 y = y := by
    ext b; change R.T ((0:ℂ) * b) (y b) = y b; rw [zero_mul,R.T_zero]
  have hadd (t s : ℝ) (y : K) : A (t+s) y = A t (A s y) := by
    ext b; change R.T (((t+s:ℝ):ℂ) * b) _ = R.T _ (R.T _ _)
    rw [Complex.ofReal_add,add_mul,R.T_add]
  obtain ⟨w,hw,U,hU,hlim⟩ := exists_core_weak_limit A h0 hadd x
  have hwc (b : B) : w b ∈ core (R.line b) :=
    core_map (fun y : K => y b) (PiLp.continuous_apply _ _ _) id tendsto_id (fun _ _ => rfl) hw
  have hwz (b : B) : inner ℝ (w b) v = 0 := by
    exact R.orthogonal_line_core v hrot hperp (hB b b.2) (w b) (hwc b)
  have hpair (b : B) (y : K) : inner ℝ y (PiLp.single 2 b v : K) = inner ℝ (y b) v := by
    rw [PiLp.inner_apply]; simp [apply_ite]
  have limits (b : B) : Tendsto (fun t => inner ℝ (R.line b t v) v) U (𝓝 0) := by
    have h := hlim (PiLp.single 2 b v)
    simp only [hpair,hwz] at h
    exact h
  let e := min η (‖v‖^2)
  have hpos : 0 < e := lt_min hη (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have good : ∀ᶠ t in U, ∀ b : B, |inner ℝ (R.line b t v) v| < e :=
    eventually_all.mpr fun b => by simpa only [Real.dist_eq,sub_zero] using Metric.tendsto_nhds.mp (limits b) e hpos
  obtain ⟨t,hg,ht⟩ := (good.and (hU (Metric.ball_mem_nhds (0:ℝ) hδ))).exists
  refine ⟨t,?_,by simpa only [Metric.mem_ball,dist_zero_right] using ht,fun b hb =>
    (hg ⟨b,hb⟩).trans_le (min_le_left _ _)⟩
  rintro rfl
  have h := hg ⟨b₀,hb₀⟩
  simp only [line,Complex.ofReal_zero,zero_mul,R.T_zero,real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖v‖)] at h
  exact (not_lt_of_ge (min_le_right η (‖v‖^2))) h

/-- Direct squared-coefficient line hypothesis for `HNSpectral.escapeKills` with
`K = ℝ`, `E = ℂ` and an arbitrary nonzero radius `r`. -/
theorem line_escape_sq (R : EuclideanRep H) (v : H) (hrot : ∀ u, R.rot u v = v)
    (hperp : ∀ w : H, Continuous (fun z : ℂ => R.T z w) → inner ℝ v w = 0)
    (r : ℂ) (hr : r ≠ 0) (b : Finset ℝ) (hb : ∀ a ∈ b, a ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η) :
    ∃ h : ℝ, h ≠ 0 ∧ ‖h‖ < δ ∧ ∀ a ∈ b,
      (inner ℝ (R.T (r * algebraMap ℝ ℂ (a*h)) v) v)^2 < η := by
  classical
  let m (a : ℝ) := r*(a:ℂ)
  obtain ⟨t,ht,hd,hg⟩ := R.common_escape v hrot hperp (b.image m) (by
    rintro _ h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact mul_ne_zero hr (Complex.ofReal_ne_zero.mpr (hb _ ha))) hδ (Real.sqrt_pos.mpr hη)
  refine ⟨t,ht,hd,fun a ha => ?_⟩
  have he : (t:ℂ)*m a = r * algebraMap ℝ ℂ (a*t) := by simp [m]; ring
  have h := hg (m a) (Finset.mem_image_of_mem _ ha)
  rw [he] at h
  simpa only [sq_abs,Real.sq_sqrt hη.le] using (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg η)).2 h

end
end HNEscape.EuclideanRep

end

section

/-!
# The Hilbert space of formal translates of a radial positive semidefinite kernel

No topology on the *index* of the kernel is used in the construction. The free real
vector space on `ℂ` has the (possibly degenerate) double-sum Gram form. Its separated
completion is a real Hilbert space. In particular no strict positivity, continuity
or measurability is required of `F`.
-/
namespace HNGNS
open UniformSpace
open scoped BigOperators
noncomputable section

/-- Normalized real radial kernels; `psd` is directly `HNMean.Law.psd_finsupp`
for the stationary finite-color law. -/
structure Kernel where
  F : ℂ → ℝ
  zero : F 0 = 1
  radial : ∀ x y : ℂ, ‖x‖ = ‖y‖ → F x = F y
  psd : ∀ a : ℂ →₀ ℝ, 0 ≤ a.sum (fun x b => a.sum (fun y d => b * d * F (x-y)))

namespace Kernel

/-- Constructor with just the usual finite-list double-sum definition of positive
semidefiniteness. The list may have repeats and the coefficients are arbitrary reals. -/
def ofFinite (F : ℂ → ℝ) (h0 : F 0 = 1)
    (hrad : ∀ x y : ℂ, ‖x‖ = ‖y‖ → F x = F y)
    (hpos : ∀ {n : ℕ} (z : Fin n → ℂ) (a : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, a i * a j * F (z i - z j)) : Kernel where
  F := F
  zero := h0
  radial := hrad
  psd a := by
    classical
    let s := a.support
    let e := (Fintype.equivFin s).symm
    let Q (x y : ℂ) := a x * a y * F (x-y)
    calc
      0 ≤ ∑ i, ∑ j, Q (e i) (e j) := hpos (fun i => (e i : ℂ)) (fun i => a (e i))
      _ = ∑ i, ∑ j : s, Q (e i) j :=
        Finset.sum_congr rfl fun i _ => e.sum_comp (fun j : s => Q (e i) j)
      _ = ∑ i : s, ∑ j : s, Q i j := e.sum_comp (fun i : s => ∑ j : s, Q i j)
      _ = _ := by
        simp_rw [Finset.sum_coe_sort s (Q _), Finset.sum_coe_sort s (fun i => ∑ j ∈ s, Q i j)]
        rfl

variable (K : Kernel)

/-- Formal finite real combinations of translates, with a type tag for their kernel. -/
def Word (_ : Kernel) := ℂ →₀ ℝ

instance : AddCommGroup K.Word := inferInstanceAs (AddCommGroup (ℂ →₀ ℝ))
instance : Module ℝ K.Word := inferInstanceAs (Module ℝ (ℂ →₀ ℝ))

/-- Algebraic bilinear Gram form, before quotient and completion. -/
def form : (ℂ →₀ ℝ) →ₗ[ℝ] (ℂ →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun x => Finsupp.linearCombination ℝ fun y => K.F (x-y)

theorem form_apply (a b : ℂ →₀ ℝ) :
    K.form a b = a.sum (fun x c => b.sum (fun y d => c * d * K.F (x-y))) := by
  simp [form, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    Finset.mul_sum, mul_assoc]

@[instance_reducible] private def preInner : PreInnerProductSpace.Core ℝ K.Word := by
  change PreInnerProductSpace.Core ℝ (ℂ →₀ ℝ)
  exact {
    inner a b := K.form a b
    conj_inner_symm a b := by
      change K.form b a = K.form a b
      simp only [form_apply, Finsupp.sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      rw [K.radial (y-x) (x-y) (norm_sub_rev _ _), mul_comm (b y) (a x)]
    re_inner_nonneg a := by change 0 ≤ K.form a a; rw [form_apply]; exact K.psd a
    add_left a b c := by change K.form (a+b) c = _; rw [map_add]; rfl
    smul_left a b r := by change K.form (r • a) b = _; rw [map_smul]; rfl }

instance : SeminormedAddCommGroup K.Word :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ K.Word _ _ _ K.preInner
instance : InnerProductSpace ℝ K.Word := InnerProductSpace.ofCore K.preInner

/-- The separated completion (so formal vectors of zero Gram norm are already killed). -/
abbrev Space := Completion K.Word

/-- Formal linear combination regarded as a vector in the Hilbert space. -/
def ofWord (a : ℂ →₀ ℝ) : K.Space := Completion.coe' (α := K.Word) a

@[simp] theorem inner_ofWord (a b : ℂ →₀ ℝ) :
    inner ℝ (K.ofWord a) (K.ofWord b) = K.form a b :=
  Completion.inner_coe (𝕜 := ℝ) (E := K.Word) a b

/-- The algebraic null space is exactly what the separated completion identifies with zero. -/
theorem ofWord_eq_zero_iff (a : ℂ →₀ ℝ) : K.ofWord a = 0 ↔ K.form a a = 0 := by
  rw [← K.inner_ofWord, inner_self_eq_zero]

/-- The vector of a single site `z`. -/
def feature (z : ℂ) : K.Space := K.ofWord (Finsupp.single z 1)

/-- Exact difference Gram (not merely an almost-everywhere identity). -/
@[simp] theorem gram (x y : ℂ) : inner ℝ (K.feature x) (K.feature y) = K.F (x-y) := by
  simp [feature,form]

@[simp] theorem norm_feature (x : ℂ) : ‖K.feature x‖ = 1 := by
  have h := K.gram x x
  rw [real_inner_self_eq_norm_sq, sub_self, K.zero] at h
  nlinarith [norm_nonneg (K.feature x)]

/-- The base vector: all the features will be translates of this vector. -/
def v : K.Space := K.feature 0

@[simp] theorem norm_v : ‖K.v‖ = 1 := K.norm_feature 0

/-- Finite linear combinations of the single-site vectors are precisely the images
of formal words. -/
theorem combination_eq_ofWord (a : ℂ →₀ ℝ) :
    Finsupp.linearCombination ℝ K.feature a = K.ofWord a := by
  let j : (ℂ →₀ ℝ) →ₗ[ℝ] K.Space := (Completion.toComplₗᵢ (E := K.Word) (𝕜 := ℝ)).toLinearMap
  have hj : Finsupp.linearCombination ℝ K.feature = j := by
    apply Finsupp.lhom_ext
    intro z c
    rw [Finsupp.linearCombination_single]
    change c • j (Finsupp.single z 1) = j (Finsupp.single z c)
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact LinearMap.congr_fun hj a

/-- Minimality: no summand of the Hilbert space is invisible to all translates. -/
theorem feature_total : Dense (Submodule.span ℝ (Set.range K.feature) : Set K.Space) := by
  rw [← Finsupp.range_linearCombination]
  have hd : DenseRange K.ofWord := Completion.denseRange_coe (α := K.Word)
  exact hd.mono (by rintro _ ⟨a,rfl⟩; exact ⟨a, K.combination_eq_ofWord a⟩)

end Kernel
end
end HNGNS

end

section

/-!
# Symmetries on the space of formal translates

A Gram-preserving permutation of the indices gives a linear isometric equivalence
of the completed space. For complex sites this gives the Euclidean semidirect
product relations, without any assertion of strong continuity for the full action.
-/
namespace HNGNS
open UniformSpace
noncomputable section

/-- Extend a linear isometric equivalence of a possibly non-Hausdorff real pre-Hilbert
space to the separated completion. The inverse extends as well. -/
private def completeEquiv {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (e : A ≃ₗᵢ[ℝ] A) : Completion A ≃ₗᵢ[ℝ] Completion A := by
  let f := e.toContinuousLinearEquiv.toContinuousLinearMap.completion
  let g := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.completion
  have hf (a : A) : f (a : Completion A) = ↑(e a) := ContinuousLinearMap.completion_apply_coe _ _
  have hg (a : A) : g (a : Completion A) = ↑(e.symm a) := ContinuousLinearMap.completion_apply_coe _ _
  exact { f.toLinearMap with
    invFun := g
    left_inv := fun x => Completion.induction_on x (isClosed_eq (g.continuous.comp f.continuous) continuous_id)
      (fun a => by change g (f (a : Completion A)) = (a : Completion A); rw [hf, hg, e.symm_apply_apply])
    right_inv := fun x => Completion.induction_on x (isClosed_eq (f.continuous.comp g.continuous) continuous_id)
      (fun a => by change f (g (a : Completion A)) = (a : Completion A); rw [hg, hf, e.apply_symm_apply])
    norm_map' := fun x => Completion.induction_on x (isClosed_eq f.continuous.norm continuous_norm)
      (fun a => by change ‖f (a : Completion A)‖ = ‖(a : Completion A)‖; rw [hf, Completion.norm_coe, Completion.norm_coe, e.norm_map]) }

private theorem completeEquiv_coe {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (e : A ≃ₗᵢ[ℝ] A) (a : A) : completeEquiv e (a : Completion A) = ↑(e a) :=
  ContinuousLinearMap.completion_apply_coe _ _

namespace Kernel
variable (K : Kernel)

private def wordEquiv (e : ℂ ≃ ℂ) (he : ∀ x y, K.F (e x - e y) = K.F (x-y)) :
    K.Word ≃ₗᵢ[ℝ] K.Word := by
  let L : K.Word ≃ₗ[ℝ] K.Word := Finsupp.domLCongr e (R := ℝ) (M := ℝ)
  apply L.isometryOfInner
  intro a b
  change ℂ →₀ ℝ at a b
  change K.form (Finsupp.equivMapDomain e a) (Finsupp.equivMapDomain e b) = K.form a b
  simp only [form_apply, Finsupp.sum_equivMapDomain, he]

/-- Canonical isometry lifting a permutation preserving the pair kernel. -/
def reindex (e : ℂ ≃ ℂ) (he : ∀ x y, K.F (e x - e y) = K.F (x-y)) : K.Space ≃ₗᵢ[ℝ] K.Space :=
  completeEquiv (K.wordEquiv e he)

@[simp] theorem reindex_feature (e : ℂ ≃ ℂ) (he : ∀ x y, K.F (e x - e y) = K.F (x-y)) (z : ℂ) :
    K.reindex e he (K.feature z) = K.feature (e z) := by
  have h := completeEquiv_coe (A := K.Word) (K.wordEquiv e he) (Finsupp.single z 1)
  exact h.trans (congrArg K.ofWord (Finsupp.equivMapDomain_single e z 1))

/-- Translation by `z` on all formal translates. -/
def T (z : ℂ) : K.Space ≃ₗᵢ[ℝ] K.Space :=
  K.reindex (.addLeft z) fun x y => congrArg K.F (add_sub_add_left_eq_sub x y z)

/-- Rotation through a unit complex number on all formal translates. -/
def rot (u : Circle) : K.Space ≃ₗᵢ[ℝ] K.Space :=
  K.reindex (.mulLeft₀ (u:ℂ) u.coe_ne_zero) fun x y => K.radial _ _ (by
    change ‖(u:ℂ)*x - (u:ℂ)*y‖ = ‖x-y‖
    rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul])

@[simp] theorem T_feature (z x : ℂ) : K.T z (K.feature x) = K.feature (z+x) :=
  K.reindex_feature _ _ x

@[simp] theorem rot_feature (u : Circle) (x : ℂ) : K.rot u (K.feature x) = K.feature ((u:ℂ)*x) :=
  K.reindex_feature _ _ x

/-- Extensionality on the dense generating family. -/
theorem equiv_ext {A B : K.Space ≃ₗᵢ[ℝ] K.Space}
    (h : ∀ z, A (K.feature z) = B (K.feature z)) : A = B := by
  have h' : A.toContinuousLinearEquiv.toContinuousLinearMap = B.toContinuousLinearEquiv.toContinuousLinearMap :=
    ContinuousLinearMap.ext_on K.feature_total (by rintro _ ⟨z,rfl⟩; exact h z)
  exact LinearIsometryEquiv.ext (fun w => DFunLike.congr_fun h' w)

@[simp] theorem T_zero (w : K.Space) : K.T 0 w = w := by
  have h : K.T 0 = LinearIsometryEquiv.refl ℝ _ := K.equiv_ext (by intro z; simp)
  rw [h]; rfl

theorem T_add (x y : ℂ) (w : K.Space) : K.T (x+y) w = K.T x (K.T y w) := by
  have h : K.T (x+y) = (K.T y).trans (K.T x) := K.equiv_ext (by intro z; simp [add_assoc])
  rw [h]; rfl

@[simp] theorem rot_one (w : K.Space) : K.rot 1 w = w := by
  have h : K.rot 1 = LinearIsometryEquiv.refl ℝ _ := K.equiv_ext (by intro z; simp)
  rw [h]; rfl

theorem rot_mul (u t : Circle) (w : K.Space) : K.rot (u*t) w = K.rot u (K.rot t w) := by
  have h : K.rot (u*t) = (K.rot t).trans (K.rot u) := K.equiv_ext (by intro z; simp [mul_assoc])
  rw [h]; rfl

theorem intertwine (u : Circle) (z : ℂ) (w : K.Space) :
    K.rot u (K.T z w) = K.T ((u:ℂ)*z) (K.rot u w) := by
  have h : (K.T z).trans (K.rot u) = (K.rot u).trans (K.T ((u:ℂ)*z)) :=
    K.equiv_ext (by intro x; simp [mul_add])
  exact DFunLike.congr_fun h w

@[simp] theorem T_v (z : ℂ) : K.T z K.v = K.feature z := by simp [v]
@[simp] theorem rot_v (u : Circle) : K.rot u K.v = K.v := by simp [v]

/-- Exact coefficient at every site; the base vector has norm one. -/
@[simp] theorem coeff (z : ℂ) : inner ℝ (K.T z K.v) K.v = K.F z := by rw [T_v,v,gram,sub_zero]

end Kernel
end
end HNGNS

end

section

/-!
# Gram input to the spectral bridge, including the square at any complex radius

`Kernel.squareOrbit` applies to *any* vector `w`, not just the original cyclic
vector. In particular it realizes the square of the residual coefficient directly
in the real inner-product tensor square. No positivity assertion for the entrywise
square needs to be assumed, and the square model does not depend on local escape.
-/
namespace HNGNS
open scoped TensorProduct
noncomputable section

/-- Exactly the finite simultaneous line hypothesis of `HNSpectral.escapeKills`
with `K = ℝ`, `E = ℂ`. -/
def LineEscapeAt (f : ℂ → ℝ) (r : ℂ) : Prop :=
  ∀ b : Finset ℝ, (∀ a ∈ b, a ≠ 0) → ∀ δ > (0:ℝ), ∀ η > (0:ℝ),
    ∃ h : ℝ, h ≠ 0 ∧ ‖h‖ < δ ∧ ∀ a ∈ b, (f (r * algebraMap ℝ ℂ (a*h)))^2 < η

namespace Kernel
variable (K : Kernel)

/-- Diagonal matrix coefficient of an arbitrary GNS vector. -/
def coefficient (w : K.Space) (z : ℂ) : ℝ := inner ℝ (K.T z w) w

@[simp] theorem coefficient_v (z : ℂ) : K.coefficient K.v z = K.F z := K.coeff z
@[simp] theorem coefficient_zero (w : K.Space) : K.coefficient w 0 = ‖w‖^2 := by
  simp [coefficient]

theorem orbit_gram (w : K.Space) (x y : ℂ) :
    inner ℝ (K.T x w) (K.T y w) = K.coefficient w (x-y) := by
  unfold coefficient
  rw [← (K.T y).inner_map_map (K.T (x-y) w) w, ← K.T_add, add_sub_cancel]

theorem coefficient_rot (w : K.Space) (hrot : ∀ u, K.rot u w = w) (u : Circle) (z : ℂ) :
    K.coefficient w ((u:ℂ)*z) = K.coefficient w z := by
  unfold coefficient
  rw [← (K.rot u).inner_map_map (K.T z w) w, K.intertwine, hrot]

/-- The spectral bridge does not require completion of its Gram model. -/
def squareOrbit (w : K.Space) (r : ℂ) (t : ℝ) : K.Space ⊗[ℝ] K.Space :=
  K.T (r * algebraMap ℝ ℂ t) w ⊗ₜ[ℝ] K.T (r * algebraMap ℝ ℂ t) w

@[simp] theorem norm_squareOrbit (w : K.Space) (r : ℂ) (t : ℝ) :
    ‖K.squareOrbit w r t‖ = ‖w‖^2 := by simp [squareOrbit,sq]

/-- Gram identity in exactly the orientation and `algebraMap` spelling of `escapeKills`. -/
theorem squareOrbit_gram (w : K.Space) (r : ℂ) (x y : ℝ) :
    inner ℝ (K.squareOrbit w r x) (K.squareOrbit w r y) =
      (K.coefficient w (r * algebraMap ℝ ℂ (x-y)))^2 := by
  simp only [squareOrbit, TensorProduct.inner_tmul, K.orbit_gram, map_sub, mul_sub, sq]

/-- With our canonical Gram and rotation data, only line escape remains as a
hypothesis of the spectral vanishing theorem. (Gram construction permits even `r=0`.) -/
theorem coefficient_eq_zero_of_lineEscape (w : K.Space) (hw : ‖w‖ ≤ 1)
    (hrot : ∀ u, K.rot u w = w) (r : ℂ) (he : LineEscapeAt (K.coefficient w) r) :
    K.coefficient w r = 0 := by
  apply HNSpectral.escapeKills (K.coefficient w) r (fun z => K.T z w) (K.squareOrbit w r)
  · intro z; simpa only [LinearIsometryEquiv.norm_map] using hw
  · intro t; rw [K.norm_squareOrbit, sq]
    simpa using mul_le_mul hw hw (norm_nonneg _) zero_le_one
  · exact K.orbit_gram w
  · exact K.squareOrbit_gram w r
  · intro h hh
    let u := Circle.exp (Real.arccos h)
    refine ⟨(u:ℂ), u.coe_ne_zero, ?_, K.coefficient_rot w hrot u⟩
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (show |h| < 1 from hh)
    rw [Complex.inv_eq_conj u.norm_coe, ← Complex.re_eq_add_conj]
    change ((Complex.exp ((Real.arccos h : ℂ) * Complex.I)).re : ℂ) = (h : ℂ)
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos h₁.le h₂.le]
  · exact he

end Kernel
end
end HNGNS

end

section

/-!
# Ordinary-continuous vectors and the residual coefficient

The submodule here is defined by *actual norm continuity in the complex translation
parameter*. It is closed because the orbits of two nearby vectors are uniformly close
in that parameter. Projection onto this very submodule commutes with translations and
rotations. The resulting residual is rotation-fixed, has norm at most one, and is
orthogonal to all continuous vectors. It accounts for the whole possible discontinuity of `F`.

This module needs only the finite simultaneous line-escape input for that residual.
`GNS` discharges it using the independently proved Euclidean escape theorem.
-/
namespace HNGNS.Kernel
open Set
noncomputable section
variable (K : HNGNS.Kernel)

/-- The ordinary-translation-continuous vectors, with the usual topology on `ℂ`. -/
def continuousVectors : Submodule ℝ K.Space where
  carrier := {w | Continuous (fun z : ℂ => K.T z w)}
  zero_mem' := by
    change Continuous (fun z : ℂ => K.T z 0)
    simp only [map_zero]; exact continuous_const
  add_mem' := by
    intro x y hx hy
    exact (show Continuous (fun z : ℂ => K.T z x) from hx).add hy |>.congr
      (fun z => ((K.T z).map_add x y).symm)
  smul_mem' := by
    intro c x hx
    exact (show Continuous (fun z : ℂ => K.T z x) from hx).const_smul c |>.congr
      (fun z => ((K.T z).map_smul c x).symm)

theorem mem_continuousVectors (w : K.Space) :
    w ∈ K.continuousVectors ↔ Continuous (fun z : ℂ => K.T z w) := Iff.rfl

instance isClosed_continuousVectors : IsClosed (K.continuousVectors : Set K.Space) := by
  apply closure_subset_iff_isClosed.mp
  intro w hw
  apply Metric.continuous_iff.mpr
  intro z ε hε
  obtain ⟨v,hv,hwv⟩ := Metric.mem_closure_iff.mp hw (ε/3) (by positivity)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuous_iff.mp ((K.mem_continuousVectors v).mp hv) z (ε/3) (by positivity)
  refine ⟨δ,hδ,fun x hx => ?_⟩
  have ht := dist_triangle4_right (K.T x w) (K.T z w) (K.T x v) (K.T z v)
  rw [(K.T x).dist_map, (K.T z).dist_map] at ht
  linarith [hd x hx]

instance : CompleteSpace K.continuousVectors := IsClosed.completeSpace_coe

theorem T_mem_continuousVectors (z : ℂ) {w : K.Space} (hw : w ∈ K.continuousVectors) :
    K.T z w ∈ K.continuousVectors := by
  have h := ((K.mem_continuousVectors w).mp hw).comp (continuous_id.add continuous_const :
    Continuous (fun x : ℂ => x+z))
  change Continuous (fun x : ℂ => K.T (x+z) w) at h
  change Continuous (fun x : ℂ => K.T x (K.T z w))
  simpa only [K.T_add] using h

theorem rot_mem_continuousVectors (u : Circle) {w : K.Space} (hw : w ∈ K.continuousVectors) :
    K.rot u w ∈ K.continuousVectors := by
  have h := (K.rot u).continuous.comp (((K.mem_continuousVectors w).mp hw).comp
    (continuous_const.mul continuous_id : Continuous (fun x : ℂ => (u:ℂ)⁻¹*x)))
  apply h.congr
  intro x
  change K.rot u (K.T ((u:ℂ)⁻¹*x) w) = K.T x (K.rot u w)
  rw [K.intertwine, mul_inv_cancel_left₀ u.coe_ne_zero]

/-- Orthogonal projection onto the ordinary-continuous part. -/
def projection : K.Space →L[ℝ] K.Space := K.continuousVectors.starProjection

private theorem projection_commutes (A : K.Space ≃ₗᵢ[ℝ] K.Space)
    (hA : ∀ w, w ∈ K.continuousVectors ↔ A w ∈ K.continuousVectors) (w : K.Space) :
    K.projection (A w) = A (K.projection w) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (hA _).mp (K.continuousVectors.starProjection_apply_mem w)
  · intro y hy
    obtain ⟨x,rfl⟩ := A.surjective y
    rw [← A.map_sub, A.inner_map_map]
    exact K.continuousVectors.starProjection_inner_eq_zero _ _ ((hA _).mpr hy)

theorem projection_T (z : ℂ) (w : K.Space) :
    K.projection (K.T z w) = K.T z (K.projection w) := by
  apply K.projection_commutes
  intro x
  refine ⟨K.T_mem_continuousVectors z, fun hx => ?_⟩
  simpa only [← K.T_add, neg_add_cancel, K.T_zero] using K.T_mem_continuousVectors (-z) hx

theorem projection_rot (u : Circle) (w : K.Space) :
    K.projection (K.rot u w) = K.rot u (K.projection w) := by
  apply K.projection_commutes
  intro x
  refine ⟨K.rot_mem_continuousVectors u, fun hx => ?_⟩
  simpa only [← K.rot_mul, inv_mul_cancel, K.rot_one] using K.rot_mem_continuousVectors u⁻¹ hx

/-- Respective components of the cyclic unit vector. -/
def regular : K.Space := K.projection K.v
/-- The complement of the orthogonal projection of the cyclic vector. -/
def residual : K.Space := K.v - K.regular

theorem regular_mem : K.regular ∈ K.continuousVectors := K.continuousVectors.starProjection_apply_mem _
theorem residual_mem_orthogonal : K.residual ∈ K.continuousVectorsᗮ :=
  K.continuousVectors.sub_starProjection_mem_orthogonal _

theorem residual_perp (w : K.Space) (hw : Continuous (fun z : ℂ => K.T z w)) :
    inner ℝ K.residual w = 0 := K.continuousVectors.starProjection_inner_eq_zero _ w hw

@[simp] theorem rot_regular (u : Circle) : K.rot u K.regular = K.regular := by
  simpa only [K.rot_v, regular] using (K.projection_rot u K.v).symm

@[simp] theorem rot_residual (u : Circle) : K.rot u K.residual = K.residual := by simp [residual]

theorem norm_residual_le : ‖K.residual‖ ≤ 1 := by
  simpa only [Submodule.starProjection_orthogonal_val, K.norm_v, regular, projection, residual] using
    (K.continuousVectorsᗮ.norm_starProjection_apply_le K.v)

theorem norm_regular_le : ‖K.regular‖ ≤ 1 := by
  simpa only [K.norm_v, regular, projection] using (K.continuousVectors.norm_starProjection_apply_le K.v)

/-- The coefficient of the ordinary-continuous projection is globally continuous. -/
theorem continuous_regular : Continuous (K.coefficient K.regular) :=
  ((K.mem_continuousVectors K.regular).mp K.regular_mem).inner continuous_const

/-- Coefficient decomposition even before using the local escape theorem. -/
theorem coefficient_split (z : ℂ) : K.F z = K.coefficient K.regular z + K.coefficient K.residual z := by
  have h₁ : inner ℝ (K.T z K.regular) K.residual = 0 :=
    K.residual_mem_orthogonal _ (K.T_mem_continuousVectors z K.regular_mem)
  have h₂ : inner ℝ (K.T z K.residual) K.regular = 0 := by
    rw [← (K.T (-z)).inner_map_map (K.T z K.residual) K.regular, ← K.T_add, neg_add_cancel, K.T_zero]
    exact K.residual_perp _ (K.T_mem_continuousVectors (-z) K.regular_mem)
  have hv : K.v = K.regular + K.residual := by simp [residual]
  rw [← K.coeff]
  conv_lhs => rw [hv, map_add, inner_add_left, inner_add_right, inner_add_right, h₁, h₂, add_zero, zero_add]
  rfl

/-- Sharp conditional endpoint: the only possible jump is a nonnegative spike of
known size, `‖residual‖²`. Escape is requested only away from zero. -/
theorem decomposition_of_lineEscape
    (he : ∀ r : ℂ, r ≠ 0 → HNGNS.LineEscapeAt (K.coefficient K.residual) r) (z : ℂ) :
    K.F z = K.coefficient K.regular z + if z = 0 then ‖K.residual‖^2 else 0 := by
  rw [K.coefficient_split]
  congr 1
  by_cases hz : z = 0
  · simp [hz]
  · rw [if_neg hz]
    exact K.coefficient_eq_zero_of_lineEscape _ K.norm_residual_le K.rot_residual z (he z hz)

/-- Continuity on the punctured plane from the precise line-escape hypothesis. -/
theorem continuousOn_off_zero_of_lineEscape
    (he : ∀ r : ℂ, r ≠ 0 → HNGNS.LineEscapeAt (K.coefficient K.residual) r) :
    ContinuousOn K.F ({0}ᶜ : Set ℂ) := by
  apply K.continuous_regular.continuousOn.congr
  intro z hz
  simpa only [if_neg (show z ≠ 0 from hz), add_zero] using K.decomposition_of_lineEscape he z

end
end HNGNS.Kernel

end

section

/-!
# From a normalized radial PSD pair kernel on `ℂ` to ordinary continuity off `0`

`Kernel.rep` implements the Euclidean representation API. Its `line_escape_sq` theorem
applies to the rotation-fixed orthogonal residual, so the conditional conclusion in
`GNSContinuous` holds with no remaining external mathematical hypothesis.
-/
namespace HNGNS
open Set
noncomputable section

namespace Kernel
variable (K : Kernel)

/-- The linear isometric representation associated to the kernel. No continuity of
`z ↦ T z` or `u ↦ rot u` is imposed or needed. -/
def rep : HNEscape.EuclideanRep K.Space where
  T := K.T
  T_zero := K.T_zero
  T_add := K.T_add
  rot := K.rot
  intertwine := K.intertwine

/-- The unit cyclic vector recovers the whole pair Gram in the Euclidean representation. -/
theorem realization : ‖K.v‖ = 1 ∧ (∀ u, K.rep.rot u K.v = K.v) ∧
    (∀ x y, inner ℝ (K.rep.T x K.v) (K.rep.T y K.v) = K.F (x-y)) ∧
    Dense (Submodule.span ℝ (Set.range (fun z => K.rep.T z K.v)) : Set K.Space) := by
  refine ⟨K.norm_v, K.rot_v, ?_, ?_⟩
  · intro x y
    simpa only [rep, K.T_v] using K.gram x y
  · simpa only [rep, K.T_v] using K.feature_total

/-- The independent plane escape theorem supplies exactly the only remaining
analytic input to the spectral bridge. -/
theorem residual_lineEscape (r : ℂ) (hr : r ≠ 0) : LineEscapeAt (K.coefficient K.residual) r :=
  K.rep.line_escape_sq K.residual K.rot_residual K.residual_perp r hr

/-- The residual coefficient vanishes at *every* nonzero argument. -/
theorem residual_zero {r : ℂ} (hr : r ≠ 0) : K.coefficient K.residual r = 0 :=
  K.coefficient_eq_zero_of_lineEscape _ K.norm_residual_le K.rot_residual r (K.residual_lineEscape r hr)

/-- Pointwise decomposition with explicit regular part and origin spike. -/
theorem decomposition (z : ℂ) :
    K.F z = K.coefficient K.regular z + if z = 0 then ‖K.residual‖^2 else 0 :=
  K.decomposition_of_lineEscape K.residual_lineEscape z

theorem continuous_plus_spike : ∃ (g : ℂ → ℝ) (a : ℝ), Continuous g ∧ 0 ≤ a ∧
    ∀ z, K.F z = g z + if z = 0 then a else 0 :=
  ⟨K.coefficient K.regular, ‖K.residual‖^2, K.continuous_regular, sq_nonneg _, K.decomposition⟩

theorem continuousOn_off_zero : ContinuousOn K.F ({0}ᶜ : Set ℂ) :=
  K.continuousOn_off_zero_of_lineEscape K.residual_lineEscape

theorem continuousAt_of_ne_zero {z : ℂ} (hz : z ≠ 0) : ContinuousAt K.F z :=
  K.continuousOn_off_zero.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hz)

end Kernel

/-- Unbundled endpoint with the usual finite-list positive semidefiniteness hypothesis;
no reference to representations or spectral objects is needed to apply it. -/
theorem continuousOn_off_zero (F : ℂ → ℝ) (h0 : F 0 = 1)
    (hrad : ∀ x y : ℂ, ‖x‖ = ‖y‖ → F x = F y)
    (hpos : ∀ {n : ℕ} (z : Fin n → ℂ) (a : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, a i * a j * F (z i - z j)) : ContinuousOn F ({0}ᶜ : Set ℂ) :=
  (Kernel.ofFinite F h0 hrad hpos).continuousOn_off_zero

end
end HNGNS

end

section

/-! # Optional adapter for the stationary finite-color pair law -/
namespace HNMean.Law
noncomputable section
variable {k : ℕ} (L : HNMean.Law k)

/-- Forget all finite-color data except the real positive semidefinite radial kernel. -/
def toGNSKernel : HNGNS.Kernel := ⟨L.F, L.zero, L.radial, L.psd_finsupp⟩

theorem continuousOn_off_zero : ContinuousOn L.F ({0}ᶜ : Set ℂ) := L.toGNSKernel.continuousOn_off_zero

theorem continuousAt_of_ne_zero {z : ℂ} (hz : z ≠ 0) : ContinuousAt L.F z :=
  L.toGNSKernel.continuousAt_of_ne_zero hz

theorem continuous_plus_spike : ∃ (g : ℂ → ℝ) (a : ℝ), Continuous g ∧ 0 ≤ a ∧
    ∀ z, L.F z = g z + if z = 0 then a else 0 := L.toGNSKernel.continuous_plus_spike

end
end HNMean.Law

end

section

/-! Finite net rounding of the stationary pair kernel: arbitrarily small bounded-window
unit-circle defect for Borel colorings, with no regularity of the initial coloring. -/
namespace HNMean.Grid
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology Interval

private theorem snap_finite (s : Finset ℂ) (δ : ℝ) :
    ∃ f : ℂ → ℂ, Measurable f ∧ (∀ x, f x ∈ insert (0 : ℂ) s) ∧
      ∀ x, (∃ y ∈ s, dist x y < δ) → dist x (f x) < δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, measurable_const, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨f,hfm,hfs,hfd⟩ := ih
    refine ⟨fun x => if x ∈ ball a δ then a else f x,
      Measurable.ite isOpen_ball.measurableSet measurable_const hfm, ?_, ?_⟩
    · intro x
      dsimp only
      split_ifs
      · simp
      · have hb := hfs x; simp only [Finset.mem_insert] at *; tauto
    · rintro x ⟨y,hy,hxy⟩
      dsimp only
      split_ifs with hx
      · exact hx
      · apply hfd x; exact ⟨y, (Finset.mem_insert.mp hy).resolve_left (fun e => hx (e ▸ hxy)), hxy⟩

private theorem snap (R δ : ℝ) (hd : 0 < δ) :
    ∃ (s : Finset ℂ) (f : ℂ → s), Measurable f ∧
      ∀ x ∈ closedBall (0 : ℂ) R, dist x ((f x : s) : ℂ) < δ := by
  classical
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp (isCompact_closedBall (0 : ℂ) R).totallyBounded δ hd
  obtain ⟨f,hf,hft,hfd⟩ := snap_finite ht.toFinset δ
  refine ⟨insert 0 ht.toFinset, fun x => ⟨f x,hft x⟩,hf.subtype_mk, ?_⟩
  intro x hx; apply hfd
  simpa only [mem_iUnion, Set.Finite.mem_toFinset, exists_prop, mem_ball] using hcov hx

private abbrev D (R : ℝ) := closedBall (0 : ℂ) R
private abbrev A := Ioc (0 : ℝ) (2 * Real.pi)
private abbrev M (R : ℝ) := (volume.restrict (D R)).prod (volume.restrict A)
private instance (R : ℝ) : IsFiniteMeasure (volume.restrict (D R)) := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne

private def ink {k : ℕ} (c : ℂ → Fin k) (i : Fin k) : ℂ → ℝ := (c ⁻¹' {i}).indicator 1
private def hit {k : ℕ} (c : ℂ → Fin k) (p : ℂ × ℝ) : ℝ := same (c p.1) (c (circleMap p.1 1 p.2))

@[fun_prop] private theorem hit_measurable {k : ℕ} {c : ℂ → Fin k} (hc : Measurable c) : Measurable (hit c) := by
  have hco : Measurable fun p : ℂ × ℝ => circleMap p.1 1 p.2 := by
    unfold circleMap; fun_prop
  unfold hit same
  exact Measurable.ite (measurableSet_eq_fun (hc.comp measurable_fst) (hc.comp hco)) measurable_const measurable_const

private theorem hit_integrable {k : ℕ} {c : ℂ → Fin k} (hc : Measurable c) (R : ℝ) : Integrable (hit c) (M R) := by
  apply (integrable_const (μ:=M R) (1:ℝ)).mono' (hit_measurable hc).aestronglyMeasurable
  exact .of_forall fun p => by unfold hit same; split <;> norm_num

private theorem hit_to_circle {k : ℕ} {c : ℂ → Fin k} (hc : Measurable c) (R : ℝ) :
    (∫ x in D R, ∑ i, ink c i x * Real.circleAverage (ink c i) x 1) =
    (2 * Real.pi)⁻¹ * ∫ p, hit c p ∂M R := by
  classical
  have h (x : ℂ) : (∑ i, ink c i x * Real.circleAverage (ink c i) x 1) =
      (2*Real.pi)⁻¹ * ∫ t in A, hit c (x,t) := by
    rw [Finset.sum_eq_single (c x)]
    · simp only [ink,Set.indicator_of_mem (show x ∈ c ⁻¹' {c x} from rfl),Pi.one_apply,one_mul,
        Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
      congr 1; apply setIntegral_congr_fun measurableSet_Ioc
      intro t _; simp [hit,same,Set.indicator, eq_comm]
    · intro i _ hi; simp [ink, Set.indicator, Ne.symm hi]
    · simp
  simp_rw [h]; rw [integral_const_mul,integral_prod _ (hit_integrable hc R)]

private theorem near {k : ℕ} (L : Law k) (ε : ℝ) (he : 0 < ε) : ∃ δ > (0:ℝ),
    ∀ z : ℂ, |‖z‖ - 1| < δ → L.F z ≤ ε := by
  have hc := L.continuousAt_of_ne_zero (show (1:ℂ) ≠ 0 by norm_num)
  obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp hc ε he
  refine ⟨δ,hδ,fun z hz => ?_⟩
  have hr : L.F z = L.F (‖z‖ : ℂ) := L.radial _ _ (by simp)
  rw [hr]
  have b := H (x := (‖z‖ : ℂ)) (by simpa [Complex.dist_eq,← Complex.ofReal_one, ←Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hz)
  rw [L.unit (1 : ℂ) (by simp), Real.dist_eq, sub_zero, abs_of_nonneg (L.nonneg _)] at b
  exact b.le

/-- Given a stationary color law from an arbitrary proper coloring, round to finitely many
Borel cells and bound the product-measure defect over each physical disk. -/
theorem low_product {k : ℕ} (c : ℂ → Fin k) (hc : Proper c) (R ε : ℝ) (he : 0 < ε) :
    ∃ d : ℂ → Fin k, Measurable d ∧ (∫ p, hit d p ∂M R) ≤ (M R).real univ * ε := by
  classical
  let L := lawOfProper c hc
  have ho := lawOfProper_orbitLimit c hc
  obtain ⟨δ,hδ,hnear⟩ := near L ε he
  obtain ⟨S,e,heM,heδ⟩ := snap (R+1) (δ/3) (by positivity)
  obtain ⟨s,w,hpos,hsum,hval⟩ := ho.realize_finset S
  let d (g : Motion) (z : ℂ) := c (rigid g (e z))
  have hdm (g) : Measurable (d g) := (measurable_of_finite fun b : S => c (rigid g b)).comp heM
  have hp (x : ℂ) (hx : x ∈ D R) (t : ℝ) : ∑ g ∈ s, w g * hit (d g) (x,t) ≤ ε := by
    let y := circleMap x 1 t
    have hy : dist y x = 1 := circleMap_mem_sphere _ (by norm_num) _
    have hx' : x ∈ closedBall (0:ℂ) (R+1) := by simp only [D,Metric.mem_closedBall] at *; linarith
    have hy' : y ∈ closedBall (0:ℂ) (R+1) := by
      refine (dist_triangle _ x _).trans ?_; rw [hy]; have hb : dist x 0 ≤ R := hx; linarith
    have hb := hval (e x) (e x).property (e y) (e y).property
    change ∑ g ∈ s, w g * same (c (rigid g (e x))) (c (rigid g (e y))) ≤ ε
    rw [hb]; apply hnear
    rw [← dist_eq_norm, ← hy, dist_comm y x];
    have ht := dist_dist_dist_le ((e x : S):ℂ) ((e y : S):ℂ) x y
    rw [Real.dist_eq] at ht
    have h1 := heδ x hx'; have h2 := heδ y hy'
    rw [dist_comm x _] at h1
    rw [dist_comm y _] at h2
    linarith
  have hI : (∫ p, (∑ g ∈ s, w g * hit (d g) p) ∂M R) ≤ (M R).real univ * ε := by
    rw [← smul_eq_mul, ← integral_const]
    apply integral_mono_ae (integrable_finsetSum _ (fun g _ => (hit_integrable (hdm g) R).const_mul _)) (integrable_const _)
    apply Filter.Eventually.mono ((Measure.ae_prod_iff_ae_ae (p := fun p : ℂ × ℝ => p.1 ∈ D R) (measurable_fst measurableSet_closedBall)).2 ?_)
    · exact fun p hx => hp p.1 hx p.2
    · filter_upwards [ae_restrict_mem (μ := volume) (s := D R) measurableSet_closedBall] with x hx
      exact .of_forall fun _ => hx
  rw [integral_finsetSum _ (fun g _ => (hit_integrable (hdm g) R).const_mul _)] at hI
  simp_rw [integral_const_mul] at hI
  obtain ⟨g,hg,hg'⟩ : ∃ g ∈ s, ∫ p, hit (d g) p ∂M R ≤ (M R).real univ * ε := by
    by_contra! H
    have hne : ∃ g ∈ s, 0 < w g := by
      by_contra! hn; have hzero := Finset.sum_congr rfl (fun a ha => le_antisymm (hn a ha) (hpos a ha))
      simp [hsum] at hzero
    obtain ⟨g,hg,hw⟩ := hne
    have Hlt := Finset.sum_lt_sum (fun a ha => mul_le_mul_of_nonneg_left (H a ha).le (hpos a ha))
      ⟨g,hg,mul_lt_mul_of_pos_left (H g hg) hw⟩
    rw [← Finset.sum_mul, hsum, one_mul] at Hlt
    linarith
  exact ⟨d g, hdm g, hg'⟩

/-- Each disk admits a finite Borel coloring having arbitrarily small integrated
same-color probability across physical unit displacements. -/
theorem low_circle {k : ℕ} (c : ℂ → Fin k) (hc : Proper c) (R η : ℝ) (hη : 0 < η) :
    ∃ d : ℂ → Fin k, Measurable d ∧
      (∫ x in closedBall (0 : ℂ) R, ∑ i : Fin k,
        (d ⁻¹' {i}).indicator (1 : ℂ → ℝ) x *
        Real.circleAverage ((d ⁻¹' {i}).indicator (1 : ℂ → ℝ)) x 1) ≤ η := by
  let m := (M R).real univ
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hmp : 0 < m + 1 := by linarith
  have hτ := Real.two_pi_pos
  let u := 2 * Real.pi * η / (m+1)
  have hu : 0 < u := div_pos (mul_pos hτ hη) hmp
  obtain ⟨d,hd,H⟩ := low_product c hc R u hu
  refine ⟨d,hd, ?_⟩
  change (∫ x in D R, ∑ i, ink d i x * Real.circleAverage (ink d i) x 1) ≤ η
  rw [hit_to_circle hd R]
  apply (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hτ.le)).trans
  change (2*Real.pi)⁻¹ * (m * u) ≤ η
  dsimp [u]
  field_simp
  nlinarith [mul_nonneg hτ.le hη.le]

end
end HNMean.Grid

end

section

/-! The original graph uses the subtype of all points of `EuclideanSpace ℝ (Fin 2)`.
Here we apply the grid theorem to complex coordinates, using the explicit isometry. -/
namespace HNMean.Grid
noncomputable section
open MeasureTheory Metric

/-- Low defect Borel colorings on an exhaustion by disks, for the precise graph
from the problem statement. -/
theorem approximate_of_chromatic_le {k : ℕ}
    (h : (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber ≤ k) :
    ∀ n : ℕ, 0 < n → ∃ d : ℂ → Fin k, Measurable d ∧
      (∫ x in closedBall (0 : ℂ) (n : ℝ), ∑ i : Fin k,
        (d ⁻¹' {i}).indicator (1 : ℂ → ℝ) x *
        Real.circleAverage ((d ⁻¹' {i}).indicator (1 : ℂ → ℝ)) x 1) ≤ 1 / (n : ℝ) := by
  obtain ⟨C⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp h
  let e := Complex.orthonormalBasisOneI.repr
  let p (x : ℂ) : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := ⟨e x, Set.mem_univ _⟩
  have hdist (x y : ℂ) : dist (p x) (p y) = ‖x-y‖ := (e.dist_map x y).trans (dist_eq_norm x y)
  have hc : Proper (fun x ↦ C (p x)) := fun a b hab ↦
    C.valid (show dist (p a) (p b) = 1 from (hdist a b).trans hab)
  intro n hn
  exact low_circle _ hc n (1/(n:ℝ)) (by positivity)

end
end HNMean.Grid

end
