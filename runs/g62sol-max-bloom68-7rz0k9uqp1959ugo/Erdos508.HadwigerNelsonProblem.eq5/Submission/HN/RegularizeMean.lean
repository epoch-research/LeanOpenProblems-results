import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Right invariant means for discrete metabelian groups

The functions averaged here are arbitrary bounded functions, with no measurability
assumption. The construction of the mean for a commutative group uses Cesàro
averages and Mathlib's Riesz extension theorem for an ordered real vector space.
-/

namespace HN.Regularize

open Set Function

/-- Riesz extension with the initial ordered subspace presented by an injective linear map. -/
theorem exists_positive_extension {D E : Type*} [AddCommGroup D] [Module ℝ D]
    [AddCommGroup E] [Module ℝ E] (s : PointedCone ℝ E) (j : D →ₗ[ℝ] E)
    (hj : Injective j) (L : D →ₗ[ℝ] ℝ) (hpos : ∀ x, j x ∈ s → 0 ≤ L x)
    (hcof : ∀ y, ∃ x, j x + y ∈ s) :
    ∃ I : E →ₗ[ℝ] ℝ, (∀ x, I (j x) = L x) ∧ ∀ y ∈ s, 0 ≤ I y := by
  let e := LinearEquiv.ofInjective j hj
  let p : E →ₗ.[ℝ] ℝ := ⟨j.range, L.comp e.symm.toLinearMap⟩
  have hval (x : D) : (e x : E) = j x := rfl
  have hp (x : D) : p (e x) = L x := by
    change L (e.symm (e x)) = L x
    rw [e.symm_apply_apply]
  obtain ⟨I, hI, hIpos⟩ := riesz_extension s p (by
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (hp x).symm ▸ hpos x (by simpa only [hval] using hy)) (by
    intro y
    obtain ⟨x, hx⟩ := hcof y
    exact ⟨e x, by simpa only [hval] using hx⟩)
  exact ⟨I, fun x => (hI (e x)).trans (hp x), hIpos⟩


/-- The vector space of all bounded real-valued functions on a type. -/
def boundedFunctions (X : Type*) : Submodule ℝ (X → ℝ) where
  carrier := {f | ∃ B : ℝ, ∀ x, |f x| ≤ B}
  zero_mem' := ⟨0, fun _ => by simp⟩
  add_mem' := by
    rintro f g ⟨B, hB⟩ ⟨C, hC⟩
    exact ⟨B + C, fun x => (abs_add_le (f x) (g x)).trans (add_le_add (hB x) (hC x))⟩
  smul_mem' := by
    rintro r f ⟨B, hB⟩
    refine ⟨|r| * B, fun x => ?_⟩
    change |r * f x| ≤ |r| * B
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg r)

abbrev BoundedFunctions (X : Type*) := ↥(boundedFunctions X)

namespace BoundedFunctions

variable {X Y : Type*}

/-- Package a function and a uniform absolute bound. -/
def ofBound (f : X → ℝ) (B : ℝ) (h : ∀ x, |f x| ≤ B) : BoundedFunctions X := ⟨f, ⟨B, h⟩⟩

/-- Constant bounded functions. -/
def const (r : ℝ) : BoundedFunctions X := ofBound (fun _ => r) |r| (fun _ => le_rfl)

@[simp] theorem const_apply (r : ℝ) (x : X) : (const r : BoundedFunctions X).1 x = r := rfl

/-- Contravariant pullback of bounded functions; the map need not be measurable. -/
def precomp (h : Y → X) : BoundedFunctions X →ₗ[ℝ] BoundedFunctions Y where
  toFun f := ⟨f.1 ∘ h, let ⟨B, hB⟩ := f.2; ⟨B, fun y => hB (h y)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem precomp_apply (h : Y → X) (f : BoundedFunctions X) (y : Y) :
    (precomp h f).1 y = f.1 (h y) := rfl

@[ext] theorem ext {f g : BoundedFunctions X} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (funext h)

end BoundedFunctions

open BoundedFunctions

/-- A positive normalized real linear functional on all bounded functions on `G`,
invariant under precomposition by each right translation. -/
structure RightMean (G : Type*) [Mul G] where
  toLinearMap : BoundedFunctions G →ₗ[ℝ] ℝ
  nonneg : ∀ f, (∀ x, 0 ≤ f.1 x) → 0 ≤ toLinearMap f
  normalized : toLinearMap (const 1) = 1
  invariant : ∀ (h : G) f, toLinearMap (precomp (· * h) f) = toLinearMap f

namespace RightMean

variable {G : Type*} [Mul G] (M : RightMean G)

@[simp] theorem map_const (r : ℝ) : M.toLinearMap (const r) = r := by
  have h : (const r : BoundedFunctions G) = r • const 1 := by
    apply BoundedFunctions.ext
    intro x
    change r = r * 1
    rw [mul_one]
  rw [h, map_smul, M.normalized, smul_eq_mul, mul_one]

theorem mono {f g : BoundedFunctions G} (h : ∀ x, f.1 x ≤ g.1 x) :
    M.toLinearMap f ≤ M.toLinearMap g := by
  have hn := M.nonneg (g - f) (fun x => sub_nonneg.mpr (h x))
  rwa [map_sub, sub_nonneg] at hn

theorem abs_le_of_bound {f : BoundedFunctions G} {B : ℝ} (h : ∀ x, |f.1 x| ≤ B) :
    |M.toLinearMap f| ≤ B := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · simpa only [map_const] using M.mono (f := const (-B)) (g := f) fun x => (abs_le.mp (h x)).1
  · simpa only [map_const] using M.mono (f := f) (g := const B) fun x => (abs_le.mp (h x)).2

end RightMean

section Commutative

variable {G : Type*} [Group G]

private def shift (g : G) : Module.End ℝ (BoundedFunctions G) := precomp (· * g)

private noncomputable def cesaro (g : G) (n : ℕ) : Module.End ℝ (BoundedFunctions G) :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, shift (g ^ i)

private def eval (x : G) : BoundedFunctions G →ₗ[ℝ] ℝ where
  toFun f := f.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem cesaro_apply (g : G) (n : ℕ) (f : BoundedFunctions G) (x : G) :
    (cesaro g n f).1 x = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f.1 (x * g ^ i) := by
  change eval x (cesaro g n f) = _
  simp [cesaro, LinearMap.sum_apply, eval, shift]

private def shiftAlgebra (G : Type*) [Group G] : Subalgebra ℝ (Module.End ℝ (BoundedFunctions G)) :=
  Algebra.adjoin ℝ (range (shift (G := G)))

private theorem shiftAlgebra_commute [IsMulCommutative G] {A B : Module.End ℝ (BoundedFunctions G)}
    (hA : A ∈ shiftAlgebra G) (hB : B ∈ shiftAlgebra G) : Commute A B := by
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hB
  rintro _ ⟨g, rfl⟩
  symm
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hA
  rintro _ ⟨h, rfl⟩
  apply LinearMap.ext
  intro f
  apply BoundedFunctions.ext
  intro x
  change f.1 ((x * g) * h) = f.1 ((x * h) * g)
  rw [mul_assoc, mul_assoc, mul_comm' g h]

private structure IsAverage (A : Module.End ℝ (BoundedFunctions G)) : Prop where
  mem_alg : A ∈ shiftAlgebra G
  nonneg : ∀ f : BoundedFunctions G, (∀ x, 0 ≤ f.1 x) → ∀ x, 0 ≤ (A f).1 x
  const_apply : ∀ r : ℝ, A (const r) = const r

private theorem isAverage_one : IsAverage (1 : Module.End ℝ (BoundedFunctions G)) :=
  ⟨(shiftAlgebra G).one_mem, fun _ hf => hf, fun _ => rfl⟩

private theorem IsAverage.mul {A B : Module.End ℝ (BoundedFunctions G)}
    (hA : IsAverage A) (hB : IsAverage B) : IsAverage (A * B) where
  mem_alg := (shiftAlgebra G).mul_mem hA.mem_alg hB.mem_alg
  nonneg _ hf := hA.nonneg _ (hB.nonneg _ hf)
  const_apply r := by rw [Module.End.mul_apply, hB.const_apply, hA.const_apply]

private theorem isAverage_cesaro (g : G) {n : ℕ} (hn : 0 < n) : IsAverage (cesaro g n) where
  mem_alg := (shiftAlgebra G).smul_mem ((shiftAlgebra G).sum_mem fun i _ =>
    Algebra.subset_adjoin (mem_range_self (g ^ i))) _
  nonneg f hf x := by
    rw [cesaro_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ => hf _)
  const_apply r := by
    apply BoundedFunctions.ext
    intro x
    rw [cesaro_apply]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [← mul_assoc, inv_mul_cancel₀ hnR]

private theorem IsAverage.lower {A : Module.End ℝ (BoundedFunctions G)} (hA : IsAverage A)
    (f : BoundedFunctions G) (b : ℝ) (hf : ∀ x, b ≤ f.1 x) (x : G) : b ≤ (A f).1 x := by
  have h := hA.nonneg (f - const b) (fun y => sub_nonneg.mpr (hf y)) x
  rw [map_sub, hA.const_apply] at h
  exact sub_nonneg.mp h

/-- A bounded function is in this cone if averaging makes its uniform lower
bound arbitrarily close to nonnegative. Commutativity allows a common average
for any two tests. -/
private def averagingCone (G : Type*) [Group G] [IsMulCommutative G] :
    PointedCone ℝ (BoundedFunctions G) where
  carrier := {f | ∀ ε : ℝ, 0 < ε → ∃ A : Module.End ℝ (BoundedFunctions G),
    IsAverage A ∧ ∀ x, -ε ≤ (A f).1 x}
  zero_mem' ε hε := ⟨1, isAverage_one, fun _ => neg_nonpos.mpr hε.le⟩
  add_mem' := by
    intro f g hf hg ε hε
    obtain ⟨A, hA, hAf⟩ := hf (ε / 2) (by positivity)
    obtain ⟨B, hB, hBg⟩ := hg (ε / 2) (by positivity)
    refine ⟨B * A, hB.mul hA, fun x => ?_⟩
    have h₁ := hB.lower _ _ hAf x
    have h₂ := hA.lower _ _ hBg x
    change -(ε / 2) ≤ ((A * B) g).1 x at h₂
    rw [show A * B = B * A from (shiftAlgebra_commute hA.mem_alg hB.mem_alg).eq] at h₂
    rw [map_add]
    change -ε ≤ (B (A f)).1 x + ((B * A) g).1 x
    linarith
  smul_mem' := by
    intro ⟨r, hr⟩ f hf ε hε
    rcases eq_or_lt_of_le' hr with rfl | hr'
    · refine ⟨1, isAverage_one, fun x => ?_⟩
      simp [hε.le]
    · obtain ⟨A, hA, hAf⟩ := hf (ε / r) (div_pos hε hr')
      refine ⟨A, hA, fun x => ?_⟩
      change -ε ≤ (A (r • f)).1 x
      rw [map_smul]
      change -ε ≤ r * (A f).1 x
      have h := mul_le_mul_of_nonneg_left (hAf x) hr
      rwa [← neg_div, mul_comm r, div_mul_cancel₀ _ hr'.ne'] at h

variable [IsMulCommutative G]

private theorem mem_averagingCone_of_nonneg (f : BoundedFunctions G) (hf : ∀ x, 0 ≤ f.1 x) :
    f ∈ averagingCone G :=
  fun _ hε => ⟨1, isAverage_one, fun x => (neg_nonpos.mpr hε.le).trans (hf x)⟩

private theorem const_nonneg_of_mem_averagingCone (r : ℝ) (h : const r ∈ averagingCone G) :
    0 ≤ r := by
  by_contra! hr
  obtain ⟨A, hA, hAl⟩ := h (-r / 2) (by linarith)
  have hx := hAl 1
  rw [hA.const_apply, BoundedFunctions.const_apply] at hx
  linarith

omit [IsMulCommutative G] in
private theorem cesaro_shift_difference (g : G) (f : BoundedFunctions G) (n : ℕ) (x : G) :
    (cesaro g n (shift g f - f)).1 x = (n : ℝ)⁻¹ * (f.1 (x * g ^ n) - f.1 x) := by
  rw [cesaro_apply]
  congr 1
  simpa [shift, ← mul_assoc, pow_succ] using
    (Finset.sum_range_sub (fun i => f.1 (x * g ^ i)) n)

omit [IsMulCommutative G] in
private theorem shift_difference_small (g : G) (f : BoundedFunctions G) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Module.End ℝ (BoundedFunctions G), IsAverage A ∧
      ∀ x, |(A (shift g f - f)).1 x| ≤ ε := by
  obtain ⟨B, hB⟩ := f.2
  have hB₀ := (abs_nonneg _).trans (hB 1)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * B / ε)
  have hn' : (0 : ℝ) < n := (div_nonneg (by positivity) hε.le).trans_lt hn
  refine ⟨cesaro g n, isAverage_cesaro g (Nat.cast_pos.mp hn'), fun x => ?_⟩
  calc
    |(cesaro g n (shift g f - f)).1 x|
      = (n : ℝ)⁻¹ * |f.1 (x * g ^ n) - f.1 x| := by
        rw [cesaro_shift_difference, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
    _ ≤ (n : ℝ)⁻¹ * (2 * B) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [abs_sub (f.1 (x * g ^ n)) (f.1 x), hB (x * g ^ n), hB x]
    _ ≤ ε := by
      rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hn']
      exact (div_lt_iff₀ hε |>.mp hn).le.trans_eq (mul_comm _ _)

/-- The discrete right invariant mean for a commutative group. No enumeration
and no topological assumptions are needed. -/
theorem RightMean.exists_of_commutative (G : Type*) [Group G] [IsMulCommutative G] :
    Nonempty (RightMean G) := by
  let j : ℝ →ₗ[ℝ] BoundedFunctions G :=
    { toFun := const
      map_add' := fun _ _ => BoundedFunctions.ext fun _ => rfl
      map_smul' := fun _ _ => BoundedFunctions.ext fun _ => rfl }
  have hj : Injective j := fun _ _ h => congrArg (fun f : BoundedFunctions G => f.1 1) h
  obtain ⟨I, hI, hIp⟩ := exists_positive_extension (averagingCone G) j hj LinearMap.id
    (fun r hr => const_nonneg_of_mem_averagingCone r hr) (by
      intro f
      obtain ⟨B, hB⟩ := f.2
      exact ⟨B, mem_averagingCone_of_nonneg _ fun x => by
        change 0 ≤ B + f.1 x
        linarith [neg_abs_le (f.1 x), hB x]⟩)
  refine ⟨⟨I, fun f hf => hIp f (mem_averagingCone_of_nonneg f hf), hI 1, ?_⟩⟩
  intro g f
  have hp : shift g f - f ∈ averagingCone G := fun ε hε => by
    obtain ⟨A, hA, hAf⟩ := shift_difference_small g f ε hε
    exact ⟨A, hA, fun x => (abs_le.mp (hAf x)).1⟩
  have hn : -(shift g f - f) ∈ averagingCone G := fun ε hε => by
    obtain ⟨A, hA, hAf⟩ := shift_difference_small g f ε hε
    refine ⟨A, hA, fun x => ?_⟩
    rw [map_neg]
    exact neg_le_neg ((abs_le.mp (hAf x)).2)
  have h₁ := hIp _ hp
  have h₂ := hIp _ hn
  rw [map_sub] at h₁
  rw [map_neg, map_sub] at h₂
  change I (shift g f) = I f
  linarith

end Commutative

section Extension

variable {G Q : Type*} [Group G] [Group Q]

/-- Right invariant means pass from a kernel and quotient to the whole group.
We first average `n ↦ f(n * s(q))` and then average over `q`. -/
theorem RightMean.exists_of_surjective (φ : G →* Q) (hφ : Surjective φ)
    (N : RightMean φ.ker) (M : RightMean Q) : Nonempty (RightMean G) := by
  obtain ⟨s, hs⟩ := hφ.hasRightInverse
  let A (f : BoundedFunctions G) (q : Q) := N.toLinearMap (precomp (fun n : φ.ker => n.1 * s q) f)
  let B : BoundedFunctions G →ₗ[ℝ] BoundedFunctions Q :=
    { toFun := fun f => ⟨A f, by
        obtain ⟨C, hC⟩ := f.2
        exact ⟨C, fun q => N.abs_le_of_bound fun n => hC (n.1 * s q)⟩⟩
      map_add' := fun f g => BoundedFunctions.ext fun q => by
        change A (f + g) q = A f q + A g q
        simp only [A, map_add]
      map_smul' := fun c f => BoundedFunctions.ext fun q => by
        change A (c • f) q = c • A f q
        simp only [A, map_smul] }
  refine ⟨⟨M.toLinearMap.comp B, ?_, ?_, ?_⟩⟩
  · intro f hf
    exact M.nonneg (B f) fun q => N.nonneg _ fun n => hf (n.1 * s q)
  · have hB : B (const 1) = const 1 := BoundedFunctions.ext fun q => N.normalized
    change M.toLinearMap (B (const 1)) = 1
    rw [hB, M.normalized]
  · intro h f
    have hB : B (precomp (· * h) f) = precomp (· * φ h) (B f) := by
      apply BoundedFunctions.ext
      intro q
      let k : φ.ker := ⟨s q * h * (s (q * φ h))⁻¹, by
        apply MonoidHom.mem_ker.mpr
        simp [hs q, hs (q * φ h)]⟩
      have hk (n : φ.ker) : (n.1 * s q) * h = (n * k).1 * s (q * φ h) := by
        change (n.1 * s q) * h = (n.1 * (s q * h * (s (q * φ h))⁻¹)) * s (q * φ h)
        group
      change A (precomp (· * h) f) q = A f (q * φ h)
      have hinner : precomp (fun n : φ.ker => n.1 * s q) (precomp (· * h) f) =
          precomp (· * k) (precomp (fun n : φ.ker => n.1 * s (q * φ h)) f) :=
        BoundedFunctions.ext fun n => congrArg f.1 (hk n)
      simpa only [A, hinner] using N.invariant k (precomp (fun n : φ.ker => n.1 * s (q * φ h)) f)
    exact (congrArg M.toLinearMap hB).trans (M.invariant (φ h) (B f))

/-- A group with a commutative kernel and commutative quotient admits a right
invariant mean, considered as a discrete group. -/
theorem RightMean.exists_of_commutative_quotient (φ : G →* Q) (hφ : Surjective φ)
    [IsMulCommutative φ.ker] [IsMulCommutative Q] : Nonempty (RightMean G) := by
  obtain ⟨N⟩ := RightMean.exists_of_commutative φ.ker
  obtain ⟨M⟩ := RightMean.exists_of_commutative Q
  exact RightMean.exists_of_surjective φ hφ N M

end Extension

end HN.Regularize
