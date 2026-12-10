import Submission.RadicalLattice

/-! # Integral multipliers for square-root directions

All square-root directions for a finite family share one integer denominator. After
clearing it, multiplication by a direction is an integer matrix independent of the
reduction prime. The additive coordinate reductions are left eigenmaps of these
matrices. For two primes these eigenvalue identities therefore hold in a single
coordinate system. -/

noncomputable section
namespace Erdos66.RadicalLattice
open Module

section General
variable {S : Type*} [CommRing S] {l : ℕ}

/-- Multiplication by an order element, transported to its integral coordinate lattice. -/
def basisMul (b : Basis (Fin l) ℤ S) (y : S) : (Fin l → ℤ) →ₗ[ℤ] (Fin l → ℤ) :=
  b.equivFun.toLinearMap.comp (((Algebra.lmul ℤ S) y).comp b.equivFun.symm.toLinearMap)

theorem coordRed_basisMul {p : ℕ} (b : Basis (Fin l) ℤ S) (φ : S →+* ZMod p)
    (y : S) (v : Fin l → ℤ) : coordRed b φ (basisMul b y v) = φ y * coordRed b φ v := by
  change φ (b.equivFun.symm (b.equivFun (y * b.equivFun.symm v))) = φ y * φ (b.equivFun.symm v)
  rw [b.equivFun.symm_apply_apply, map_mul]

/-- A uniform coordinate bound for a fixed finite collection of multipliers. -/
theorem exists_mul_height_constant {ι : Type*} [Fintype ι] (b : Basis (Fin l) ℤ S)
    (γ : ι → S) : ∃ C : ℤ, 0 < C ∧ ∀ t (v : Fin l → ℤ) (H : ℤ),
      0 ≤ H → (∀ i, |v i| ≤ H) → ∀ i, |basisMul b (γ t) v i| ≤ C * H := by
  classical
  let M t := Algebra.leftMulMatrix b (γ t)
  let C : ℤ := 1 + ∑ t : ι, ∑ i : Fin l, ∑ j : Fin l, |M t i j|
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro t v H hH hv i
  have hM : (M t).mulVec v = basisMul b (γ t) v := by
    change (Algebra.leftMulMatrix b (γ t)).mulVec v = b.equivFun (γ t * b.equivFun.symm v)
    convert! Algebra.leftMulMatrix_mulVec_repr b (γ t) (b.equivFun.symm v) using 2
    exact (b.equivFun.apply_symm_apply v).symm
  rw [← hM]
  change |∑ j, M t i j * v j| ≤ _
  have hrow : ∑ j, |M t i j| ≤ C := by
    calc
      _ ≤ ∑ i', ∑ j : Fin l, |M t i' j| := Finset.single_le_sum
        (f := fun i' => ∑ j, |M t i' j|) (by intros; positivity) (Finset.mem_univ i)
      _ ≤ ∑ t', ∑ i' : Fin l, ∑ j : Fin l, |M t' i' j| := Finset.single_le_sum
        (f := fun t' => ∑ i', ∑ j, |M t' i' j|) (by intros; positivity) (Finset.mem_univ t)
      _ ≤ C := by dsimp [C]; omega
  calc
    _ ≤ ∑ j, |M t i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M t i j| * H := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j, |M t i j|) * H := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hrow hH

/-- No two different elements of a fixed finite subset can coalesce under a sufficiently
large prime-field reduction, independently of the signs chosen on all roots. -/
theorem exists_injOn_reductions [IsDomain S] (b : Basis (Fin l) ℤ S) (s : Finset S) :
    ∃ N : ℕ, ∀ p > N, ∀ φ : S →+* ZMod p, Set.InjOn φ s := by
  classical
  refine ⟨∑ x ∈ s, ∑ y ∈ s, (Algebra.norm ℤ (x-y)).natAbs, ?_⟩
  intro p hp φ x hx y hy h
  by_contra hne
  have he : φ (x-y) = 0 := by rw [map_sub,h, sub_self]
  have hd := Int.le_abs_of_dvd ((Algebra.norm_ne_zero_iff_of_basis b).mpr (sub_ne_zero.mpr hne))
    (dvd_norm_of_map_zero b φ he)
  have hd' : p ≤ (Algebra.norm ℤ (x-y)).natAbs := by
    exact_mod_cast (show (p : ℤ) ≤ ((Algebra.norm ℤ (x-y)).natAbs : ℤ) by simpa using hd)
  have h₁ : (Algebra.norm ℤ (x-y)).natAbs ≤ ∑ y' ∈ s, (Algebra.norm ℤ (x-y')).natAbs :=
    Finset.single_le_sum (f := fun y' => (Algebra.norm ℤ (x-y')).natAbs) (fun _ _ => Nat.zero_le _) hy
  have h₂ : (∑ y' ∈ s, (Algebra.norm ℤ (x-y')).natAbs) ≤ _ := Finset.single_le_sum
    (f := fun x' => ∑ y' ∈ s, (Algebra.norm ℤ (x'-y')).natAbs) (fun _ _ => Nat.zero_le _) hx
  omega

end General

section Directions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a b ν : ι → ℕ)

/-- Each radicand associated to a direction is integral; adjoin just these actual roots. -/
def dirRad (i : ι) : ℕ := ν i * a i * b i

def dirRoot (i : ι) : ℝ := Real.sqrt (dirRad a b ν i)

abbrev dirOrder := rootOrder (dirRoot a b ν)

/-- `γᵢ` is `L * sqrt(νᵢ bᵢ / aᵢ)`, where `L` is the common product of all denominators. -/
def dirMul (i : ι) : dirOrder a b ν :=
  ((∏ j ∈ Finset.univ.erase i, a j : ℕ) : dirOrder a b ν) * rootIn (dirRoot a b ν) i

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem dirRoot_sq (i : ι) : dirRoot a b ν i ^ 2 = (dirRad a b ν i : ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg _)

theorem dirMul_sq (i : ι) : dirMul a b ν i ^ 2 * (a i : dirOrder a b ν) =
    (∏ j, a j : ℕ) ^ 2 * (ν i : dirOrder a b ν) * b i := by
  have hs : (rootIn (dirRoot a b ν) i : dirOrder a b ν)^2 = dirRad a b ν i :=
    Subtype.ext (dirRoot_sq a b ν i)
  rw [dirMul, mul_pow, hs, dirRad]
  have h := Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i)
  rw [← h]
  push_cast
  ring

/-- Both prime reductions yield the right square-root directions, up to the common factor
`L`, so an arbitrary nonzero common scale can absorb all cleared denominators. -/
theorem red_dirMul_sq (p : ℕ) (φ : dirOrder a b ν →+* ZMod p) (i : ι) :
    φ (dirMul a b ν i)^2 * (a i : ZMod p) = (∏ j, a j : ℕ)^2 * (ν i : ZMod p) * b i := by
  simpa only [map_mul,map_pow,map_natCast] using congrArg φ (dirMul_sq a b ν i)

/-- Reduced directions associated to different `a` with fixed nonzero `s = a+b` and
fixed `ν` cannot agree, even up to sign. -/
theorem ne_dirMul_sq {p : ℕ} [Fact p.Prime] (φ : dirOrder a b ν →+* ZMod p) {i j : ι}
    (hL : (∏ j, a j : ℕ) % p ≠ 0) (hν : (ν i : ZMod p) ≠ 0) (hv : (ν i : ZMod p) = ν j)
    (hab : (a i + b i : ZMod p) = a j + b j) (hs : (a i + b i : ZMod p) ≠ 0)
    (hne : (a i : ZMod p) ≠ a j) : φ (dirMul a b ν i)^2 ≠ φ (dirMul a b ν j)^2 := by
  let L : ZMod p := (∏ j, a j : ℕ)
  have hL' : L ≠ 0 := by
    intro h
    exact hL ((ZMod.natCast_eq_zero_iff ..).mp h |> Nat.mod_eq_zero_of_dvd)
  have hi := red_dirMul_sq a b ν p φ i
  have hj := red_dirMul_sq a b ν p φ j
  intro h
  rw [← h, ← hv] at hj
  change _ = L^2 * (ν i : ZMod p) * (b i : ZMod p) at hi
  change _ = L^2 * (ν i : ZMod p) * (b j : ZMod p) at hj
  have hlb : L ^ 2 * (ν i : ZMod p) ≠ 0 := mul_ne_zero (pow_ne_zero _ hL') hν
  have hp' : L^2 * (ν i : ZMod p) * ((b i : ZMod p)*a j - (b j : ZMod p)*a i) = 0 := by
    linear_combination -(a j : ZMod p)*hi + (a i : ZMod p)*hj
  have hprop := (mul_eq_zero.mp hp').resolve_left hlb
  have hp'' : ((a i+b i : ZMod p)) * ((a j : ZMod p)-a i) = 0 := by
    linear_combination hprop - (a i : ZMod p)*hab
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hp'').resolve_left hs)).symm

end Directions

/-- Calibrate the injective lattice box and the covering radius with one scale `r`.
The inflation factor `2*C` is constant in `p`. -/
theorem exists_lattice_radius (l C B p : ℕ) (hl : 0 < l) (hC : 0 < C)
    (hp : C * (B+1)^l < p) :
    ∃ r > B, C*r^l < p ∧ p ≤ (2*C)*((r+1)^l - 1) + 1 := by
  classical
  have hpow (j : ℕ) : j+1 ≤ (j+1)^l := le_self_pow₀ (by omega) hl.ne'
  have ex : ∃ r : ℕ, p ≤ C * (r+1)^l := ⟨p, by nlinarith [hpow p]⟩
  let r := Nat.find ex
  have hr : p ≤ C * (r+1)^l := Nat.find_spec ex
  have hrB : B < r := by
    by_contra! hc
    exact hp.not_ge (hr.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) l)))
  refine ⟨r, hrB, ?_, ?_⟩
  · have h := Nat.find_min ex (m := r-1) (show r-1 < r by omega)
    simpa [show r-1+1 = r by omega] using lt_of_not_ge h
  · have htwo : 2 ≤ (r+1)^l := by have := hpow r; omega
    have h₁ : (r+1)^l ≤ 2*((r+1)^l-1) := by omega
    have h₂ := Nat.mul_le_mul_left C h₁
    calc
      _ ≤ C * (r+1)^l := hr
      _ ≤ C * (2*((r+1)^l-1)) := h₂
      _ ≤ _ := by rw [← Nat.mul_assoc, Nat.mul_comm C 2]; omega

end Erdos66.RadicalLattice
