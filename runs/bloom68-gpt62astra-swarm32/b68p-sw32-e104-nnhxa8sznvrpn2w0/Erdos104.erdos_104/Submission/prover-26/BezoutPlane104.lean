import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# A Bézout bound for finite sets of affine plane points

Over any field, two nonzero relatively prime bivariate polynomials of total degrees
`m` and `n` have at most `m * n` distinct common rational zeros. The proof counts
bounded-degree polynomials using the monomial basis. Evaluation on a finite set of
points is surjective in sufficiently high degree by affine-linear interpolation.
In the evaluation kernel, the spaces of multiples of the two polynomials intersect
only in multiples of their product. The resulting dimension inequality gives `m * n`.
-/

namespace Erdos104.BezoutPlane

noncomputable section

open MvPolynomial
open scoped BigOperators

variable {K : Type*} [Field K]

private abbrev V (K : Type*) [Field K] (d : ℕ) := restrictTotalDegree (Fin 2) K d

/-- A monomial is determined by its total degree and its exponent of `X 0`. -/
private def exponentEquiv (d : ℕ) :
    {s : Fin 2 →₀ ℕ // s.sum (fun _ n => n) ≤ d} ≃ (Σ k : Fin (d + 1), Fin (k.val + 1)) := by
  have hsum (s : Fin 2 →₀ ℕ) : s.sum (fun _ n => n) = s 0 + s 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  let pack (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b]
  have p0 (a b : ℕ) : pack a b 0 = a := by simp [pack]
  have p1 (a b : ℕ) : pack a b 1 = b := by simp [pack]
  refine {
    toFun := fun ⟨s, hs⟩ => ⟨⟨s 0 + s 1, by rw [hsum] at hs; omega⟩, ⟨s 0, by simp⟩⟩
    invFun := fun ⟨k, j⟩ => ⟨pack j.val (k.val - j.val), by rw [hsum, p0, p1]; omega⟩
    left_inv := ?_
    right_inv := ?_ }
  · rintro ⟨s, hs⟩
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [p0, p1]
  · rintro ⟨k, j⟩
    have h : j.val + (k.val - j.val) = k.val := by omega
    apply Sigma.ext
    · apply Fin.ext
      simpa only [p0, p1] using h
    · apply (Fin.heq_ext_iff (by simp [p0, p1, h])).mpr
      apply p0

/-- Twice the dimension; this formulation avoids truncated division in the Hilbert function. -/
private theorem twice_finrank (K : Type*) [Field K] (d : ℕ) :
    Module.finrank K (V K d) * 2 = (d + 1) * (d + 2) := by
  let S : Set (Fin 2 →₀ ℕ) := {s | s.sum (fun _ n => n) ≤ d}
  have h := Module.finrank_eq_nat_card_basis (basisRestrictSupport K S)
  change Module.finrank K (V K d) = Nat.card {s : Fin 2 →₀ ℕ // s.sum (fun _ n => n) ≤ d} at h
  rw [h, Nat.card_congr (exponentEquiv d), Nat.card_sigma]
  simp only [Nat.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1)]
  have he := Finset.sum_range_id_mul_two (d + 2)
  rw [Finset.sum_range_succ' (fun i => i) (d + 1)] at he
  simpa [Nat.mul_comm] using he

/-- An affine linear polynomial taking value `1` at `x` and `0` at `y` if `x ≠ y`. -/
private theorem exists_separator (x y : Fin 2 → K) :
    ∃ p : MvPolynomial (Fin 2) K, p.totalDegree ≤ 1 ∧ eval x p = 1 ∧ (x ≠ y → eval y p = 0) := by
  classical
  by_cases h : x = y
  · exact ⟨1, by simp, by simp, fun hn => (hn h).elim⟩
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := not_forall.mp (mt funext h)
    refine ⟨C (x i - y i)⁻¹ * (X i - C (y i)), ?_, ?_, ?_⟩
    · exact (totalDegree_mul _ _).trans (by simpa using totalDegree_sub_C_le (X i) (y i))
    · simp [sub_ne_zero.mpr hi]
    · simp

/-- Evaluation of bounded-degree polynomials at all the points of `t`. -/
private def evalAt (t : Finset (Fin 2 → K)) (N : ℕ) : V K N →ₗ[K] (t → K) :=
  LinearMap.pi fun x => ((aeval (x.val) : MvPolynomial (Fin 2) K →ₐ[K] K).toLinearMap).domRestrict _

private theorem evalAt_surj (t : Finset (Fin 2 → K)) {N : ℕ} (hN : t.card ≤ N) :
    Function.Surjective (evalAt t N) := by
  classical
  choose sep hdeg hone hzero using fun (x y : t) => exists_separator x.val y.val
  let delta (x : t) : MvPolynomial (Fin 2) K := ∏ y : t, sep x y
  have hD (x : t) : (delta x).totalDegree ≤ N := calc
    _ ≤ ∑ y : t, (sep x y).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _y : t, 1 := Finset.sum_le_sum fun y _ => hdeg x y
    _ ≤ N := by simpa using hN
  have heval (x y : t) : eval y.val (delta x) = if x = y then 1 else 0 := by
    change eval y.val (∏ z : t, sep x z) = _
    rw [eval_prod]
    split_ifs with h
    · subst y
      exact Finset.prod_eq_one fun i _ => hone x i
    · exact Finset.prod_eq_zero (Finset.mem_univ y) (hzero x y (fun e => h (Subtype.ext e)))
  intro v
  let p : MvPolynomial (Fin 2) K := ∑ x : t, v x • delta x
  refine ⟨⟨p, (mem_restrictTotalDegree _ _ _).mpr ?_⟩, ?_⟩
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ =>
      (totalDegree_smul_le _ _).trans (hD x))
  · funext y
    change eval y.val p = v y
    simp [p, smul_eval, heval]

/-- Multiplication on the indicated degree truncations. -/
private def mulTo (f : MvPolynomial (Fin 2) K) {a N : ℕ} (h : f.totalDegree + a ≤ N) :
    V K a →ₗ[K] V K N :=
  ((LinearMap.mulLeft K f).domRestrict (V K a)).codRestrict (V K N) fun p =>
    (mem_restrictTotalDegree _ _ _).mpr <| (totalDegree_mul _ _).trans <|
      (Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp p.2) _).trans h

private theorem mulTo_inj {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0) {a N : ℕ}
    (h : f.totalDegree + a ≤ N) : Function.Injective (mulTo f h) :=
  fun _ _ he => Subtype.ext (mul_left_cancel₀ hf (congrArg Subtype.val he))

/-- In the top available truncation, the image consists of *all* multiples of `f`. -/
private theorem mem_range_mulTo {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0) {a N : ℕ}
    (h : f.totalDegree + a = N) (p : V K N) : p ∈ (mulTo f h.le).range ↔ f ∣ p.val := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.val, rfl⟩
  · rintro ⟨q, hq⟩
    have hd : q.totalDegree ≤ a := by
      by_cases hz : q = 0
      · simp [hz]
      · have hp := (mem_restrictTotalDegree _ _ _).mp p.2
        rw [hq, totalDegree_mul_of_isDomain hf hz] at hp
        omega
    exact ⟨⟨q, (mem_restrictTotalDegree _ _ _).mpr hd⟩, Subtype.ext hq.symm⟩

private theorem range_mulTo_le_ker (t : Finset (Fin 2 → K)) {f : MvPolynomial (Fin 2) K}
    {a N : ℕ} (h : f.totalDegree + a ≤ N) (hz : ∀ x ∈ t, eval x f = 0) :
    (mulTo f h).range ≤ (evalAt t N).ker := by
  rintro _ ⟨p, rfl⟩
  apply LinearMap.mem_ker.mpr
  funext x
  change eval x.val (f * p.val) = 0
  rw [map_mul, hz x.val x.prop, zero_mul]

/-- Affine plane Bézout bound for distinct points, without counting multiplicities.
`IsRelPrime` is the common-factor condition, not the stronger Bézout-identity condition. -/
theorem card_le_totalDegree_mul (t : Finset (Fin 2 → K)) {f g : MvPolynomial (Fin 2) K}
    (hf : f ≠ 0) (hg : g ≠ 0) (hrel : IsRelPrime f g)
    (hz : ∀ x ∈ t, eval x f = 0 ∧ eval x g = 0) :
    t.card ≤ f.totalDegree * g.totalDegree := by
  classical
  let k := t.card
  let m := f.totalDegree
  let n := g.totalDegree
  let N := k + m + n
  have hF : f.totalDegree + (k + n) = N := by dsimp [N, m]; omega
  have hG : g.totalDegree + (k + m) = N := by dsimp [N, n]; omega
  have hH : (f * g).totalDegree + k = N := by
    rw [totalDegree_mul_of_isDomain hf hg]; dsimp [N, m, n]; omega
  let F := mulTo f hF.le
  let G := mulTo g hG.le
  let H := mulTo (f * g) hH.le
  have hInf : F.range ⊓ G.range ≤ H.range := by
    intro p hp
    apply (mem_range_mulTo (mul_ne_zero hf hg) hH p).mpr
    exact hrel.mul_dvd ((mem_range_mulTo hf hF p).mp hp.1) ((mem_range_mulTo hg hG p).mp hp.2)
  have hSup : F.range ⊔ G.range ≤ (evalAt t N).ker :=
    sup_le (range_mulTo_le_ker t _ fun x hx => (hz x hx).1)
      (range_mulTo_le_ker t _ fun x hx => (hz x hx).2)
  have dInf := Submodule.finrank_mono hInf
  have dSup := Submodule.finrank_mono hSup
  have dSum := Submodule.finrank_sup_add_finrank_inf_eq F.range G.range
  have dEval := (evalAt t N).finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_of_inj (mulTo_inj (mul_ne_zero hf hg) hH.le)] at dInf
  rw [LinearMap.finrank_range_of_inj (mulTo_inj hf hF.le),
      LinearMap.finrank_range_of_inj (mulTo_inj hg hG.le)] at dSum
  rw [LinearMap.range_eq_top.mpr (evalAt_surj t (show t.card ≤ N by dsimp [N, k]; omega)),
      finrank_top, Module.finrank_pi, Fintype.card_coe] at dEval
  change k + Module.finrank K (evalAt t N).ker = Module.finrank K (V K N) at dEval
  have hHilbert : k + Module.finrank K (V K (k + n)) + Module.finrank K (V K (k + m)) ≤
      Module.finrank K (V K N) + Module.finrank K (V K k) := by omega
  have h2 := Nat.mul_le_mul_right 2 hHilbert
  simp only [Nat.add_mul, twice_finrank, N] at h2
  change k ≤ m * n
  nlinarith only [h2]

/-- The entire set of common `K`-rational zeros in the affine plane is finite. -/
theorem finite_commonZeros {f g : MvPolynomial (Fin 2) K}
    (hf : f ≠ 0) (hg : g ≠ 0) (hrel : IsRelPrime f g) :
    {x : Fin 2 → K | eval x f = 0 ∧ eval x g = 0}.Finite := by
  by_contra hs
  obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hs (f.totalDegree * g.totalDegree + 1)
  have h := card_le_totalDegree_mul t hf hg hrel fun _ hx => ht hx
  omega

/-- Cardinal form of the bound for the entire common zero set. -/
theorem ncard_commonZeros_le {f g : MvPolynomial (Fin 2) K}
    (hf : f ≠ 0) (hg : g ≠ 0) (hrel : IsRelPrime f g) :
    {x : Fin 2 → K | eval x f = 0 ∧ eval x g = 0}.ncard ≤ f.totalDegree * g.totalDegree := by
  classical
  have hZ := finite_commonZeros hf hg hrel
  rw [Set.ncard_eq_toFinset_card _ hZ]
  exact card_le_totalDegree_mul _ hf hg hrel fun _ hx => hZ.mem_toFinset.mp hx

end

end Erdos104.BezoutPlane
