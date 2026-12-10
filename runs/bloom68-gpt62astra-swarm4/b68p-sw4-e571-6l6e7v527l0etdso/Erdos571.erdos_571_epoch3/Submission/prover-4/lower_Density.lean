import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform sampling for the lower-bound construction

There are two finite sets: assignments `x : Ω`, sampled uniformly, and potential
edges `z : Z`.  The event `E x z` need not have any particular presentation.
All fractions and moment calculations take place in `ℚ`.
-/

namespace Erdos571.LowerDensity

open Finset (univ)
open scoped BigOperators

variable {Ω Z : Type*} [Fintype Ω] [Fintype Z]

/-- Number of points of a finite type satisfying a predicate. -/
noncomputable def count (A : Ω → Prop) : ℕ := by
  classical exact (univ.filter A).card

lemma count_eq_filter (A : Ω → Prop) [DecidablePred A] : count A = (univ.filter A).card := by
  unfold count
  apply congrArg Finset.card
  ext x
  simp

/-- Fraction of the finite sample space that satisfies `A`. -/
noncomputable def fraction (A : Ω → Prop) : ℚ := (count A : ℚ) / Fintype.card Ω

lemma expect_indicator (A : Ω → Prop) [DecidablePred A] :
    (𝔼 x, if A x then (1 : ℚ) else 0) = fraction A := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, fraction, count_eq_filter]

lemma fraction_mono {A B : Ω → Prop} (h : ∀ x, A x → B x) : fraction A ≤ fraction B := by
  classical
  unfold fraction count
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr (Finset.card_le_card _)
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h x (Finset.mem_filter.mp hx).2⟩

lemma fraction_not [Nonempty Ω] (A : Ω → Prop) :
    fraction (fun x ↦ ¬ A x) = 1 - fraction A := by
  classical
  have h : count A + count (fun x ↦ ¬ A x) = Fintype.card Ω := by
    simpa only [count_eq_filter, Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := univ) A)
  rw [eq_sub_iff_add_eq, fraction, fraction, ← add_div, ← Nat.cast_add, add_comm, h,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

section Moments

variable [Nonempty Ω] (E : Ω → Z → Prop) {p : ℚ}

/-- The exact uniform variance of an edge count, under common marginal `p`
    and pairwise independence of distinct edge events. -/
theorem edgeCount_variance
    (h₁ : ∀ z, fraction (fun x ↦ E x z) = p)
    (h₂ : ∀ z w, z ≠ w → fraction (fun x ↦ E x z ∧ E x w) = p ^ 2) :
    (𝔼 x, ((count (E x) : ℚ) - Fintype.card Z * p) ^ 2) =
      Fintype.card Z * (p - p ^ 2) := by
  classical
  let I (x : Ω) (z : Z) : ℚ := if E x z then 1 else 0
  have hI (z : Z) : (𝔼 x, I x z) = p := (expect_indicator _).trans (h₁ z)
  have hII (z w : Z) : (𝔼 x, I x z * I x w) = if z = w then p else p ^ 2 := by
    calc
      _ = (𝔼 x, if E x z ∧ E x w then (1 : ℚ) else 0) := by
        apply Finset.expect_congr rfl
        intro x _
        by_cases hz : E x z <;> by_cases hw : E x w <;> simp [I, hz, hw]
      _ = _ := by
        rw [expect_indicator]
        by_cases he : z = w
        · subst w; simpa using h₁ z
        · simpa [he] using h₂ z w he
  have hcov (z w : Z) : (𝔼 x, (I x z - p) * (I x w - p)) =
      if z = w then p - p ^ 2 else 0 := by
    simp_rw [sub_mul, mul_sub, Finset.expect_sub_distrib, ← Finset.expect_mul, ← Finset.mul_expect]
    rw [hII, hI, hI, Fintype.expect_const]
    split_ifs <;> ring
  have hcenter (x : Ω) : (count (E x) : ℚ) - Fintype.card Z * p = ∑ z, (I x z - p) := by
    simp [Finset.sum_sub_distrib, nsmul_eq_mul, I, count]
  calc
    _ = ∑ z, ∑ w, (𝔼 x, (I x z - p) * (I x w - p)) := by
      simp_rw [hcenter, pow_two, Fintype.sum_mul_sum, Finset.expect_sum_comm]
    _ = _ := by
      simp [hcov, nsmul_eq_mul]
      ring

/-- With mean `μ = #Z * p > 0`, the probability of seeing fewer than half the
    mean number of edges is at most `4 / μ`. -/
theorem fraction_few_le
    (h₁ : ∀ z, fraction (fun x ↦ E x z) = p)
    (h₂ : ∀ z w, z ≠ w → fraction (fun x ↦ E x z ∧ E x w) = p ^ 2)
    (hμ : 0 < Fintype.card Z * p) :
    fraction (fun x ↦ (count (E x) : ℚ) < Fintype.card Z * p / 2) ≤
      4 / (Fintype.card Z * p) := by
  classical
  let μ : ℚ := Fintype.card Z * p
  let L (x : Ω) := (count (E x) : ℚ) < μ / 2
  have hpos : 0 < μ := hμ
  have hpoint (x : Ω) : (if L x then (1 : ℚ) else 0) * (μ / 2) ^ 2 ≤
      ((count (E x) : ℚ) - μ) ^ 2 := by
    split_ifs with hx
    · change (count (E x) : ℚ) < μ / 2 at hx
      rw [one_mul, ← neg_sub μ (count (E x) : ℚ), neg_sq]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    · simpa only [zero_mul] using sq_nonneg ((count (E x) : ℚ) - μ)
  have hbnd : fraction L * (μ / 2) ^ 2 ≤ μ := calc
    _ = (𝔼 x, (if L x then (1 : ℚ) else 0) * (μ / 2) ^ 2) := by
      rw [← Finset.expect_mul, expect_indicator]
    _ ≤ (𝔼 x, ((count (E x) : ℚ) - μ) ^ 2) := Finset.expect_le_expect fun x _ ↦ hpoint x
    _ = Fintype.card Z * (p - p ^ 2) := edgeCount_variance E h₁ h₂
    _ ≤ μ := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg p)) (Nat.cast_nonneg _)
  change fraction L ≤ 4 / μ
  apply (le_div_iff₀ hpos).2
  apply le_of_mul_le_mul_right (a := μ) _ hpos
  linarith only [hbnd]

/-- Simultaneously avoid a set of mass at most `1/4` and realize at least half
    the expected number of edges.  The mean need only be at least `8`. -/
theorem exists_many_not_bad (bad : Ω → Prop)
    (h₁ : ∀ z, fraction (fun x ↦ E x z) = p)
    (h₂ : ∀ z w, z ≠ w → fraction (fun x ↦ E x z ∧ E x w) = p ^ 2)
    (hbad : fraction bad ≤ 1 / 4) (hμ : 8 ≤ Fintype.card Z * p) :
    ∃ x, ¬ bad x ∧ Fintype.card Z * p / 2 ≤ (count (E x) : ℚ) := by
  classical
  by_contra! hn
  have hpos : 0 < Fintype.card Z * p := by linarith only [hμ]
  have hl := fraction_few_le E h₁ h₂ hpos
  have hu : 4 / (Fintype.card Z * p) ≤ 1 / 2 := (div_le_iff₀ hpos).2 (by linarith only [hμ])
  have hsub := fraction_mono hn
  rw [fraction_not] at hsub
  linarith only [hbad, hsub, hl, hu]

end Moments

section Polynomials

open MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Schwartz–Zippel on `S^ι` for any finite index type `ι` and any finite subset
    `S` of an integral domain. The denominator is the size of the whole grid. -/
theorem schwartz_zippel_grid {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {P : MvPolynomial ι R} (hP : P ≠ 0) (S : Finset R) :
    (((Fintype.piFinset fun _ : ι ↦ S).filter fun x ↦ eval x P = 0).card : ℚ) /
      (S.card : ℚ) ^ Fintype.card ι ≤ (P.totalDegree : ℚ) / S.card := by
  let e := Fintype.equivFin ι
  let Q := rename e P
  have hQ : Q ≠ 0 := fun h ↦ hP ((rename_eq_zero_iff_of_injective P e.injective).mp h)
  have hd : Q.totalDegree = P.totalDegree := totalDegree_renameEquiv e P
  have hc : ((Fintype.piFinset fun _ : ι ↦ S).filter fun x ↦ eval x P = 0).card =
      ((Fintype.piFinset fun _ : Fin (Fintype.card ι) ↦ S).filter fun y ↦ eval y Q = 0).card := by
    apply Finset.card_equiv (e.arrowCongr (Equiv.refl R))
    intro x
    have hx : (e.arrowCongr (Equiv.refl R)) x ∘ e = x := by
      funext i
      simp [Function.comp_apply, Equiv.arrowCongr_apply]
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Q, eval_rename, hx]
    exact and_congr_left' e.forall_congr_left
  rw [hc, ← hd]
  simpa only [NNRat.coe_div, NNRat.coe_natCast, NNRat.coe_pow] using
    (NNRat.coe_le_coe.mpr (schwartz_zippel_totalDegree hQ S))

variable {k K : Type*} [Field k] [Field K] [Fintype K]

/-- A fixed nonzero polynomial over `k` vanishes on at most a `deg(P)/#K`
    fraction of coefficient assignments over a finite field extension `φ : k →+* K`. -/
theorem schwartz_zippel_fraction (φ : k →+* K) {P : MvPolynomial ι k} (hP : P ≠ 0) :
    fraction (fun x : ι → K ↦ P.eval₂ φ x = 0) ≤ (P.totalDegree : ℚ) / Fintype.card K := by
  classical
  have hQ : P.map φ ≠ 0 := fun h ↦ hP (map_injective φ φ.injective (by simpa using h))
  have hd : (P.map φ).totalDegree = P.totalDegree := by
    simp only [totalDegree, support_map_of_injective P φ.injective]
  simpa only [Fintype.piFinset_univ, Finset.card_univ, eval_map, hd, fraction,
    count_eq_filter, Fintype.card_fun, Nat.cast_pow] using schwartz_zippel_grid hQ (univ : Finset K)

/-- Uniform polynomial-graph sampling with an exceptional polynomial over a
    fixed base field.  Take `E x z := (edgeEval x z = 0)`, where the edge value
    may, for example, be a vector in `Fin a → K`.  Only the one-edge and
    distinct two-edge probabilities are needed. -/
theorem exists_dense_eval₂_ne_zero (φ : k →+* K) {P : MvPolynomial ι k} (hP : P ≠ 0)
    (E : (ι → K) → Z → Prop) (a : ℕ)
    (h₁ : ∀ z, fraction (fun x ↦ E x z) = 1 / (Fintype.card K : ℚ) ^ a)
    (h₂ : ∀ z w, z ≠ w → fraction (fun x ↦ E x z ∧ E x w) = 1 / (Fintype.card K : ℚ) ^ (2*a))
    (hsize : 4 * P.totalDegree ≤ Fintype.card K)
    (hmean : 8 ≤ (Fintype.card Z : ℚ) / (Fintype.card K : ℚ) ^ a) :
    ∃ x : ι → K, P.eval₂ φ x ≠ 0 ∧
      (Fintype.card Z : ℚ) / (Fintype.card K : ℚ) ^ a / 2 ≤ (count (E x) : ℚ) := by
  have hpos : (0 : ℚ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hsize' : (4 : ℚ) * P.totalDegree ≤ Fintype.card K := by exact_mod_cast hsize
  have hbad : fraction (fun x : ι → K ↦ P.eval₂ φ x = 0) ≤ 1 / 4 :=
    (schwartz_zippel_fraction φ hP).trans <| (div_le_iff₀ hpos).2 (by linarith only [hsize'])
  have h₂' (z w : Z) (h : z ≠ w) : fraction (fun x ↦ E x z ∧ E x w) =
      (1 / (Fintype.card K : ℚ) ^ a) ^ 2 := by
    rw [one_div_pow, ← pow_mul, Nat.mul_comm a 2, h₂ z w h]
  simpa only [mul_one_div] using
    exists_many_not_bad E (fun x ↦ P.eval₂ φ x = 0) h₁ h₂' hbad (by simpa only [mul_one_div] using hmean)

end Polynomials

end Erdos571.LowerDensity
