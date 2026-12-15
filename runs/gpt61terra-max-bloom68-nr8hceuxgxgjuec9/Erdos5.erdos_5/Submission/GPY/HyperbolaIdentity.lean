import Submission.GPY.VaughanIdentity
import Submission.GPY.MaximalBilinearSieve

/-!
# Exact hyperbola identities for Dirichlet convolution

A finite Dirichlet convolution summed up to an endpoint is reindexed as a
bilinear sum with the actual product cutoff.  These identities are exact for
arbitrary complex coefficients; they provide the bridge between Vaughan's
arithmetic-function identity and the maximal bilinear character sieve.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 1200000

namespace GPY.HyperbolaIdentity

/-- For a positive integer `n ≤ Y`, the product fiber inside the positive
`Y`-box is exactly its divisor antidiagonal. -/
theorem product_fiber_eq_divisorsAntidiagonal (Y n : ℕ) (hn : n ∈ Finset.Icc 1 Y) :
    ((Finset.Icc 1 Y).product (Finset.Icc 1 Y)).filter (fun p => p.1 * p.2 = n) =
      n.divisorsAntidiagonal := by
  ext p
  rcases p with ⟨d, e⟩
  simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Nat.mem_divisorsAntidiagonal, Prod.fst, Prod.snd]
  have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
  have hnY : n ≤ Y := (Finset.mem_Icc.mp hn).2
  constructor
  · rintro ⟨_, hp⟩
    exact ⟨hp, hnpos.ne'⟩
  · rintro ⟨hp, _⟩
    have hprod : 0 < d * e := hp.symm ▸ hnpos
    have hp1 : 0 < d := Nat.pos_of_mul_pos_right hprod
    have hp2 : 0 < e := Nat.pos_of_mul_pos_left hprod
    have hp1le : d ≤ n := hp ▸ Nat.le_mul_of_pos_right d hp2
    have hp2le : e ≤ n := hp ▸ Nat.le_mul_of_pos_left e hp1
    exact ⟨⟨⟨hp1, hp1le.trans hnY⟩, ⟨hp2, hp2le.trans hnY⟩⟩, hp⟩

/-- Sum a function of a divisor pair by its product, then exchange the order:
the usual finite Dirichlet-hyperbola identity. -/
theorem sum_divisorsAntidiagonal_eq_product_cutoff {M : Type*} [AddCommMonoid M]
    (Y : ℕ) (F : ℕ × ℕ → M) :
    (∑ n ∈ Finset.Icc 1 Y, ∑ p ∈ n.divisorsAntidiagonal, F p) =
      ∑ d ∈ Finset.Icc 1 Y, ∑ e ∈ Finset.Icc 1 Y,
        if d * e ≤ Y then F (d, e) else 0 := by
  classical
  let S := (Finset.Icc 1 Y).product (Finset.Icc 1 Y)
  have hfiber := Finset.sum_fiberwise_eq_sum_filter S (Finset.Icc 1 Y)
    (fun p : ℕ × ℕ => p.1 * p.2) F
  have hleft : (∑ n ∈ Finset.Icc 1 Y,
      ∑ p ∈ S.filter (fun p => p.1 * p.2 = n), F p) =
      ∑ n ∈ Finset.Icc 1 Y, ∑ p ∈ n.divisorsAntidiagonal, F p := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [show S.filter (fun p => p.1 * p.2 = n) = n.divisorsAntidiagonal from
      product_fiber_eq_divisorsAntidiagonal Y n hn]
  rw [hleft] at hfiber
  rw [hfiber, Finset.sum_filter]
  change (∑ a ∈ (Finset.Icc 1 Y).product (Finset.Icc 1 Y),
    if a.1 * a.2 ∈ Finset.Icc 1 Y then F a else 0) = _
  rw [Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hepos : 0 < e := (Finset.mem_Icc.mp he).1
  have hp : 1 ≤ d * e := Nat.mul_pos hdpos hepos
  simp [Finset.mem_Icc, hp]

/-- Convolution character sums are product-cutoff bilinear sums. -/
theorem convolution_character_sum (Y q : ℕ) (f g : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ Finset.Icc 1 Y, (((f * g) n : ℝ) : ℂ) * χ (n : ZMod q)) =
      ∑ d ∈ Finset.Icc 1 Y, ∑ e ∈ Finset.Icc 1 Y,
        if d * e ≤ Y then χ ((d * e : ℕ) : ZMod q) * (f d : ℂ) * (g e : ℂ) else 0 := by
  classical
  calc
    _ = ∑ n ∈ Finset.Icc 1 Y, ∑ p ∈ n.divisorsAntidiagonal,
        χ ((p.1 * p.2 : ℕ) : ZMod q) * (f p.1 : ℂ) * (g p.2 : ℂ) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have hp' := (Nat.mem_divisorsAntidiagonal.mp hp).1
      rw [hp', Complex.ofReal_mul]
      ring
    _ = _ := sum_divisorsAntidiagonal_eq_product_cutoff Y _

/-- A positive initial segment is a shifted range of length exactly `N`. -/
theorem sum_Icc_one_eq_range {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → M) :
    (∑ n ∈ Finset.Icc 1 N, F n) = ∑ i ∈ Finset.range N, F (1 + i) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp

/-- In the hyperbola identity, each inner factor is a character prefix of
length `Y / d`.  This form is convenient for Pólya–Vinogradov estimates. -/
theorem convolution_character_sum_prefix (Y q : ℕ) (f g : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ Finset.Icc 1 Y, (((f * g) n : ℝ) : ℂ) * χ (n : ZMod q)) =
      ∑ d ∈ Finset.Icc 1 Y, ((f d : ℝ) : ℂ) * χ (d : ZMod q) *
        ∑ e ∈ Finset.Icc 1 (Y / d), ((g e : ℝ) : ℂ) * χ (e : ZMod q) := by
  classical
  rw [convolution_character_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  let F : ℕ → ℂ := fun e => χ ((d * e : ℕ) : ZMod q) * (f d : ℂ) * (g e : ℂ)
  have hsmall : Finset.Icc 1 (Y / d) ⊆ Finset.Icc 1 Y :=
    Finset.Icc_subset_Icc_right (Nat.div_le_self Y d)
  have hsum : (∑ e ∈ Finset.Icc 1 Y, if d * e ≤ Y then F e else 0) =
      ∑ e ∈ Finset.Icc 1 (Y / d), F e := by
    calc
      _ = ∑ e ∈ Finset.Icc 1 (Y / d), if d * e ≤ Y then F e else 0 := by
        symm
        apply Finset.sum_subset hsmall
        intro e he henot
        have hegt : Y / d < e := by
          have he1 := (Finset.mem_Icc.mp he).1
          by_contra h
          exact henot (Finset.mem_Icc.mpr ⟨he1, Nat.le_of_not_gt h⟩)
        have hnot : ¬d * e ≤ Y := by
          intro hm
          have hediv : e ≤ Y / d := (Nat.le_div_iff_mul_le hdpos).2 (by simpa [mul_comm] using hm)
          omega
        simp [hnot]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        have hediv := (Finset.mem_Icc.mp he).2
        have hm : d * e ≤ Y := by
          have := (Nat.le_div_iff_mul_le hdpos).1 hediv
          simpa [mul_comm] using this
        simp [hm]
  change (∑ e ∈ Finset.Icc 1 Y, if d * e ≤ Y then F e else 0) = _
  rw [hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  dsimp [F]
  rw [Nat.cast_mul, map_mul]
  ring

#print axioms product_fiber_eq_divisorsAntidiagonal
#print axioms sum_divisorsAntidiagonal_eq_product_cutoff
#print axioms convolution_character_sum
#print axioms sum_Icc_one_eq_range
#print axioms convolution_character_sum_prefix

end GPY.HyperbolaIdentity
