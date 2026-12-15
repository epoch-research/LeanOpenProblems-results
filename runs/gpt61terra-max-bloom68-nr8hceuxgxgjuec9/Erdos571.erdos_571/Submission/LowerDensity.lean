import Submission.LowerDensityEval
import Submission.LowerCertificateNonvacuity

/-!
# Dense generic polynomial graphs avoiding a coefficient obstruction

The obstruction is arbitrary: it need not be independent of the edge count
or be known to come from a particular geometric argument.  Schwartz–Zippel
and the finite pairwise second-moment lemma are combined quantitatively.
-/

open Finset MvPolynomial
open scoped BigOperators Classical
open E571LowerTrdeg E571LowerCertificate

namespace E571LowerDensity

variable {σ J K : Type*} [Field K] [Fintype K] [Fintype σ] [Fintype J]

/-- The mean number of vanishing points, without any probabilistic notation. -/
theorem vanishing_mean_eq (h : Fintype.card J ≤ Fintype.card σ) :
    (Fintype.card (σ → K) : ℚ) * (1 / (Fintype.card K : ℚ)^Fintype.card J) =
      ((Fintype.card K) ^ (Fintype.card σ - Fintype.card J) : ℕ) := by
  classical
  have hq : (Fintype.card K : ℚ) ^ Fintype.card J ≠ 0 := by positivity
  have hexp : Fintype.card σ - Fintype.card J + Fintype.card J = Fintype.card σ :=
    Nat.sub_add_cancel h
  have hpow : (Fintype.card K : ℚ)^Fintype.card σ =
      (Fintype.card K : ℚ)^(Fintype.card σ - Fintype.card J) *
        (Fintype.card K : ℚ)^Fintype.card J := by rw [← pow_add, hexp]
  simp only [Fintype.card_fun, Nat.cast_pow]
  rw [hpow]
  field_simp

/-- Quantitative Schwartz–Zippel and pairwise concentration on the *same*
coefficient tuple.  It is enough that the number of equations is strictly
smaller than the number of point coordinates.  The explicit field-size
condition is `q > deg(Δ)+4`. -/
theorem exists_nonvanishing_many_vanishing_points
    (d : ℕ) (hd : 1 ≤ d) (Δ : MvPolynomial (J × Monomial σ d) K) (hΔ : Δ ≠ 0)
    (hsize : Fintype.card J < Fintype.card σ)
    (hlarge : Δ.totalDegree + 4 < Fintype.card K) :
    ∃ c : (J × Monomial σ d) → K,
      MvPolynomial.eval c Δ ≠ 0 ∧
      (Fintype.card K) ^ (Fintype.card σ - Fintype.card J) ≤
        2 * edgeCount (vanishesAt d) c := by
  classical
  let C := J × Monomial σ d
  let Ω := C → K
  let q : ℕ := Fintype.card K
  let μ : ℚ := (q ^ (Fintype.card σ - Fintype.card J) : ℕ)
  let p : ℚ := 1 / (q : ℚ)^Fintype.card J
  let ε : ℚ := (Δ.totalDegree : ℚ) / q
  have hq : 0 < (q : ℚ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hqpow : 0 < (q : ℚ)^Fintype.card C := pow_pos hq _
  have hμeq : (Fintype.card (σ → K) : ℚ) * p = μ := by
    simpa only [p, μ, q] using vanishing_mean_eq (K := K) (le_of_lt hsize)
  have hμpos : 0 < μ := by dsimp [μ]; positivity
  have hμge : (q : ℚ) ≤ μ := by
    have he : 1 ≤ Fintype.card σ - Fintype.card J := by omega
    have hqn : 0 < q := Fintype.card_pos
    have hh : q ≤ q ^ (Fintype.card σ - Fintype.card J) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hqn he
    dsimp only [μ]
    exact_mod_cast hh
  have hsz := finiteField_zero_assignment_fraction_le Δ hΔ
  have hszQ :
      ((Finset.univ.filter (fun c : Ω => MvPolynomial.eval c Δ = 0)).card : ℚ) /
        (q : ℚ)^Fintype.card C ≤ ε := by
    have hc := (NNRat.coe_le_coe).2 hsz
    simp only [NNRat.coe_div, NNRat.coe_pow, NNRat.coe_natCast] at hc
    dsimp only [Ω, C, q, ε]
    convert hc using 1 <;> try rfl
    congr 2
    congr 1
    ext c
    simp
  have hbad : ((Finset.univ.filter (fun c : Ω => MvPolynomial.eval c Δ = 0)).card : ℚ) ≤
      (Fintype.card Ω : ℚ) * ε := by
    have hb := (div_le_iff₀ hqpow).mp hszQ
    simpa only [Ω, Fintype.card_fun, Nat.cast_pow, q, C, mul_comm] using hb
  have hlargeQ : (Δ.totalDegree : ℚ) + 4 < q := by exact_mod_cast hlarge
  have hstrict := mul_lt_mul_of_pos_right hlargeQ hμpos
  have hnum : (Δ.totalDegree : ℚ) * μ + 4 * q < μ * q := by nlinarith
  have hthreshold : ε * μ + 4 < μ := by
    apply lt_of_mul_lt_mul_right ?_ (le_of_lt hq)
    calc
      (ε * μ + 4) * q = (Δ.totalDegree : ℚ) * μ + 4 * q := by
        dsimp [ε]
        field_simp
        <;> ring
      _ < μ * q := hnum
  have hone : ∀ x : σ → K, ∑ c : Ω, edgeIndicator (vanishesAt d) c x =
      (Fintype.card Ω : ℚ) * p := by
    intro x
    exact single_indicator_sum (J := J) d x
  have htwo : ∀ x y : σ → K, x ≠ y →
      ∑ c : Ω, edgeIndicator (vanishesAt d) c x * edgeIndicator (vanishesAt d) c y =
        (Fintype.card Ω : ℚ) * p^2 := by
    intro x y hxy
    exact pair_indicator_sum (J := J) d hd x y hxy
  have hpos : 0 < (Fintype.card (σ → K) : ℚ) * p := by rw [hμeq]; exact hμpos
  have ht : ε * ((Fintype.card (σ → K) : ℚ) * p) + 4 <
      (Fintype.card (σ → K) : ℚ) * p := by rw [hμeq]; exact hthreshold
  obtain ⟨c, hc, hedges⟩ := exists_good_dense_of_pairwise (vanishesAt d)
    (fun c : Ω => MvPolynomial.eval c Δ = 0) p ε hone htwo hbad hpos ht
  refine ⟨c, hc, ?_⟩
  rw [hμeq] at hedges
  dsimp only [μ, q] at hedges
  exact_mod_cast hedges

/-- Integral-obstruction form, uniform in all finite fields in which the
reduction of the fixed polynomial is nonzero. -/
theorem exists_integer_nonvanishing_many_vanishing_points
    (d : ℕ) (hd : 1 ≤ d) (Δ : MvPolynomial (J × Monomial σ d) ℤ)
    (hred : MvPolynomial.map (algebraMap ℤ K) Δ ≠ 0)
    (hsize : Fintype.card J < Fintype.card σ)
    (hlarge : Δ.totalDegree + 4 < Fintype.card K) :
    ∃ c : (J × Monomial σ d) → K,
      MvPolynomial.aeval c Δ ≠ 0 ∧
      (Fintype.card K) ^ (Fintype.card σ - Fintype.card J) ≤
        2 * edgeCount (vanishesAt d) c := by
  have hdeg : (MvPolynomial.map (algebraMap ℤ K) Δ).totalDegree + 4 < Fintype.card K := by
    have h := totalDegree_map_le (algebraMap ℤ K) Δ
    omega
  obtain ⟨c, hc, hn⟩ := exists_nonvanishing_many_vanishing_points d hd _ hred hsize hdeg
  refine ⟨c, ?_, hn⟩
  simpa only [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] using hc

#print axioms vanishing_mean_eq
#print axioms exists_nonvanishing_many_vanishing_points
#print axioms exists_integer_nonvanishing_many_vanishing_points

end E571LowerDensity
