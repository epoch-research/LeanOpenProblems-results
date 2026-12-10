import Submission.EG184.Approx184Oracle

/-! # A finite Bernoulli sample meeting a polynomial family of dense sets
We sum the product weights on the powerset directly. Hence no measurable-space
instances or assumptions of independence are left for the consumer. -/
open scoped Classical

namespace EG184Work.CFS
variable {V I : Type*} [Fintype V] [Fintype I]

private noncomputable def wt (p : ℝ) (U : Finset V) : ℝ :=
  p^U.card * (1-p)^Uᶜ.card

private theorem moment (p : ℝ) (f : V → ℝ) :
    ∑ U : Finset V, wt p U * Real.exp (∑ v ∈ U, f v) = ∏ v, (p * Real.exp (f v) + (1-p)) := by
  classical
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro U _
  rw [Real.exp_sum, Finset.prod_mul_distrib]
  simp [wt, mul_right_comm]

/-- A Bernoulli sample of expected size `p*n` has an outcome of size `<4pn`
meeting every target in more than `r` points. The tail budget is explicit. -/
theorem exists_vertex_sample (p r m : ℝ) (T : I → Finset V) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hm : ∀ i, m ≤ (T i).card)
    (hprob : Real.exp (-2 * p * Fintype.card V) +
      Fintype.card I * Real.exp (r - p*m/2) < 1) :
    ∃ U : Finset V, (U.card : ℝ) < 4*p*Fintype.card V ∧ ∀ i, r < ((U ∩ T i).card : ℝ) := by
  classical
  let n : ℝ := Fintype.card V
  have h0 (U : Finset V) : 0 ≤ wt p U := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  have hwt : ∑ U : Finset V, wt p U = 1 := by simpa using moment p (fun _ : V ↦ 0)
  let size (U : Finset V) := Real.exp (U.card - 4*p*n)
  let miss (i : I) (U : Finset V) := Real.exp (r - (U ∩ T i).card)
  have hsize : ∑ U, wt p U * size U ≤ Real.exp (-2*p*n) := by
    have he := moment p (fun _ : V ↦ 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ] at he
    have hmom : ∑ U : Finset V, wt p U * Real.exp (U.card : ℝ) ≤ Real.exp (2*p*n) := by
      rw [he, show 2*p*n = (Fintype.card V : ℝ) * (2*p) by ring, Real.exp_nat_mul]
      apply pow_le_pow_left₀ (by positivity [sub_nonneg.mpr hp1])
      exact (show p * Real.exp 1 + (1-p) ≤ 2*p+1 by nlinarith [Real.exp_one_lt_three]).trans
        (Real.add_one_le_exp _)
    calc
      _ = (∑ U : Finset V, wt p U * Real.exp U.card) * Real.exp (-(4*p*n)) := by
        simp only [size, sub_eq_add_neg, Real.exp_add, Finset.sum_mul, mul_assoc]
      _ ≤ Real.exp (2*p*n) * Real.exp (-(4*p*n)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hmiss (i : I) : ∑ U, wt p U * miss i U ≤ Real.exp (r - p*m/2) := by
    let f (v : V) : ℝ := if v ∈ T i then -1 else 0
    have fsum (U : Finset V) : ∑ v ∈ U, f v = -((U ∩ T i).card : ℝ) := by
      simp [f]
    have he := moment p f
    simp only [fsum] at he
    have hfac (v : V) : p * Real.exp (f v) + (1-p) ≤
        Real.exp (if v ∈ T i then -p/2 else 0) := by
      by_cases hv : v ∈ T i
      · simp only [f, if_pos hv]
        exact (show p * Real.exp (-1) + (1-p) ≤ -p/2+1 by nlinarith [Real.exp_neg_one_lt_half]).trans
          (Real.add_one_le_exp _)
      · simp [f, hv]
    have hs : (∑ v : V, if v ∈ T i then -p/2 else 0) = -p * (T i).card / 2 := by
      simp; ring
    calc
      _ = (∑ U : Finset V, wt p U * Real.exp (-(↑(U ∩ T i).card : ℝ))) * Real.exp r := by
        simp only [miss, sub_eq_add_neg, add_comm r, Real.exp_add, Finset.sum_mul, mul_assoc]
      _ ≤ Real.exp (-p * (T i).card / 2) * Real.exp r := by
        rw [he, ← hs, Real.exp_sum]; gcongr with v; exact hfac v
      _ ≤ _ := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [hm i]
  let bad (U : Finset V) := size U + ∑ i, miss i U
  have hav : ∑ U : Finset V, wt p U * bad U < 1 := calc
    _ = (∑ U, wt p U * size U) + ∑ i, ∑ U, wt p U * miss i U := by
      simp only [bad, mul_add, Finset.sum_add_distrib, Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ Real.exp (-2*p*n) + ∑ _i : I, Real.exp (r-p*m/2) := by gcongr with i; exact hmiss i
    _ < _ := by simpa [n] using hprob
  have ex : ∃ U : Finset V, bad U < 1 := by
    by_contra! hn
    apply hav.not_ge
    rw [← hwt]
    exact Finset.sum_le_sum fun U _ ↦ le_mul_of_one_le_right (h0 U) (hn U)
  obtain ⟨U,hU⟩ := ex
  have hM : 0 ≤ ∑ i, miss i U := Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
  have hs : Real.exp (U.card - 4*p*n) < Real.exp 0 := by
    rw [Real.exp_zero]; exact lt_of_le_of_lt (le_add_of_nonneg_right hM) hU
  refine ⟨U, by linarith [Real.exp_lt_exp.mp hs], fun i ↦ ?_⟩
  have hm' : miss i U ≤ ∑ j, miss j U := Finset.single_le_sum (f := fun j ↦ miss j U)
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
  have hmi : Real.exp (r - (U ∩ T i).card) < Real.exp 0 := by
    rw [Real.exp_zero]; exact lt_of_le_of_lt (hm'.trans (le_add_of_nonneg_left (Real.exp_pos _).le)) hU
  linarith [Real.exp_lt_exp.mp hmi]

end EG184Work.CFS
