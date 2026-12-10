import Submission.Proof.MomentTowerSquare
import Mathlib.Algebra.Group.ForwardDiff

/-! # Arbitrary-order full-window calibration

`j` is the degree of the spline: its order is `j+1`. `c` is its centre in
**log** height. The convention for the order-one box is `(left,right]`.
The sums test unsieved divisibilities, not the sites of a translated interval.
-/
namespace Erdos970.Research.Brun.Edge.Parity.Tower
open Finset Real Polynomial Function
open scoped Polynomial fwdDiff ArithmeticFunction
noncomputable section

def signCoeff (r i : ℕ) : ℝ := (-1:ℝ)^(r-i) * r.choose i

def diff (r : ℕ) (h : ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  ∑ i ∈ range (r+1), signCoeff r i * f (u+i*h)

private theorem diff_unit (r : ℕ) (h : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    diff r h f u = (Δ_[(1:ℝ)]^[r] (fun x => f (u+x*h))) 0 := by
  simp [diff, signCoeff, fwdDiff_iter_eq_sum_shift, zsmul_eq_mul, nsmul_eq_mul]

private theorem diff_scaled (r : ℕ) (h : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    diff r h f (u*h) = (Δ_[(1:ℝ)]^[r] (fun x => f (x*h))) u := by
  simp [diff, signCoeff, fwdDiff_iter_eq_sum_shift, zsmul_eq_mul, nsmul_eq_mul, add_mul]

theorem diff_poly_zero (P : ℝ[X]) {r : ℕ} (hr : P.natDegree < r) (h u : ℝ) :
    diff r h P.eval u = 0 := by
  let Q := P.comp (C u + X * C h)
  have h₁ : (C u + X * C h).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by rw [natDegree_C]; decide) ((natDegree_mul_C_le ..).trans (by simp))
  have hQ : Q.natDegree < r := calc
    _ ≤ P.natDegree * (C u + X * C h).natDegree := natDegree_comp_le
    _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ h₁
    _ < r := by simpa using hr
  have he : (fun x => P.eval (u+x*h)) = Q.eval := by funext x; simp only [Q,eval_comp,eval_add,eval_mul,eval_C,eval_X]
  rw [diff_unit, he, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hQ]; rfl

theorem diff_basis (r : ℕ) {h : ℝ} (hh : 0 < h) (u : ℝ) : diff r h (basis r) u = h^r := by
  have he : (fun x => basis r (x*h)) = (h^r / (r.factorial:ℝ)) • (fun x : ℝ => x^r) := by
    funext x; simp only [basis,mul_pow,Pi.smul_apply,smul_eq_mul]; ring
  calc _ = diff r h (basis r) ((u/h)*h) := by rw [div_mul_cancel₀ _ hh.ne']
       _ = _ := by rw [diff_scaled,he,fwdDiff_iter_const_smul,fwdDiff_iter_eq_factorial,
                    Pi.smul_apply,smul_eq_mul,Pi.natCast_apply,div_mul_cancel₀ _ (by positivity)]

private theorem diff_close {r : ℕ} {h u B : ℝ} {f g : ℝ → ℝ}
    (hb : ∀ i ∈ range (r+1), |f (u+i*h)-g (u+i*h)| ≤ B) :
    |diff r h f u - diff r h g u| ≤ 2^r * B := by
  simp only [diff, ← sum_sub_distrib, ← mul_sub]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun i => (r.choose i:ℝ) * B) fun i hi => ?_).trans_eq ?_)
  · rw [abs_mul,signCoeff,abs_mul,abs_neg_one_pow,one_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ r.choose i)]
    exact mul_le_mul_of_nonneg_left (hb i hi) (by positivity)
  · rw [← sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose r

theorem Fits.diff_bound {j r : ℕ} {f : ℝ → ℝ} (hf : Fits j f) (hr : j < r) :
    ∃ K : ℝ, ∀ h u : ℝ, 0 ≤ h → 0 ≤ u → |diff r h f u| ≤ K := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨2^r*B, fun h u hh hu => ?_⟩
  obtain ⟨P,hP,e⟩ := hB (u+r*h)
  have he := diff_close (r := r) (h := h) (u := u) (f := f) (g := P.eval) (B := B) fun i hi =>
    e _ (by positivity) (by gcongr; exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi))
  rwa [diff_poly_zero P (hP.trans_lt hr),sub_zero] at he

theorem harmonic_fits (j : ℕ) : Fits j (fun u => H j u - basis (j+1) u) := by
  have hl := fits_sum (range (j+1)) (fun i u => coeff j i * basis i u) fun i hi =>
    ((fits_basis i).mono (Nat.le_of_lt_succ (mem_range.mp hi))).mulConst _
  apply hl.close 2
  intro u hu
  rw [sub_sub]; exact (harmonic_error j hu).trans (by linarith only [exp_le_one_iff.mpr (neg_nonpos.mpr hu)])

/-- Clipping comes *before* differencing. At degree zero the value at zero is one. -/
def ramp (j : ℕ) (x : ℝ) := if 0 ≤ x then basis j x else 0

def radius (j : ℕ) (h : ℝ) : ℝ := ((j+1:ℕ):ℝ)*h/2

/-- Normalized centered B-spline in the displacement `x = log n - c`,
written as differences at the left knot. -/
def spline (j : ℕ) (h x : ℝ) := diff (j+1) h (ramp j) (-radius j h - x) / h^(j+1)

def sample (a : ℕ → ℝ) (j : ℕ) (h c : ℝ) :=
  ∑ n ∈ upTo (c+radius j h), a n / n * spline j h (log n-c)

private theorem padded (a : ℕ → ℝ) (j : ℕ) {v U : ℝ} (ht : v ≤ U) :
    moment a j v = ∑ n ∈ upTo U, a n / n * ramp j (v-log n) := by
  apply sum_subset_zero_on_sdiff (fun n hn => mem_upTo.mpr ⟨(mem_upTo.mp hn).1,(mem_upTo.mp hn).2.trans ht⟩)
  · intro n hn
    have hn₀ := (mem_upTo.mp (mem_sdiff.mp hn).1).1
    have hh : ¬0 ≤ v-log n := fun hc => (mem_sdiff.mp hn).2 (mem_upTo.mpr ⟨hn₀,sub_nonneg.mp hc⟩)
    simp [ramp,hh]
  · intro n hn; simp [ramp,basis,sub_nonneg.mpr (mem_upTo.mp hn).2]

theorem sample_eq (a : ℕ → ℝ) (j : ℕ) {h : ℝ} (hh : 0 ≤ h) (c : ℝ) :
    sample a j h c = diff (j+1) h (moment a j) (c-radius j h) / h^(j+1) := by
  let v := c-radius j h
  let U := c+radius j h
  have htop : v+((j+1:ℕ):ℝ)*h = U := by dsimp [v,U,radius]; ring
  have hkn (i : ℕ) (hi : i ∈ range (j+1+1)) : v+i*h ≤ U := by
    rw [← htop]; gcongr; exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  have he : diff (j+1) h (moment a j) v = ∑ n ∈ upTo U, a n / n * diff (j+1) h (ramp j) (v-log n) := by
    calc
      _ = ∑ i ∈ range (j+1+1), signCoeff (j+1) i * (∑ n ∈ upTo U, a n / n * ramp j ((v+i*h)-log n)) :=
        sum_congr rfl fun i hi => by rw [padded a j (hkn i hi)]
      _ = _ := by
        simp only [diff,mul_sum]; rw [sum_comm]
        refine sum_congr rfl fun n _ => sum_congr rfl fun i _ => ?_
        rw [show v+i*h-log n = v-log n+i*h by ring]; ring
  change _ = diff (j+1) h (moment a j) v / _
  rw [he, Finset.sum_div]
  exact sum_congr rfl fun n _ => by
    dsimp only [spline,v]; rw [show -radius j h-(log n-c) = c-radius j h-log n by ring]; ring

private theorem diff_residual (r : ℕ) (h u b : ℝ) (f g : ℝ → ℝ) :
    diff r h (fun v => f v-b*g v) u = diff r h f u - b*diff r h g u := by
  simp only [diff,mul_sum,← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring

/-- Full-window extraction from a bounded polynomial error of degree `j`.
Uniform in the centre down to and including a first knot at height zero. -/
theorem sample_estimate (a : ℕ → ℝ) (j : ℕ) (b : ℝ)
    (hf : Fits j (fun u => moment a j u - b*basis (j+1) u)) :
    ∃ K : ℝ, ∀ h c : ℝ, 0 < h → radius j h ≤ c → |sample a j h c - b| ≤ K / h^(j+1) := by
  obtain ⟨K,hK⟩ := hf.diff_bound (Nat.lt_succ_self j)
  refine ⟨K,fun h c hh hc => ?_⟩
  have he := hK h (c-radius j h) hh.le (sub_nonneg.mpr hc)
  rw [diff_residual, diff_basis _ hh] at he
  rw [sample_eq _ _ hh.le, div_sub' (pow_ne_zero _ hh.ne'),mul_comm (h^(j+1)) b,abs_div,abs_of_pos (pow_pos hh _)]
  exact div_le_div_of_nonneg_right he (pow_pos hh _).le

/-- Mangoldt, with `1` denoting unit Lebesgue density on the log axis. -/
theorem mangoldt_sample (j : ℕ) : ∃ K : ℝ, ∀ h c : ℝ, 0 < h → radius j h ≤ c →
    |sample (fun n => Λ n) j h c - 1| ≤ K / h^(j+1) :=
  sample_estimate _ _ _ (by simpa using mangoldt_fits j)

/-- A common constant for every sign `|s| ≤ 1`, in particular the two
weights `1 ± λ`. Multiply the normalized sample by the row scale `t/d`. -/
theorem parity_sample (j : ℕ) : ∃ K : ℝ, ∀ h c s : ℝ, 0 < h → radius j h ≤ c → |s| ≤ 1 →
    |sample (fun n => 1+s*lam n) j h c - 1| ≤ K / h^(j+1) := by
  obtain ⟨A,ha⟩ := sample_estimate (fun _ => 1) j 1 (by simpa only [one_mul,H] using harmonic_fits j)
  obtain ⟨B,hb⟩ := sample_estimate lam j 0 (by simpa only [zero_mul,sub_zero,L] using lam_fits j)
  refine ⟨A+B, fun h c s hh hc hs => ?_⟩
  have ha' := ha h c hh hc
  have hb' := hb h c hh hc
  rw [sub_zero] at hb'
  have he : sample (fun n => 1+s*lam n) j h c = sample (fun _ => 1) j h c + s * sample lam j h c := by
    simp only [sample,mul_sum,← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [he, add_sub_right_comm, add_div]
  apply (abs_add_le ..).trans (add_le_add ha' _)
  rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans (by simpa using hb')

/-- A physical weight. Using `-log (t/n)` makes division exact even before
expanding any logarithms. The displacement `b` must stay fixed. -/
def rowWeight (j : ℕ) (s h b t : ℝ) (n : ℕ) : ℝ :=
  t/n * (1+s*lam n) * spline j h (-log (t/n)-b)

theorem rowWeight_mul (j : ℕ) (s h b t : ℝ) (d m : ℕ) :
    rowWeight j s h b t (d*m) = rowWeight j (s*lam d) h b (t/d) m := by
  simp only [rowWeight,Nat.cast_mul,div_mul_eq_div_div,lam_mul,mul_assoc]

/-- All nonzero terms on the conductor are inside the displayed cofactor cut
(by `support_spline` in `MomentTowerKernel`). No rounding of `t/d`. -/
theorem conductor_mass (j : ℕ) : ∃ K : ℝ, ∀ {d : ℕ} (s h b t : ℝ), 0 < d → |s| ≤ 1 → 0 < h →
    0 < t → radius j h ≤ log (t/d)+b →
    |(∑ m ∈ upTo (log (t/d)+b+radius j h), rowWeight j s h b t (d*m)) / (t/d) - 1| ≤ K / h^(j+1) := by
  obtain ⟨K,hK⟩ := parity_sample j
  refine ⟨K,fun {d} s h b t hd hs hh ht hc => ?_⟩
  let a := t/d
  have ha : 0 < a := div_pos ht (Nat.cast_pos.mpr hd)
  have he : (∑ m ∈ upTo (log a+b+radius j h), rowWeight j s h b t (d*m)) =
      a * sample (fun m => 1+(s*lam d)*lam m) j h (log a+b) := by
    rw [sample,mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hm₀ : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mem_upTo.mp hm).1.ne'
    rw [rowWeight_mul]
    change a/m * _ * spline j h (-log (a/m)-b) = _
    rw [log_div ha.ne' hm₀, show -(log a-log m)-b = log m-(log a+b) by ring]; ring
  change |(∑ m ∈ upTo (log a+b+radius j h), rowWeight j s h b t (d*m)) / a - 1| ≤ _
  rw [he,mul_div_cancel_left₀ _ ha.ne']
  exact hK h _ _ hh hc (by rwa [abs_mul,abs_lam hd.ne',mul_one])

end
end Erdos970.Research.Brun.Edge.Parity.Tower
