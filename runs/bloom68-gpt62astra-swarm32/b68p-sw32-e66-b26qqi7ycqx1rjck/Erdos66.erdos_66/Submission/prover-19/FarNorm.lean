import FormalConjecturesUtil

/-! # Scalar estimates for a far endpoint of a two-summand chart

On `M = P * t ≤ P' = P * r²`, the low digits occupy a whole period of
length `P`, and at most `t` values vary in the partial top digit. `H`
denotes the *place value* at the last active large digit, rather than
the radix of a single digit. All `sqrt` and all products here are real.
-/

open Finset Filter Real
open scoped BigOperators Topology

namespace Erdos66.FarNorm

/-- The cost of a slab whose top and higher digits are unrestricted. -/
theorem meanLow {M n : ℝ} (hM : 0 < M) (A : ℝ) :
    M * (A / (√M * √n)) = A * √(M/n) := by
  rw [Real.sqrt_div hM.le]
  by_cases hn : √n = 0
  · simp [hn]
  · field_simp [hn, Real.sqrt_ne_zero'.mpr hM]
    rw [Real.sq_sqrt hM.le]
    ring

/-- With a controlled partial digit, the top-digit square root exactly
cancels against the dyadic activation rate. This bound does not lose a
factor of the largest radix. -/
theorem meanTop {P t r H n M Q : ℝ} (hP : 0 < P) (ht : 0 < t) (hr : 0 < r)
    (hH : 0 ≤ H) (hn : 0 < n) (hM : M = P*t) (hQ : Q = P*r^2) (A : ℝ) :
    (P*(r*√t)*√(H/Q)) * (A/(√M*√n)) = A*√(H/n) := by
  subst M; subst Q
  rw [Real.sqrt_div hH, Real.sqrt_div hH, Real.sqrt_mul hP.le, Real.sqrt_mul hP.le,
    Real.sqrt_sq hr.le]
  field_simp [Real.sqrt_ne_zero'.mpr hP, Real.sqrt_ne_zero'.mpr ht,
    Real.sqrt_ne_zero'.mpr hn, hr.ne']
  ring_nf
  rw [Real.sq_sqrt hP.le]
  ring

/-- When the top digit is inactive but a higher large digit is active,
the same bound follows (the trivial interval bound `t` is cheaper). -/
theorem meanAbove {P t r H n M Q : ℝ} (hP : 0 < P) (ht : 0 < t) (hr : 0 < r)
    (hH : 0 ≤ H) (hn : 0 < n) (hM : M = P*t) (hQ : Q = P*r^2)
    (htop : t ≤ r^2) {A : ℝ} (hA : 0 ≤ A) :
    (P*t*√(H/Q)) * (A/(√M*√n)) ≤ A*√(H/n) := by
  have hrt : √t ≤ r := (Real.sqrt_le_sqrt htop).trans_eq (Real.sqrt_sq hr.le)
  have htr : t ≤ r*√t := by
    calc t = √t * √t := (Real.mul_self_sqrt ht.le).symm
         _ ≤ r*√t := by gcongr
  refine le_trans ?_ (meanTop hP ht hr hH hn hM hQ A).le
  gcongr

/-- `1+t/r` is the interval bound for a *fixed* high-digit key. Both
terms after normalization are geometrically summable over one stage. -/
theorem starNew {P t r L M Q : ℝ} (hP : 0 < P) (ht : 0 < t) (hr : 0 < r)
    (hL : 0 ≤ L) (hM : M = P*t) (hQ : Q = P*r^2) :
    √P*(1+t/r)*√(L/M) = √L*(√(P/M)+√(M/Q)) := by
  subst M; subst Q
  rw [Real.sqrt_div hL, Real.sqrt_div hP.le, Real.sqrt_div (mul_nonneg hP.le ht.le),
    Real.sqrt_mul hP.le t, Real.sqrt_mul hP.le (r^2), Real.sqrt_sq hr.le]
  field_simp [Real.sqrt_ne_zero'.mpr hP, Real.sqrt_ne_zero'.mpr ht, hr.ne']
  ring_nf
  rw [Real.sq_sqrt ht.le]
  ring

/-- The number of freely varying active factors for a fixed old key is
bounded by a product over the union of the two active sets, *not* the
product with multiplicities. -/
theorem starOld {H L n : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H) :
    √H * √(L/n) = √L * √(H/n) := by
  rw [Real.sqrt_div hL, Real.sqrt_div hH]
  ring

/-- Charge common activated slots only once. `base i` will usually be
`r²`, the radix of the entire buffered digit. -/
theorem union_radicals {ι : Type*} [DecidableEq ι] {F C T : Finset ι}
    (hF : F ⊆ T) (hC : C ⊆ T) (base : ι → ℝ) (hb : ∀ i ∈ T, 1 ≤ base i) :
    (∏ i ∈ F\C, √(base i)) * (∏ i ∈ C, √(base i)) ≤ √(∏ i ∈ T, base i) := by
  rw [← prod_union (show Disjoint (F\C) C from by
    exact Finset.disjoint_left.mpr fun i hi => (mem_sdiff.mp hi).2),
    sdiff_union_self_eq_union, Real.sqrt_prod T (fun i hi => (zero_le_one.trans (hb i hi)))]
  apply prod_le_prod_of_subset_of_one_le (union_subset hF hC) (fun _ _ => Real.sqrt_nonneg _)
  intro i hi _
  simpa using Real.sqrt_le_sqrt (hb i hi)

/-- Often known with weak inequalities (ignoring upper membership
conditions); any subset of a range of digits costs at most the square
root of their total period. -/
theorem radicals_le {ι : Type*} {S T : Finset ι} (hS : S ⊆ T) (base : ι → ℝ)
    (hb : ∀ i ∈ T, 1 ≤ base i) : (∏ i ∈ S, √(base i)) ≤ √(∏ i ∈ T, base i) := by
  rw [Real.sqrt_prod T (fun i hi => (zero_le_one.trans (hb i hi)))]
  apply prod_le_prod_of_subset_of_one_le hS (fun _ _ => Real.sqrt_nonneg _)
  intro i hi _
  simpa using Real.sqrt_le_sqrt (hb i hi)

/-- Sum an envelope for key activations against an already counted
weighted slab. Weights can incorporate inverse densities or indicators. -/
theorem restrict_sum_le {α : Type*} (S : Finset α) (prob weight : α → ℝ)
    {B W : ℝ} (h : ∀ a ∈ S, prob a ≤ B*weight a)
    (hB : 0 ≤ B) (hW : ∑ a ∈ S, weight a ≤ W) : ∑ a ∈ S, prob a ≤ B*W := by
  calc
    _ ≤ ∑ a ∈ S, B * weight a := sum_le_sum h
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hW hB

/-- Evaluate the square-root saving supplied by a log-distance reserve. -/
theorem sqrt_ratio_le {n e R : ℝ} (hn : 0 < n) (he : e ≤ n*Real.exp (-R)) :
    √(e/n) ≤ Real.exp (-R/2) := by
  rw [Real.exp_half]
  apply Real.sqrt_le_sqrt
  exact (div_le_iff₀ hn).mpr (by simpa [mul_comm] using he)

/-- Aggregate the mean across **all slabs** (including the two choices
of recent stage). The length of this index set may be `O(log n)`. -/
theorem meanSum {α : Type*} (slabs : Finset α) (mass size : α → ℝ)
    {L K n R : ℝ} (hn : 0 < n) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (he : ∀ a ∈ slabs, size a ≤ n*Real.exp (-R))
    (h : ∀ a ∈ slabs, mass a ≤ K*L*√(size a/n)) :
    ∑ a ∈ slabs, mass a ≤ (slabs.card : ℝ)*K*L*Real.exp (-R/2) := by
  calc
    _ ≤ ∑ a ∈ slabs, K*L*Real.exp (-R/2) := by
      exact sum_le_sum fun i hi => (h i hi).trans (by gcongr; exact sqrt_ratio_le hn (he i hi))
    _ = _ := by simp; ring

/-- Aggregate the conditional star at a fixed large key. Only the number
of *stages*, not the number of slabs, appears. `norm i a` is the bracket
in `starNew`. -/
theorem starSum {α β : Type*} (stages : Finset α) (slabs : α → Finset β)
    (mass norm : α → β → ℝ) {K L B : ℝ} (hK : 0 ≤ K)
    (h : ∀ i ∈ stages, ∀ a ∈ slabs i, mass i a ≤ K*√L*norm i a)
    (hs : ∀ i ∈ stages, ∑ a ∈ slabs i, norm i a ≤ B) :
    ∑ i ∈ stages, ∑ a ∈ slabs i, mass i a ≤ (stages.card:ℝ)*B*K*√L := by
  calc
    _ ≤ ∑ i ∈ stages, K*√L*B := sum_le_sum fun i hi =>
      restrict_sum_le (slabs i) _ _ (h i hi) (by positivity) (hs i hi)
    _ = _ := by simp; ring

/-- Absorb a polynomial-in-log prefactor into half of the remaining
logarithmic reserve. The statement is pointwise so it applies to
nonmonotone plateaus of the slowness schedule as well. -/
theorem absorb_mean {S L R b : ℝ} (hL : 0 < L) (hS : S ≤ L^b)
    (hR : 4*b*Real.log L ≤ R) : S*Real.exp (-R/2) ≤ Real.exp (-R/4) := by
  calc
    _ ≤ L^b * Real.exp (-R/2) := by gcongr
    _ = Real.exp (Real.log L*b + -R/2) := by rw [Real.rpow_def_of_pos hL, Real.exp_add]
    _ ≤ Real.exp (-R/4) := Real.exp_le_exp.mpr (by linarith)

/-- The aggregate subpower cost of the large-key stars may consume a
tenth power of the target logarithm. -/
theorem absorb_star {S L : ℝ} (hL : 0 < L) (hS : S ≤ L^(1/10 : ℝ)) :
    S*√L ≤ L^(3/5:ℝ) := by
  rw [Real.sqrt_eq_rpow]
  calc
    _ ≤ L^(1/10:ℝ) * L^(1/2:ℝ) := by gcongr
    _ = L^(1/10+1/2:ℝ) := (Real.rpow_add hL ..).symm
    _ = _ := by norm_num

/-- Square-root cost of unseen (possibly nonconsecutive) higher active
slots above the varying prefix. The ratio consists of just the digits
in the intervening segment. -/
theorem radical_suffix {a b : ℕ} (hab : a ≤ b) (S : Finset ℕ) (hS : S ⊆ Ico a b)
    (base : ℕ → ℝ) (hbase : ∀ i < b, 1 ≤ base i) :
    (∏ i ∈ S, √(base i)) ≤ √((∏ i ∈ range b, base i) / ∏ i ∈ range a, base i) := by
  have hP : 0 < ∏ i ∈ range a, base i :=
    prod_pos fun i hi => lt_of_lt_of_le zero_lt_one (hbase i (lt_of_lt_of_le (mem_range.mp hi) hab))
  rw [← prod_range_mul_prod_Ico base hab, mul_div_cancel_left₀ _ hP.ne']
  apply radicals_le hS
  intro i hi
  exact hbase i (mem_Ico.mp hi).2

/-- A dyadic slab `(i,h)`, if nonempty below `n`, satisfies `h ≤ log₂ n`.
Thus a rectangular index bound suffices even if the `i` range overlaps
an exceptional initial stage. -/
theorem card_slabs_le {S : Finset (ℕ × ℕ)} {n k : ℕ} (hn : n ≠ 0)
    (hs : ∀ z ∈ S, z.1 < k ∧ 2^z.2 ≤ n) : S.card ≤ k*(n.log2+1) := by
  have incl : S ⊆ range k ×ˢ range (n.log2+1) := by
    intro z hz
    obtain ⟨hi, hp⟩ := hs z hz
    simp [hi, Nat.lt_succ_of_le ((Nat.le_log2 hn).2 hp)]
  simpa using card_le_card incl

/-- Polynomial factors in log-log scale are subpower in the log scale. -/
theorem polylog_slack {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (b : ℝ) :
    ∀ᶠ L : ℝ in atTop, c * (Real.log L)^b ≤ L^d := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop b hd).bound (c := 1/c) (by positivity),
    eventually_ge_atTop (1:ℝ)] with L h hL
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hL) b),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hL) d)] at h
  simpa [← mul_assoc, hc.ne'] using mul_le_mul_of_nonneg_left h hc.le

/-- For a parameter giving a reserve proportional to `L/g` with
`0 < g ≤ √L`, any fixed polynomial prefactor is absorbed. -/
theorem eventually_mean {X : Type*} {l : Filter X} {L S R g : X → ℝ}
    (hL : Tendsto L l atTop) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hg : ∀ᶠ x in l, 0 < g x ∧ g x ≤ √(L x))
    (hR : ∀ᶠ x in l, c*(L x / g x) ≤ R x) (hS : ∀ᶠ x in l, S x ≤ L x ^ b) :
    ∀ᶠ x in l, S x * Real.exp (-(R x) / 2) ≤ Real.exp (-(R x) / 4) := by
  have hlog := hL.eventually (polylog_slack (d := 1/2) (by norm_num) (c := 4*b/c)
    (by positivity : 0 < 4*b/c) (b := 1))
  filter_upwards [hL.eventually_gt_atTop 0, hlog, hg, hR, hS] with x hp hlog hg hR hS
  have hlg : 4*b*Real.log (L x) ≤ c*√(L x) := by
    rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at hlog
    calc
      _ = c*((4*b/c)*Real.log (L x)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog hc.le
  refine absorb_mean hp hS (hlg.trans <| le_trans ?_ hR)
  gcongr
  apply (le_div_iff₀ hg.1).mpr
  calc
    _ ≤ √(L x)*√(L x) := by gcongr; exact hg.2
    _ = _ := Real.mul_self_sqrt hp.le

end Erdos66.FarNorm
