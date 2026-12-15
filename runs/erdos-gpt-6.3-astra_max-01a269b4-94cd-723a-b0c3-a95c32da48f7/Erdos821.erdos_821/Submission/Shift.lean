import Submission.Construct
import Submission.Harvest
import Submission.Greedy
/-!
# Smooth predecessors

`shift` proves that, for each fixed integer `r ≥ 10`, at arbitrarily large `X` there
are at least `X^(1-1/r)` primes up to `X` for which **every** prime factor `q` of
`p-1` satisfies `q^r ≤ X`. The statement `Shift` in `Last` uses only natural-number
powers. There `last` turns such a supply into large totient fibers: take products of
`y²` distinct primes, for `y` the integer `r`-th root of `X`. Unique factorization
counts the inputs, whereas their totients fit in an exponent box on just the primes
up to `y`. The count in the largest fiber also gives a lower bound on its argument.

## Guide to the proof of `shift`

The central estimate is `Band.uniform` in `Uniform`, with the precise correlation
statement `Band.Corr` in `Corr`. It concerns **marked** divisor sums, not arbitrary
unweighted shifted convolution. Here is how the parts of the proof fit together.

* `Band` supplies a set of label primes with reciprocal sum `L`. If `z` of these
  primes divide `u`, the marker `Band.mark i u` is the falling factorial `(z)_i`
  times `2^(i-z)/L^i`, zero for `z < i`. The factorial counts distinct ordered
  choices of labels, while the damping controls extra divisibilities. Its divisor
  expansion and the approximation of its mean by `Band.main` are in `MarkExpand`
  and `MarkAve`. We multiply the marker by a sum over `d*j ∣ u`, where `d` has
  no label prime factors and `j` runs over a short dyadic set of primes. The
  correlation at a small positive shift is given up to a small error by `pole`,
  a sum over reduced rational frequencies.

* The graph in `Edge` and `Graph` acts on positions with ordered prime labels.
  Average over a set `T` of `l` slots and a disjoint set of auxiliary slots.
  For every subset `I` of the auxiliary slots, resample `T ∪ I`, with sign
  `(-1)^|I|`. If `d` is the product outside `T` and `p` the product on `I`,
  the translation is `h*d + w*(d/p)`. For empty `I` there is no smoothing
  (`w = 0`); otherwise `w` has the rational-frequency filter of `Cutoff`.
  The modulation used to localize in scale is a character of `log d`.

* `Tensor.step_bound` splits the alternating sum into a product-space projection
  and a remainder. The projection gains the inverse binomial coefficient in
  mean square, since only components avoiding `T` and containing all the auxiliary
  slots survive. For the remainder the average over `T` is taken before squaring:
  distinct choices give small cross terms by `Step`, `ProductKernel` and `Minor`.
  To account for divisibility at the two ends of an edge, first work on the
  product of the label residue spaces. Separate free translations (`Free`) from
  interactions with pinned coordinates (`Pin`, `MainCharge`, `ModelCharge`).
  `Core` combines the bounds using orthogonal components weighted by degree.
  `Vacuum` varies the weights over successive steps. `Transfer` passes to integer
  intervals by repeated Cauchy-Schwarz and comparison of finite walks: truncate
  products of translated masks and apply CRT only to the retained coordinates.

* Rescale the source position as `d*u` (`Rescale`). The target after removal of
  the common dilation is `p*(u+h)+w`. The divisor sums without the markers are
  unchanged on multiplying by label primes. `Rinsing` controls coincidences of
  primes and recovers the markers by harmonic averaging. Thus the empty subset
  gives the desired correlation. For nonempty subsets `Short` controls the
  filtered averages in mean absolute error; it uses finite Mellin approximation,
  high moments of the short prime factor and differencing on the free factor
  (`Lip`, `PrimeMoment`, `Vdc`, `Triple`). Each such subset gives the same main
  term. The alternating signs therefore subtract exactly one copy of the model
  (`Signed`, `Signal`, `Correlate`).

* `Variance` uses the correlation in a dispersion argument for the Type II sum.
  For modulus `s` the square norm uses weight `s` and the interval `c*s < m ≤ 4*c*s`.
  When `n = k + h*s` and both `n*m-1` and `k*m-1` are divisible by `s`, the change
  `u = n*((k*m-1)/s)` gives `u+h = k*((n*m-1)/s)` and the exact interval
  `c*n*k ≤ u < 4*c*n*k` (`Det`). `Rank` and `Slant` restore the restrictions and
  moving endpoints in the off-diagonal sum. For the mixed term the weight cancels
  the projection denominator; `Cell` and `Grid` then use rectangular Kloosterman
  estimates. The low frequency projection is controlled in `Project`, `Full`
  and `TailLS`. `TypeI` uses elementary progression counts after truncation,
  and `PrimeSum` combines both estimates via `Vaughan`.

* `Harvest` builds the divisors `d` as products taking one prime per block. The
  logarithmic endpoints grow geometrically; the products are large enough to
  force smoothness and leave room for the Type I estimate. To split a product
  for Type II we descend the blocks, testing whether the **upper endpoint** fits.
  The choice never depends on the values of omitted primes, so the pieces are
  Cartesian products (`Greedy`). The two colors in `Lots` keep the blocks and
  labels disjoint. `Abundant` passes from the weighted sum to a count, discarding
  higher prime powers.

At a fixed smoothness exponent each block costs only a constant factor in mass.
We choose the exponent `C` of the common loss `K = k^C` first, then let `l` grow,
with `k = 2^l` and `X = 2^(k^200)`. `Construct` supplies the frames at these scales.
-/
namespace E821
open Finset Real Filter

private lemma lot_cost (d D : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D) :
    ∃ z : ℕ, 1 ≤ z ∧ 1/(2:ℝ)^z ≤ baseLot d D := by
  have h : 0 < baseLot d D := by
    unfold baseLot
    exact div_pos (log_pos (by simp only [lt_add_iff_pos_right]; positivity)) (by positivity)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one h (by norm_num : (1:ℝ)/2 < 1)
  rw [one_div_pow] at hn
  exact ⟨n+1,Nat.succ_pos _,le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))) hn.le⟩

private theorem big_enough (d C r l z : ℕ) (hr : 10 ≤ r) (hl : 10 ≤ l) (hdl : d ≤ l)
    (hc : 202 ≤ C) (hcl : (1000*r)*(4*(1100*C)) ≤ l)
    (hd : Stocks d) (hz : 1 ≤ z) (hb : 1/(2:ℝ)^z ≤ baseLot d (1000*r))
    (hC : 401*(1000*r)*z ≤ C) (a : Frame) (ha : Season a l C r) :
    a.X^(r-1) ≤ (Good r a.X).card ^ r := by
  have hc0 : 0 < C := by omega
  have h0 : 4*(1000*r) ≤ 1100*(l*C) := by
    have he : 1000*r ≤ l := (Nat.le_mul_of_pos_right _ (by positivity)).trans hcl
    have hlc := Nat.le_mul_of_pos_right l hc0
    omega
  have hs : (1000*r)*(4*(1100*(l*C))) ≤ (2^l)^200 := by
    calc
      _ = l*((1000*r)*(4*(1100*C))) := by ac_rfl
      _ ≤ l*l := Nat.mul_le_mul_left _ hcl
      _ ≤ 2^l := sq_two l (by omega)
      _ ≤ _ := Nat.le_pow (by decide)
  have hdl' : d ≤ 1100*(l*C) := hdl.trans ((Nat.le_mul_of_pos_right l hc0).trans
    (Nat.le_mul_of_pos_left _ (by decide)))
  obtain ⟨b,hb'⟩ := harvest hd a l C r z hr (by omega) hz hb hC h0 hdl' hs ha
  have hk : a.K^(40*r) ≤ a.X := by
    rw [ha.K,ha.X,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact le_trans (by linarith only [Nat.zero_le (l*C*r)] : l*C*(40*r) ≤ (1000*r)*(4*(1100*(l*C)))) hs
  have hk' : (2^l)^202 ≤ a.K := by
    rw [ha.K,pow_mul]
    exact Nat.pow_le_pow_right (by positivity) hc
  exact hb'.estimate (by omega) hk (patch_lower hd a l hl (hdl.trans Nat.lt_two_pow_self.le) hk' ha.X)

theorem shift : Shift := by
  intro r hr N
  obtain ⟨d, hd⟩ := (show ∃ d, Stocks d from supply)
  obtain ⟨z,hz,hb⟩ := lot_cost d (1000*r) hd.1 (by omega)
  obtain ⟨C,hC,hC',hc⟩ : ∃ C : ℕ, 202*2^500 ≤ C ∧ 100*d ≤ C ∧ 401*(1000*r)*z ≤ C := by
    exact ⟨_,le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hs := season_exists hd C r hr hC hC'
  obtain ⟨l,⟨a,ha⟩,hn,hl,hdl,hcl⟩ := (hs.and ((eventually_ge_atTop N).and
    ((eventually_ge_atTop 10).and ((eventually_ge_atTop d).and
      (eventually_ge_atTop ((1000*r)*(4*(1100*C)))))))).exists
  have hc0 : 202 ≤ C := (Nat.le_mul_of_pos_right _ (by positivity)).trans hC
  refine ⟨a.X,?_,big_enough d C r l z hr hl hdl hc0 hcl hd hz hb hc a ha⟩
  rw [ha.X]
  exact lt_of_le_of_lt (hn.trans (Nat.lt_two_pow_self.le.trans (Nat.le_pow (by decide)))) Nat.lt_two_pow_self
end E821
